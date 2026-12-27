import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s30131 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 999886538786652302) (lf 98965710602256) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581245) (lf 140747420688404) (lf 1581245) (lf 1581245)) (node (lf 1008925627905540248) (lf 1062963872409681958) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 9740205138888510980100) (lf 3293509) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044931881714614408) (lf 6715425574329711493144) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1630279) (lf 882802293115224072) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 8707908145663846449220) (lf 843877) (lf 843877))) (node (node (lf 96217938927759) (lf 3449251) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715651726) (lf 116560447045686) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082885) (lf 118756785979406) (lf 114912724082885) (lf 114912724082885)) (lf 7449976939)) (node (node (lf 47832447049751) (lf 14362894422) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 6715425586424339398702) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406036) (lf 13288996934) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986896951))) (node (node (node (lf 7158066364012550996100) (lf 3211543) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 7084324422609508073488) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 15570526312) (lf 12819292319) (lf 12819292319)) (node (lf 1810587) (lf 1107993272284790852) (lf 1810587) (lf 1810587))) (node (node (lf 110511187435657) (lf 3440975) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403964965) (lf 954846689524039704) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933166964745) (lf 8707745983091911983112) (lf 48933166964745) (lf 48933166964745)) (node (lf 8929278100447367282850) (lf 1071975472529522776) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 97316511015053) (lf 963877532305375248) (lf 97316511015053) (lf 97316511015053)) (node (lf 12282405043) (lf 117661435084876) (lf 12282405043) (lf 12282405043)) (node (lf 61028197523471) (lf 101165002326036) (lf 61028197523471) (lf 61028197523471)) (lf 15906726061)) (node (node (lf 118209782210711) (lf 783720904101576748) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558553) (lf 7822338317239982850094) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441748119) (lf 134152767569976) (lf 119311441748119) (lf 119311441748119)) (lf 7852597337))) (node (node (node (lf 13221601413) (lf 3260711) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 954842291477528592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9445602264933595545776) (lf 114362363895876) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1810645) (lf 1062968271127281752) (lf 1810645) (lf 1810645))) (node (node (lf 42332338626565) (lf 3490139) (lf 42332338626565) (lf 42332338626565)) (node (lf 130303739076749) (lf 123155906297886) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125705) (lf 8707908112678497615880) (lf 119310502125705) (lf 119310502125705)) (lf 15906676901)) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 810734799580200990) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 108861718052886) (lf 5839167571) (lf 5839167571)) (lf 131407344877742)) (node (node (lf 48932092846089) (lf 98966985883700) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953526425) (lf 7379562420672666271798) (lf 12953526425) (lf 12953526425)) (node (lf 1777753) (lf 15570960488) (lf 1777753) (lf 1777753)) (lf 15906611389))) (node (node (node (lf 9597689991) (lf 3506487) (lf 9597689991) (lf 9597689991)) (node (lf 11879637129) (lf 6715326495137909162008) (lf 11879637129) (lf 11879637129)) (node (lf 46734412128261) (lf 936831194992132104) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348696) (lf 140751448506424) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 918828891648401540) (lf 3285391) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11142328850567594819598) (lf 11677581358) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560262142083443753096) (lf 135249326424076) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15638257863)) (node (node (lf 117110136283269) (lf 13087801408) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 8265105202209998159902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632852) (lf 108862657576996) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007157)) (node (node (lf 7969822186296669536392) (lf 954873085252239432) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548467) (lf 7896161338824648720460) (lf 1548467) (lf 1548467)) (node (lf 6510288921) (lf 135255768875116) (lf 6510288921) (lf 6510288921)) (lf 140753462083774)))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 1204357) (lf 1204357)) (node (lf 303139) (lf 112159850332176) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 11007123492) (lf 1564735) (lf 1564735)) (node (lf 761931) (lf 114361558761528) (lf 761931) (lf 761931))) (node (node (lf 9731907719) (lf 3227975) (lf 9731907719) (lf 9731907719)) (node (lf 1400875) (lf 7896017195049270280216) (lf 1400875) (lf 1400875)) (node (lf 127008023060679) (lf 1044931879700856840) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 1044949476047650886) (lf 1990885) (lf 1990885))) (node (node (lf 711647915559436422) (lf 3219847) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106114751783085) (lf 112163071557696) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886871693) (lf 134149948997646) (lf 130305886871693) (lf 130305886871693)) (lf 15906726059)) (node (node (lf 100615582834835) (lf 15033983072) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322663) (lf 7822230230848925761582) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 15839133804) (lf 1761367) (lf 1761367)) (lf 16577880279))) (node (node (node (lf 4630585349) (lf 3440927) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 7084333429808762830864) (lf 12148056197) (lf 12148056197)) (node (lf 1564831) (lf 16509747227) (lf 1564831) (lf 1564831)) (node (lf 1728715) (lf 1044943977013116998) (lf 1728715) (lf 1728715))) (node (node (lf 1006739467) (lf 3391829) (lf 1006739467) (lf 1006739467)) (node (lf 11068532865973856059428) (lf 8265096191712208519192) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259970569) (lf 8560181037701221892104) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 1099008065410072684) (lf 7047258149) (lf 7047258149))) (node (node (lf 114910844559501) (lf 774708756306296856) (lf 114910844559501) (lf 114910844559501)) (node (lf 16308953267) (lf 15033172046) (lf 16308953267) (lf 16308953267)) (node (lf 12322920488879339913230) (lf 135249863294996) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 130307497500845)) (node (node (lf 7896026202252887867526) (lf 94568939372588) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543157) (lf 8265096203806836424750) (lf 4362543157) (lf 4362543157)) (node (lf 119311441649815) (lf 13960249412) (lf 119311441649815) (lf 119311441649815)) (lf 1693418338862825560))) (node (node (node (lf 7231862348606289805445) (lf 3457325) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282290311) (lf 98966247473176) (lf 12282290311) (lf 12282290311)) (node (lf 1153027620096901296) (lf 972886381565771846) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6510338127) (lf 1071986465498316908) (lf 6510338127) (lf 6510338127))) (node (node (lf 95117487743115) (lf 3408225) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488486540) (lf 105564659515436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455598217) (lf 7231790286609372577804) (lf 114912455598217) (lf 114912455598217)) (lf 1892455)) (node (node (lf 46732801122323) (lf 11677491246) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702591025331) (lf 7527091324072197799966) (lf 134702591025331) (lf 134702591025331)) (node (lf 14295916691) (lf 134150485868566) (lf 14295916691) (lf 14295916691)) (lf 24696963180)) (node (node (lf 84122774184073) (lf 864791194952532022) (lf 84122774184073) (lf 84122774184073)) (node (lf 499755) (lf 8265060179407863906358) (lf 499755) (lf 499755)) (node (lf 48934106603545) (lf 16510484598) (lf 48934106603545) (lf 48934106603545)) (lf 140753327849660))) (node (node (node (lf 10134610055) (lf 3506491) (lf 10134610055) (lf 10134610055)) (node (lf 12416589989) (lf 711652309242986520) (lf 12416589989) (lf 12416589989)) (node (lf 97926681115943859833552900) (lf 107761266884616) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 193520556818520) (lf 8707755023276515573828) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 43432789811215) (lf 3457393) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015240155303) (lf 100067638165556) (lf 105015240155303) (lf 105015240155303)) (node (lf 7181295691) (lf 140749300662284) (lf 7181295691) (lf 7181295691)) (lf 16040911015)) (node (node (lf 7822230218758660702340) (lf 13691543628) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772698647) (lf 7084360466799689891884) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 17181212708) (lf 134704470319301) (lf 134704470319301)) (lf 7852433461)) (node (node (lf 1302683) (lf 963886881576763476) (lf 1302683) (lf 1302683)) (node (lf 1564843) (lf 8265105231896812109908) (lf 1564843) (lf 1564843)) (node (lf 119311441764505) (lf 135256305746036) (lf 119311441764505) (lf 119311441764505)) (lf 17248821441)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 123154966773776) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 12349300792) (lf 4228309039) (lf 4228309039)) (node (lf 1007711) (lf 140749837828152) (lf 1007711) (lf 1007711))) (node (node (lf 13490004103) (lf 3424585) (lf 13490004103) (lf 13490004103)) (node (lf 11745468587) (lf 7527136356769936703512) (lf 11745468587) (lf 11745468587)) (node (lf 1035937878814244998) (lf 1107982274484158472) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990887) (lf 1107999870830952518) (lf 1990887) (lf 1990887))) (node (node (lf 783713206178758790) (lf 10939924496) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751783057) (lf 123158187999296) (lf 106114751783057) (lf 106114751783057)) (node (lf 130306960629957) (lf 936849887092736014) (lf 130306960629957) (lf 130306960629957)) (lf 1071986469458493610)) (node (node (lf 118208171548823) (lf 810737553727979550) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651925142) (lf 7527091332868290822190) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 2097328) (lf 47834326425623) (lf 47834326425623)) (lf 16577650871))) (node (node (node (lf 2483200005) (lf 3178789) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 819734302253563920) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 2097307) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810525) (lf 1107994371796418630) (lf 1810525) (lf 1810525))) (node (node (lf 13624270987) (lf 3424599) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292621) (lf 98966650126366) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101532535098123517960) (lf 1062963870396416008) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7852564517) (lf 8707908156658962727000) (lf 7852564517) (lf 7852564517))) (node (node (lf 936845489248256136) (lf 864774695835664408) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 31339638579237) (lf 6715389548831227346974) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085524113) (lf 1153022669609173012) (lf 123709085524113) (lf 123709085524113)) (lf 7449960527)) (node (node (lf 13745439023113) (lf 819750800632234030) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 8264961099116549947444) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 17181474884) (lf 135804653068487) (lf 135804653068487)) (lf 1693417238545760312))) (node (node (node (lf 2617319431) (lf 3457327) (lf 2617319431) (lf 2617319431)) (node (lf 127005875364007) (lf 112160387203096) (lf 127005875364007) (lf 127005875364007)) (node (lf 614467) (lf 140751984877656) (lf 614467) (lf 614467)) (node (lf 6375989279) (lf 1153029269094957112) (lf 6375989279) (lf 6375989279))) (node (node (lf 112709673787525) (lf 3514795) (lf 112709673787525) (lf 112709673787525)) (node (lf 25841409253391) (lf 116559775957036) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668971721) (lf 11812306956) (lf 128107668971721) (lf 128107668971721)) (lf 7047274535)) (node (node (lf 46732801122309) (lf 13087703092) (lf 46732801122309) (lf 46732801122309)) (node (lf 134702591025317) (lf 864777995108745246) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 936849887629606934) (lf 1744981) (lf 1744981)) (lf 111830139851395719213236274)) (node (node (lf 119307280507017) (lf 105564055650368) (lf 119307280507017) (lf 119307280507017)) (node (lf 516139) (lf 7822338327135587500096) (lf 516139) (lf 516139)) (node (lf 48934106505241) (lf 130856380121176) (lf 48934106505241) (lf 48934106505241)) (lf 17249001663))) (node (node (node (lf 13355901063) (lf 3408193) (lf 13355901063) (lf 13355901063)) (node (lf 15637880997) (lf 6641602569237720039448) (lf 15637880997) (lf 15637880997)) (node (lf 117111478853765) (lf 127552476479496) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345490641) (lf 1062963874422947908) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 43432789794823) (lf 3539315) (lf 43432789794823) (lf 43432789794823)) (node (lf 96218744414351) (lf 12080234548) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 82472901722126) (lf 1679437) (lf 1679437)) (lf 1908841)) (node (node (lf 17044108140563) (lf 639043) (lf 17044108140563) (lf 17044108140563)) (node (lf 93696104730989123407855654) (lf 7896017206044386557996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510599237781) (lf 108862791794726) (lf 121510599237781) (lf 121510599237781)) (lf 134706483601589)) (node (node (lf 10551816850382935736334) (lf 6641512492847125954576) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1400987) (lf 96766151057416) (lf 1400987) (lf 1400987)) (node (lf 123709622493385) (lf 882802295128490022) (lf 123709622493385) (lf 123709622493385)) (lf 3195139)))) (node (node (node (node (lf 1335435) (lf 3490065) (lf 1335435) (lf 1335435)) (node (lf 10773132750418740527108) (lf 711647911196475408) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575599) (lf 1703963) (lf 12953575599) (lf 12953575599)) (node (lf 104576584825608356753915930) (lf 1044942877501489220) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 10268778629) (lf 3440973) (lf 10268778629) (lf 10268778629)) (node (lf 15772016811) (lf 7822320290746845429784) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964805) (lf 7305793433487435923464) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925315) (lf 1153040265150922822) (lf 1925315) (lf 1925315))) (node (node (lf 1224988445433233416) (lf 878296495001272336) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12953460881) (lf 117661166649416) (lf 12953460881) (lf 12953460881)) (node (lf 8707800064226900869260) (lf 140751448162318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7315693645)) (node (node (lf 100615985488019) (lf 900827138461597726) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515577) (lf 864786791201767470) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 118759604551736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986913337))) (node (node (node (lf 10000343173) (lf 3309861) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 864770298527350800) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 141300197744817) (lf 118759068229720) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101305045) (lf 134154378674292) (lf 15101305045) (lf 15101305045))) (node (node (lf 24740152582155) (lf 3359067) (lf 24740152582155) (lf 24740152582155)) (node (lf 97318390243469) (lf 112160789856286) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013063) (lf 140751448113160) (lf 119311039013063) (lf 119311039013063)) (lf 15638241477)) (node (node (lf 14161191059) (lf 1008913529116033048) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864357) (lf 7895990176750040891422) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329734800) (lf 91269531746326) (lf 123159329734800) (lf 123159329734800)) (lf 7449731119)) (node (node (lf 48929945346057) (lf 107214061289518) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639129) (lf 8265060178308352278580) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571222) (lf 134153707094086) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17248985277))) (node (node (node (lf 4764852231) (lf 3391797) (lf 4764852231) (lf 4764852231)) (node (lf 12416508069) (lf 123155503644696) (lf 12416508069) (lf 12416508069)) (node (lf 1663171) (lf 78074452492296) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 1062963873617641528) (lf 1827031) (lf 1827031))) (node (node (lf 918813498284261508) (lf 3342691) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11142112669538808283150) (lf 100067235512366) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560262142083443769540) (lf 13959790604) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7986798631)) (node (node (lf 117110136283283) (lf 13087719478) (lf 117110136283283) (lf 117110136283283)) (node (lf 6936804533563976614036) (lf 8265060166213724373022) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51132995510293) (lf 1153040261929697302) (lf 51132995510293) (lf 51132995510293)) (lf 16577880275)) (node (node (lf 119309428007049) (lf 963875879145463872) (lf 119309428007049) (lf 119309428007049)) (node (lf 417819) (lf 1008911876090347584) (lf 417819) (lf 417819)) (node (lf 53332287332377) (lf 130857453863016) (lf 53332287332377) (lf 53332287332377)) (lf 16577847519))) (node (node (node (lf 13745036271623) (lf 3522881) (lf 13745036271623) (lf 13745036271623)) (node (lf 15637815433) (lf 6715398552731947221016) (lf 15637815433) (lf 15637815433)) (node (lf 7822338331541218279556) (lf 135249057988616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345441489) (lf 140751448604740) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 87420906365067) (lf 3309943) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384938639) (lf 105565330604086) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601153092) (lf 101164599672846) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 15638257865)) (node (node (lf 30238650327059) (lf 14228676692) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107957911) (lf 864785691690139692) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330671253) (lf 135251071254566) (lf 121510330671253) (lf 121510330671253)) (lf 134705544077493)) (node (node (lf 86441664369572064459407374) (lf 7895891089861657165840) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 1044920334828765192) (lf 4362575917) (lf 4362575917)) (node (lf 1008925627905638600) (lf 936849888703348774) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3326211))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 100065222246416) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058221) (lf 140747421474836) (lf 12685058221) (lf 12685058221)) (node (lf 1008925627771322520) (lf 1098992669428711462) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 9740205143286557491204) (lf 3342661) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936279761125512) (lf 7084360455804573614104) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 47834058006599) (lf 891809492369981448) (lf 47834058006599) (lf 47834058006599)) (node (lf 106994141370981130044981282) (lf 1153049061109858372) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96217938911371) (lf 3506553) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715618958) (lf 117659958689846) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323595) (lf 127552879132686) (lf 130306155323595) (lf 130306155323595)) (lf 7315742763)) (node (node (lf 84022336846697872777953286) (lf 15033172003) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968418983) (lf 7084360467899201519662) (lf 135801968418983) (lf 135801968418983)) (node (lf 9002984002601856041108) (lf 1704112) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986798679))) (node (node (node (lf 872488965) (lf 3424537) (lf 872488965) (lf 872488965)) (node (lf 12148121765) (lf 774698305979777040) (lf 12148121765) (lf 12148121765)) (node (lf 1564855) (lf 15838961772) (lf 1564855) (lf 1564855)) (node (lf 1827027) (lf 140750643134532) (lf 1827027) (lf 1827027))) (node (node (lf 13490069641) (lf 3457359) (lf 13490069641) (lf 13490069641)) (node (lf 59926403964941) (lf 963853888912998424) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259986953) (lf 1153029265873731592) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 140751985573976) (lf 1876069) (lf 1876069))) (node (node (lf 114908697059465) (lf 10939990040) (lf 114908697059465) (lf 114908697059465)) (node (lf 12148170899) (lf 123158993305676) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879339946054) (lf 13959856148) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 130307900154029)) (node (node (lf 6715326495144419672198) (lf 810742501865848876) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362543159) (lf 8265060175009817395246) (lf 4362543159) (lf 4362543159)) (node (lf 122610110881991) (lf 135252279214136) (lf 122610110881991) (lf 122610110881991)) (lf 7852597305))) (node (node (node (lf 11074183301) (lf 3309863) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 86871619387416) (lf 12282355879) (lf 12282355879)) (node (lf 1153027620231151800) (lf 972885282054144068) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1810637) (lf 1071975470382039128) (lf 1810637) (lf 1810637))) (node (node (lf 42334217707533) (lf 3539291) (lf 42334217707533) (lf 42334217707533)) (node (lf 6936768500368374268044) (lf 95669054717996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147913) (lf 1153049057083326472) (lf 128106595147913) (lf 128106595147913)) (lf 16443547845)) (node (node (lf 1220629) (lf 11543273516) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 7822230222052832739358) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933395) (lf 13959872534) (lf 5704933395) (lf 5704933395)) (lf 7449976937)) (node (node (lf 10330573028832560988180) (lf 954862087988478004) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 864792845495992472) (lf 864791189248278582) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332287348821) (lf 15839395948) (lf 53332287348821) (lf 53332287348821)) (lf 140753864851676))) (node (node (node (lf 10134560903) (lf 3522871) (lf 10134560903) (lf 10134560903)) (node (lf 15637815463) (lf 7084261376612771282968) (lf 15637815463) (lf 15637815463)) (node (lf 97926090784102505085681668) (lf 90169080578056) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457348696) (lf 936857587298123844) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1171471) (lf 3375473) (lf 1171471) (lf 1171471)) (node (lf 97318524510375) (lf 116559910174766) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663051) (lf 17181016076) (lf 1663051) (lf 1663051)) (lf 15638257831)) (node (node (lf 810731505810817156) (lf 13423108168) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 6715398563727063498796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530437) (lf 13959987236) (lf 119311307530437) (lf 119311307530437)) (lf 7852679253)) (node (node (lf 972878684850667656) (lf 963880284506996808) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548459) (lf 8265105227498765598796) (lf 1548459) (lf 1548459)) (node (lf 5973286937) (lf 17181802604) (lf 5973286937) (lf 5973286937)) (lf 135255903944894)))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 1335429) (lf 1335429)) (node (lf 319523) (lf 9664315408) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 11141341222) (lf 4362592311) (lf 4362592311)) (node (lf 1007709) (lf 1044936280431722552) (lf 1007709) (lf 1007709))) (node (node (lf 110510650499207) (lf 3293511) (lf 110510650499207) (lf 110510650499207)) (node (lf 3154485291) (lf 8264952076524132401176) (lf 3154485291) (lf 3154485291)) (node (lf 118210990497927) (lf 1062946278210371592) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876163) (lf 1062963874557165638) (lf 1876163) (lf 1876163))) (node (node (lf 783705509597364358) (lf 3416479) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524526737) (lf 12885540928) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510062301381) (lf 135249460641806) (lf 121510062301381) (lf 121510062301381)) (lf 16040943819)) (node (node (lf 118207768879251) (lf 774708756708950046) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 7896017207143898185774) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 15973351534) (lf 65426915254343) (lf 65426915254343)) (lf 16577880247))) (node (node (node (lf 1409392645) (lf 3473695) (lf 1409392645) (lf 1409392645)) (node (lf 15369412773) (lf 7379481334988652527632) (lf 15369412773) (lf 15369412773)) (node (lf 1581121) (lf 16510050422) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 1062958375522631750) (lf 1728667) (lf 1728667))) (node (node (lf 9597722763) (lf 3424597) (lf 9597722763) (lf 9597722763)) (node (lf 11068532857727317475340) (lf 8265105198911463276568) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333745161) (lf 1153030365385375752) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693637) (lf 1108016364176457838) (lf 7315693637) (lf 7315693637))) (node (node (lf 114910844559497) (lf 810737553325326360) (lf 114910844559497) (lf 114910844559497)) (node (lf 16308920467) (lf 117661971955796) (lf 16308920467) (lf 16308920467)) (node (lf 123709085556937) (lf 17181081620) (lf 123709085556937) (lf 123709085556937)) (lf 15906480301)) (node (node (lf 7896026205551489900678) (lf 107213927071788) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825639449) (lf 8265105211006091182126) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415255) (lf 118760409858116) (lf 135804250415255) (lf 135804250415255)) (lf 1693418338862825528))) (node (node (node (lf 1105927) (lf 3506477) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 100065759117336) (lf 15503646887) (lf 15503646887)) (node (lf 1597507) (lf 1044943975603830854) (lf 1597507) (lf 1597507)) (node (lf 6510338079) (lf 140753327489132) (lf 6510338079) (lf 6510338079))) (node (node (lf 112709673787531) (lf 3440993) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 109962706092076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906181) (lf 1153002877862707212) (lf 128107668906181) (lf 128107668906181)) (lf 7449944167)) (node (node (lf 29138736029701) (lf 13087653934) (lf 29138736029701) (lf 29138736029701)) (node (lf 99517816152213) (lf 8264961087021922041886) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 135249997512726) (lf 16309215443) (lf 16309215443)) (lf 24696963176)) (node (node (lf 101715094462613) (lf 864791188510081078) (lf 101715094462613) (lf 101715094462613)) (node (lf 499739) (lf 1008906378532208694) (lf 499739) (lf 499739)) (node (lf 6510288983) (lf 2097360) (lf 6510288983) (lf 6510288983)) (lf 134156258083004))) (node (node (node (lf 11208351879) (lf 3522875) (lf 11208351879) (lf 11208351879)) (node (lf 11879620745) (lf 7822131139562495524888) (lf 11879620745) (lf 11879620745)) (node (lf 117111747322053) (lf 108860778528776) (lf 117111747322053) (lf 117111747322053)) (node (lf 193520556802136) (lf 1153030369411907652) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 43433863553039) (lf 3482023) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524477583) (lf 105565196386356) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772262603) (lf 1153029266142167052) (lf 15772262603) (lf 15772262603)) (lf 16577781959)) (node (node (lf 954862087049461892) (lf 13690830915) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424767508519) (lf 7379508371979579588652) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 11812519974) (lf 117112149942421) (lf 117112149942421)) (lf 13724904574675183108148)) (node (node (lf 1269907) (lf 83572547584016) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 10402988040) (lf 1564827) (lf 1564827)) (node (lf 123709622509769) (lf 17181868148) (lf 123709622509769) (lf 123709622509769)) (lf 17248821441)))) (node (node (node (node (lf 1335431) (lf 3375377) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 6715326490739862650896) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 12349038648) (lf 4228309023) (lf 4228309023)) (node (lf 680011) (lf 891820490170613828) (lf 680011) (lf 680011))) (node (node (lf 84122371432581) (lf 3457353) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234443) (lf 864774696573861912) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 140749300629512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892547) (lf 140751448621126) (lf 1892547) (lf 1892547))) (node (node (lf 1187857) (lf 9664225296) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 112163608428616) (lf 12953460909) (lf 12953460909)) (node (lf 130305886822541) (lf 936856484162600974) (lf 130305886822541) (lf 130305886822541)) (lf 1941613)) (node (node (lf 100615582834823) (lf 878301993499017246) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076626847213796245654) (lf 819750794927980590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 107764488110136) (lf 65426780905495) (lf 65426780905495)) (lf 1112522164304265398))) (node (node (node (lf 4630683653) (lf 3195173) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 7822239221555506102288) (lf 125905692565637) (lf 125905692565637)) (node (lf 175926223028284) (lf 2097275) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510321749) (lf 140750777352262) (lf 6510321749) (lf 6510321749))) (node (node (lf 13624500363) (lf 3473751) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577771) (lf 100066161770526) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614661) (lf 1071971069651173384) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 1153049062452035672) (lf 6778560549) (lf 6778560549))) (node (node (lf 936845489248239752) (lf 107212584894488) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 29140480991253) (lf 7084324430306089467934) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159329734856) (lf 1153040261795479572) (lf 123159329734856) (lf 123159329734856)) (lf 7449960495)) (node (node (lf 31337759301653) (lf 864786790262095907) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107974297) (lf 7379562419573154644020) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116066455) (lf 13960265798) (lf 135804116066455) (lf 135804116066455)) (lf 1007731))) (node (node (node (lf 4764803079) (lf 3506479) (lf 4764803079) (lf 4764803079)) (node (lf 127005875298439) (lf 10201186328) (lf 127005875298439) (lf 127005875298439)) (node (lf 680003) (lf 140753058619496) (lf 680003) (lf 680003)) (node (lf 15101321431) (lf 936857586492817464) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552868493) (lf 3539297) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049810471) (lf 117659287601196) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013001) (lf 101164465455116) (lf 119311039013001) (lf 119311039013001)) (lf 7449927751)) (node (node (lf 83418980840614172431630340) (lf 12214255651) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 7822284265248361283614) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 936856484699471894) (lf 46734814781461) (lf 46734814781461)) (lf 16577896691)) (node (node (lf 119309428007063) (lf 105558351306816) (lf 119309428007063) (lf 119309428007063)) (node (lf 516123) (lf 8265060184905422045248) (lf 516123) (lf 516123)) (node (lf 5973401625) (lf 134154915053656) (lf 5973401625) (lf 5973401625)) (lf 17248936159))) (node (node (node (lf 13356032135) (lf 3440961) (lf 13356032135) (lf 13356032135)) (node (lf 15637717129) (lf 6715389545532692463640) (lf 15637717129) (lf 15637717129)) (node (lf 125908377247941) (lf 129751499767816) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709890961617) (lf 1071971073677705284) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 43433863536647) (lf 3277173) (lf 43433863536647) (lf 43433863536647)) (node (lf 131403384971431) (lf 116560312827956) (lf 131403384971431) (lf 131403384971431)) (node (lf 42336231399437) (lf 936831195394785294) (lf 42336231399437) (lf 42336231399437)) (lf 860263)) (node (node (lf 30238650343447) (lf 1597518) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 8264952087519248678956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771141) (lf 13960003622) (lf 134704738771141) (lf 134704738771141)) (lf 16443547861)) (node (node (lf 10551960965571011592206) (lf 7084234350616960499728) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 855787295240175770) (lf 882790748243132424) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123709622493337) (lf 891809494383247398) (lf 123709622493337) (lf 123709622493337)) (lf 3219847)))) (node (node (node (node (lf 1597579) (lf 3522833) (lf 1597579) (lf 1597579)) (node (lf 10773348927599370608674) (lf 6420241635954756255760) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575583) (lf 1704091) (lf 12953575583) (lf 12953575583)) (node (lf 1827037) (lf 1062957276011003972) (lf 1827037) (lf 1827037))) (node (node (lf 110511187370117) (lf 3490125) (lf 110511187370117) (lf 110511187370117)) (node (lf 8633859947400709554314) (lf 7896107267041817853976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 936856483759947784) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925283) (lf 8707908146763358076998) (lf 1925283) (lf 1925283))) (node (node (lf 149534722342924) (lf 878297594512916496) (lf 149534722342924) (lf 149534722342924)) (node (lf 864788446912544912) (lf 123158724870216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854109071898132620) (lf 82473304375316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7315497005)) (node (node (lf 118208171532435) (lf 107212987547678) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558581) (lf 7822284274044454305838) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215052822) (lf 127555697705016) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 7986815065))) (node (node (node (lf 13221568645) (lf 3326245) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912193109418018) (lf 7822284257551779889168) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 141300197728433) (lf 127555161251944) (lf 141300197728433) (lf 141300197728433)) (node (lf 15101305037) (lf 135253890302070) (lf 15101305037) (lf 15101305037))) (node (node (lf 42332338626571) (lf 3391835) (lf 42332338626571) (lf 42332338626571)) (node (lf 130304007577765) (lf 10603839518) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035271) (lf 8560262102494514708488) (lf 128107132035271) (lf 128107132035271)) (lf 15638241445)) (node (node (lf 12013723795) (lf 10940039198) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 8264925058224903012382) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329702032) (lf 11812388886) (lf 123159329702032) (lf 123159329702032)) (lf 13503516619794991923246)) (node (node (lf 31337759285257) (lf 1008901984982138926) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526453) (lf 963869282075787316) (lf 12953526453) (lf 12953526453)) (node (lf 9076770979996205891734) (lf 135253218738246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17248919773))) (node (node (node (lf 2617434119) (lf 3359031) (lf 2617434119) (lf 2617434119)) (node (lf 11208532105) (lf 6346391613663047041048) (lf 11208532105) (lf 11208532105)) (node (lf 1728707) (lf 792711608869699592) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 1071971072872398904) (lf 14967038111) (lf 14967038111))) (node (node (lf 7527046280383705464964) (lf 3195245) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142328850567594852390) (lf 105564793733166) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7969930299079227113608) (lf 118756651761676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 6912794663)) (node (node (lf 99516071190661) (lf 12885426211) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 963857187447881758) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 91270471270436) (lf 64327135043605) (lf 64327135043605)) (lf 16577880243)) (node (node (lf 828746454143238280) (lf 1008913531800387648) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1007659) (lf 8265096218100487585864) (lf 1007659) (lf 1007659)) (node (lf 5973385289) (lf 134155988795496) (lf 5973385289) (lf 5973385289)) (lf 140753999085790))) (node (node (node (lf 13745036271621) (lf 3547567) (lf 13745036271621) (lf 13745036271621)) (node (lf 15637880969) (lf 7527055291976643887128) (lf 15637880969) (lf 15637880969)) (node (lf 8412634141899923931268) (lf 17180983304) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714764496) (lf 8560262135479863541828) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 96216999387275) (lf 3375481) (lf 96216999387275) (lf 96216999387275)) (node (lf 7010555477762724118670) (lf 109963377180726) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124496039062568972) (lf 107761669537806) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 15638241481)) (node (node (lf 47830836371475) (lf 14362001443) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107859607) (lf 7896071249239915102252) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 17181229094) (lf 134704470204565) (lf 134704470204565)) (lf 1103514964915290292)) (node (node (lf 105014031999119) (lf 86871082516496) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094074925) (lf 10403020812) (lf 4094074925) (lf 4094074925)) (node (lf 8265118743802991411352) (lf 936856485773213734) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3350935))))) (node (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 999903581552459918) (lf 105562780467216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548469) (lf 10403102742) (lf 1548469) (lf 1548469)) (node (lf 778333) (lf 1107999868683468838) (lf 778333) (lf 778333))) (node (node (lf 9740205143287027277830) (lf 3162439) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1044936280432230536) (lf 7527082313574408159256) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 98531217785703672605851654) (lf 114361021562888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892581) (lf 1153055658179723332) (lf 1892581) (lf 1892581))) (node (node (lf 96217938911367) (lf 3539321) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959233624260750) (lf 123157516910646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 129751902421006) (lf 114912724082829) (lf 114912724082829)) (lf 16040960235)) (node (node (lf 84023517546404981246148614) (lf 15033720928) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418967) (lf 7527082325669036064814) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002017000365523092) (lf 14496956504) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986667575))) (node (node (node (lf 1409359877) (lf 3359007) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 6641611572038928285712) (lf 11611185285) (lf 11611185285)) (node (lf 12819226783) (lf 15973179502) (lf 12819226783) (lf 12819226783)) (node (lf 1827019) (lf 114362498285638) (lf 1827019) (lf 1827019))) (node (node (lf 13490135177) (lf 3490127) (lf 13490135177) (lf 13490135177)) (node (lf 59926403915789) (lf 1008889885857792024) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745221) (lf 936857583271591944) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852597349) (lf 1062977069367787624) (lf 7852597349) (lf 7852597349))) (node (node (lf 114910844559503) (lf 10201096216) (lf 114910844559503) (lf 114910844559503)) (node (lf 16308936883) (lf 14227767374) (lf 16308936883) (lf 16308936883)) (node (lf 12322848423038629232654) (lf 118757188632596) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 15906676941)) (node (node (lf 7895918115861830975622) (lf 864785697394393132) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655833) (lf 963865983540903982) (lf 3825655833) (lf 3825655833)) (node (lf 122610110881943) (lf 17181376568) (lf 122610110881943) (lf 122610110881943)) (lf 7852466233))) (node (node (node (lf 13221666949) (lf 3326247) (lf 13221666949) (lf 13221666949)) (node (lf 11745419399) (lf 94568200896536) (lf 11745419399) (lf 11745419399)) (node (lf 1153027620231151792) (lf 1044942876092203076) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1826911) (lf 140751985311832) (lf 1826911) (lf 1826911))) (node (node (lf 42334217674757) (lf 3318163) (lf 42334217674757) (lf 42334217674757)) (node (lf 8707709976289488486564) (lf 98967589650476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311039013061) (lf 78074720927756) (lf 119311039013061) (lf 119311039013061)) (lf 16443547813)) (node (node (lf 29138736029715) (lf 13087637548) (lf 29138736029715) (lf 29138736029715)) (node (lf 101716973740197) (lf 7896017198347805163550) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 118757322850326) (lf 14430150867) (lf 14430150867)) (lf 202317522370664)) (node (node (lf 10330573028832560988168) (lf 963869287243235380) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516157) (lf 7896071254737473241142) (lf 516157) (lf 516157)) (node (lf 48934106603593) (lf 15973613678) (lf 48934106603593) (lf 48934106603593)) (lf 140753864851644))) (node (node (node (lf 11208302727) (lf 3359035) (lf 11208302727) (lf 11208302727)) (node (lf 15637880999) (lf 7379409281792660979736) (lf 15637880999) (lf 15637880999)) (node (lf 97926681079912863791333380) (lf 11812274184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 7969885260326791331908) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 17043571204107) (lf 3408241) (lf 17043571204107) (lf 17043571204107)) (node (lf 97318524510351) (lf 117659421818926) (lf 97318524510351) (lf 97318524510351)) (node (lf 5302231115) (lf 882802293383659532) (lf 5302231115) (lf 5302231115)) (lf 16577847527)) (node (node (lf 954846693886673028) (lf 13422362691) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499191) (lf 7084333445201925619756) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 118758262374436) (lf 134704738771155) (lf 134704738771155)) (lf 7852679221)) (node (node (lf 972878684850651272) (lf 117660831105102) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548443) (lf 1008922871206674510) (lf 1548443) (lf 1548443)) (node (lf 123709622509781) (lf 135255903092846) (lf 123709622509781) (lf 123709622509781)) (lf 2105569)))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 116557896908816) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 1441947) (lf 4362592303) (lf 4362592303)) (node (lf 761883) (lf 1062950678941237304) (lf 761883) (lf 761883))) (node (node (lf 10268778631) (lf 3342663) (lf 10268778631) (lf 10268778631)) (node (lf 7181017131) (lf 7084369463003828371480) (lf 7181017131) (lf 7181017131)) (node (lf 1035945575462789314) (lf 1071953477465128968) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876131) (lf 1071971073811923014) (lf 1876131) (lf 1876131))) (node (node (lf 783713206245908618) (lf 3383707) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12953460911) (lf 116561118134336) (lf 12953460911) (lf 12953460911)) (node (lf 130306155323589) (lf 17181032462) (lf 130306155323589) (lf 130306155323589)) (lf 16040943787)) (node (node (lf 87421443301511) (lf 878296495940796446) (lf 87421443301511) (lf 87421443301511)) (node (lf 7010591510958326464662) (lf 8264952088618760306734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 16376004724) (lf 48934106488855) (lf 48934106488855)) (lf 16577781975))) (node (node (node (lf 2483134469) (lf 3490079) (lf 2483134469) (lf 2483134469)) (node (lf 15369281669) (lf 7822230214356251344912) (lf 15369281669) (lf 15369281669)) (node (lf 1441187619047702584) (lf 16509788278) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1663131) (lf 1071965574777389126) (lf 1663131) (lf 1663131))) (node (node (lf 13624254603) (lf 3359063) (lf 13624254603) (lf 13624254603)) (node (lf 11068532865973856059404) (lf 94568603549726) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12101532535098123534404) (lf 972891877848842248) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7315693605) (lf 140753461969006) (lf 7315693605) (lf 7315693605))) (node (node (lf 792713258540826760) (lf 819744752580083736) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8929043885775664726162) (lf 123159530176596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724066449) (lf 1153011674492731412) (lf 114912724066449) (lf 114912724066449)) (lf 1067481769849749676)) (node (node (lf 7896026205551422750854) (lf 963864889196724268) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543129) (lf 7084369478396991160372) (lf 4362543129) (lf 4362543129)) (node (lf 135804116164807) (lf 127556503011396) (lf 135804116164807) (lf 135804116164807)) (lf 1693418338862694456))) (node (node (node (lf 1006706695) (lf 3522861) (lf 1006706695) (lf 1006706695)) (node (lf 15503515783) (lf 105563317338136) (lf 15503515783) (lf 15503515783)) (node (lf 565315) (lf 140750776918086) (lf 565315) (lf 565315)) (node (lf 6376054863) (lf 140753461706862) (lf 6376054863) (lf 6376054863))) (node (node (lf 112711552835723) (lf 3473761) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 112161729380396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119310502109321) (lf 90169349013516) (lf 119310502109321) (lf 119310502109321)) (lf 7986815079)) (node (node (lf 46730922074117) (lf 12080930868) (lf 46730922074117) (lf 46730922074117)) (node (lf 134702322573477) (lf 7379562407478526738462) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 17181098006) (lf 14430134419) (lf 14430134419)) (lf 24696946792)) (node (node (lf 119307280507029) (lf 900825483422752832) (lf 119307280507029) (lf 119307280507029)) (node (lf 1007677) (lf 8265105215404137693238) (lf 1007677) (lf 1007677)) (node (lf 53332287348761) (lf 127557845188696) (lf 53332287348761) (lf 53332287348761)) (lf 17249001711))) (node (node (node (lf 13355835527) (lf 3350935) (lf 13355835527) (lf 13355835527)) (node (lf 15637815461) (lf 8264852997332330070040) (lf 15637815461) (lf 15637815461)) (node (lf 125907840344261) (lf 13959757832) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025179345) (lf 972891881875374148) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 43432789794827) (lf 3539313) (lf 43432789794827) (lf 43432789794827)) (node (lf 131403519221927) (lf 109963242962996) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 1153030365653811212) (lf 13758980235) (lf 13758980235)) (lf 16577781927)) (node (node (lf 954862087250813060) (lf 13691805772) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 65424633159703) (lf 7527082324569524437036) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237829) (lf 101166210285606) (lf 121510599237829) (lf 121510599237829)) (lf 16443662549)) (node (node (lf 1269899) (lf 5829855753602429288464) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 96766150270984) (lf 1466539) (lf 1466539)) (node (lf 123709622509721) (lf 17181884534) (lf 123709622509721) (lf 123709622509721)) (lf 3162371)))) (node (node (node (node (lf 1597575) (lf 3408145) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 7084261372214724771856) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 13154607172) (lf 4228243487) (lf 4228243487)) (node (lf 1007699) (lf 114362364067908) (lf 1007699) (lf 1007699))) (node (node (lf 9731907717) (lf 3539273) (lf 9731907717) (lf 9731907717)) (node (lf 15772000427) (lf 7822284261949826400280) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575395639430) (lf 936849886690082824) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892515) (lf 8560262136579375169606) (lf 1892515) (lf 1892515))) (node (node (lf 9346855575561) (lf 13087408144) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879686289) (lf 13422411848) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132676) (lf 1062963870799069198) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7315742765)) (node (node (lf 118207768879239) (lf 864780749256523806) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651826838) (lf 8264961095818015064110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151174) (lf 108863999754296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986913385))) (node (node (node (lf 4630814725) (lf 3227941) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 7379562399781945344016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028280) (lf 101166882185272) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510321741) (lf 118761215885400) (lf 6510321741) (lf 6510321741))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 105563719991326) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125765) (lf 1098992667415445512) (lf 119310502125765) (lf 119310502125765)) (lf 15906709733)) (node (node (lf 1543675923) (lf 963877532842246168) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286629) (lf 6641611579735509680158) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008921229187940496) (lf 1153051256911921172) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7449927759)) (node (node (lf 48929945346069) (lf 864786796906020910) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526455) (lf 864790089736650804) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571270) (lf 118760544075846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17248985325))) (node (node (node (lf 1543626759) (lf 3522863) (lf 1543626759) (lf 1543626759)) (node (lf 8486322024707295297670) (lf 116558433779736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 76974940848136) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 1153030368606601272) (lf 1843423) (lf 1843423))) (node (node (lf 112711552835717) (lf 3162467) (lf 112711552835717) (lf 112711552835717)) (node (lf 34637770711055) (lf 123156845821996) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035209) (lf 107761535320076) (lf 128107132035209) (lf 128107132035209)) (lf 7449927719)) (node (node (lf 99516071190675) (lf 12215148598) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460757) (lf 7896071241543333707806) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610181) (lf 936857584211116054) (lf 64327403610181) (lf 64327403610181)) (lf 16443662547)) (node (node (lf 119307280490633) (lf 954868679756505152) (lf 119307280490633) (lf 119307280490633)) (node (lf 1007679) (lf 954868679756595264) (lf 1007679) (lf 1007679)) (node (lf 53332287332425) (lf 135254426697816) (lf 53332287332425) (lf 53332287332425)) (lf 17248936127))) (node (node (node (lf 7305658333200028598407) (lf 3473729) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416589961) (lf 7527046284777389129752) (lf 12416589961) (lf 12416589961)) (node (lf 117111747289221) (lf 130851011411976) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345474265) (lf 1098992671441977412) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 43433863667727) (lf 3252619) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384971407) (lf 117659824472116) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551710733) (lf 90169483231246) (lf 59928551710733) (lf 59928551710733)) (lf 860261)) (node (node (lf 47830836387863) (lf 14228414548) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104703966975552176150) (lf 7084369473998944649260) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311307415701) (lf 118758396592166) (lf 119311307415701) (lf 119311307415701)) (lf 16443547829)) (node (node (lf 10551960982613777399830) (lf 684626313432203280) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548349) (lf 891797947497889800) (lf 1548349) (lf 1548349)) (node (lf 119311307448473) (lf 114361021808678) (lf 119311307448473) (lf 119311307448473)) (lf 3227907)))) (node (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 6641602564839673528336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581247) (lf 1704059) (lf 1581247) (lf 1581247)) (node (lf 1810643) (lf 1071964475265761348) (lf 1810643) (lf 1810643))) (node (node (lf 13490004101) (lf 3539277) (lf 13490004101) (lf 13490004101)) (node (lf 1417261) (lf 8265042148516679974936) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 7969876220142187741192) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990851) (lf 1153049061244076102) (lf 1990851) (lf 1990851))) (node (node (lf 149534722342920) (lf 900827137522073616) (lf 149534722342920) (lf 149534722342920)) (node (lf 1466419) (lf 13690847308) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 90169885884436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13429720636300764741676)) (node (node (lf 100615985488007) (lf 954870333990141982) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772813337) (lf 7896071250339426730030) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441748167) (lf 129754720993336) (lf 119311441748167) (lf 119311441748167)) (lf 7986815033))) (node (node (node (lf 10000375941) (lf 3162407) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 900799095546380304) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197695665) (lf 17181311131) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843421) (lf 17181573296) (lf 1843421) (lf 1843421))) (node (node (lf 42334217674763) (lf 3440987) (lf 42334217674763) (lf 42334217674763)) (node (lf 103915728511117) (lf 116558836432926) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614601) (lf 8707836055084459556872) (lf 114912455614601) (lf 114912455614601)) (lf 16443613413)) (node (node (lf 14161207443) (lf 10603749406) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 6715425577628246376478) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008921229187940496) (lf 101165136543766) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16040943791)) (node (node (lf 48929945329673) (lf 819754099167117364) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288703129) (lf 1008905279020580916) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798002144061472918) (lf 17181491270) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17248919741))) (node (node (node (lf 4764917767) (lf 3408183) (lf 4764917767) (lf 4764917767)) (node (lf 15637733541) (lf 6420178589958019465240) (lf 15637733541) (lf 15637733541)) (node (lf 1613893) (lf 81372987424776) (lf 1613893) (lf 1613893)) (node (lf 1826975) (lf 1098992670636671032) (lf 1826975) (lf 1826975))) (node (node (lf 918828891648401546) (lf 3244397) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11142328842320922066958) (lf 109962840309806) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8560226109437932765320) (lf 127552744914956) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040927463)) (node (node (lf 117108257235077) (lf 12886237248) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759956) (lf 1008893184392675358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632900) (lf 11812503588) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16309182643)) (node (node (lf 972861642219094152) (lf 109962102161480) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94905178124558540946620442) (lf 8265105225299742343240) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973385241) (lf 135255500439656) (lf 5973385241) (lf 5973385241)) (lf 140753999085758))) (node (node (node (lf 40133852274697) (lf 3178821) (lf 40133852274697) (lf 40133852274697)) (node (lf 828759099600830600) (lf 783709903281045528) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670170696942895236) (lf 792724803009429512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564942040) (lf 8707836088069808390212) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 87420906365063) (lf 3408249) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959783715651750) (lf 112162400469046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124504285601153036) (lf 108861181181966) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 128108541542600)) (node (node (lf 47832446984211) (lf 14362632278) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802102669479) (lf 1008900880974069804) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406084) (lf 12349472824) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023543)) (node (node (lf 122606218043535) (lf 94567664025616) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953559221) (lf 10403037198) (lf 12953559221) (lf 12953559221)) (node (lf 1008925627905638552) (lf 936857585284857894) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3449251))))) (node (node (node (node (node (lf 1138821) (lf 3178761) (lf 1138821) (lf 1138821)) (node (lf 8191210140077751713934) (lf 109960827043856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548461) (lf 140747555692566) (lf 1548461) (lf 1548461)) (node (lf 761939) (lf 140751448358950) (lf 761939) (lf 761939))) (node (node (lf 9740205143287027277828) (lf 3211591) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1044936280432214152) (lf 810731501045317656) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 98531217821732469624815622) (lf 972874285662797832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925349) (lf 972891882009591878) (lf 1925349) (lf 1925349))) (node (node (lf 6420178585566483398790) (lf 3187075) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702701) (lf 109964048269376) (lf 11879702701) (lf 11879702701)) (node (lf 130305886871749) (lf 130851414065166) (lf 130305886871749) (lf 130305886871749)) (lf 15906726091)) (node (node (lf 87421443301523) (lf 15033172035) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015642742935) (lf 810743595673223214) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834291348) (lf 15570698344) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 13798700558169410289718))) (node (node (node (lf 2483101701) (lf 3408159) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 6715398548333900709904) (lf 15369347237) (lf 15369347237)) (node (lf 1564847) (lf 16375832692) (lf 1564847) (lf 1564847)) (node (lf 1826971) (lf 972886382975057990) (lf 1826971) (lf 1826971))) (node (node (lf 7379382255801213173892) (lf 3539279) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068316684945203691532) (lf 7896161310237346398232) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933166948361) (lf 7969885227341442498568) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258181) (lf 140753059315816) (lf 7047258181) (lf 7047258181))) (node (node (lf 114908697043081) (lf 13087473688) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282388627) (lf 14362001486) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879339945998) (lf 127553281785876) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 15906676909)) (node (node (lf 7896026205551489900690) (lf 878307491996762156) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953542169) (lf 1008901980485697582) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804250415303) (lf 108864805060676) (lf 135804250415303) (lf 135804250415303)) (lf 7047159865))) (node (node (node (lf 13221798021) (lf 3391789) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 95667712540696) (lf 15503581351) (lf 15503581351)) (node (lf 1153027620231119024) (lf 140750642700356) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510338135) (lf 140753059053672) (lf 6510338135) (lf 6510338135))) (node (node (lf 9887797105876965343236) (lf 3375457) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707655931444491223180) (lf 100067101294636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035269) (lf 81373255860236) (lf 128107132035269) (lf 128107132035269)) (lf 15369543845)) (node (node (lf 46730922074131) (lf 11678277678) (lf 46730922074131) (lf 46730922074131)) (node (lf 101716973740181) (lf 7084369466302363254814) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309199059) (lf 127553416003606) (lf 16309199059) (lf 16309199059)) (lf 202317522370664)) (node (node (lf 10330573028832560971784) (lf 1008905283517022260) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 499763) (lf 8265006136212335362102) (lf 499763) (lf 499763)) (node (lf 5973401685) (lf 16376266868) (lf 5973401685) (lf 5973401685)) (lf 140753864720572))) (node (node (node (lf 13355786375) (lf 3391803) (lf 13355786375) (lf 13355786375)) (node (lf 15637733513) (lf 7526983234382605828120) (lf 15637733513) (lf 15637733513)) (node (lf 97926681115941660810297348) (lf 101164197019656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 193520556818524) (lf 8560181070686570725444) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 25840603766799) (lf 3441009) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403519221931) (lf 123156980039726) (lf 131403519221931) (lf 131403519221931)) (node (lf 5167996939) (lf 891809492638416908) (lf 5167996939) (lf 5167996939)) (lf 16040911047)) (node (node (lf 954862087250813074) (lf 13423370312) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638441930791) (lf 8264925065921484406828) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307530389) (lf 135250937036836) (lf 119311307530389) (lf 119311307530389)) (lf 7852564533)) (node (node (lf 253979) (lf 123158389325902) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 1008923970718318670) (lf 1564851) (lf 1564851)) (node (lf 119311441764553) (lf 17181818990) (lf 119311441764553) (lf 119311441764553)) (lf 2105537)))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 117657408552976) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 12348489755) (lf 4362592287) (lf 4362592287)) (node (lf 778315) (lf 1071957878195994680) (lf 778315) (lf 778315))) (node (node (lf 110511187370119) (lf 3375433) (lf 110511187370119) (lf 110511187370119)) (node (lf 7181033515) (lf 8264961083723387158552) (lf 7181033515) (lf 7181033515)) (node (lf 963880284776317062) (lf 1098975075229401096) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925351) (lf 1098992671576195142) (lf 1925351) (lf 1925351))) (node (node (lf 783713206245908614) (lf 1597475) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11879702673) (lf 117660629778496) (lf 11879702673) (lf 11879702673)) (node (lf 114912724033677) (lf 882802293517877262) (lf 114912724033677) (lf 114912724033677)) (lf 15772246187)) (node (node (lf 100615985504407) (lf 783715955963707422) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925158) (lf 7084369475098456277038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254295) (lf 16510222454) (lf 65426915254295) (lf 65426915254295)) (lf 16577781943))) (node (node (node (lf 4630618117) (lf 3522847) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 7084369458605781860368) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 2097179) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 999920077649821850) (lf 1098987172541661254) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 11476787339) (lf 3408215) (lf 11476787339) (lf 11476787339)) (node (lf 11068532865973856010252) (lf 95668115193886) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12101532535098123534344) (lf 1044949471886901256) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7852564549) (lf 140753864622196) (lf 7852564549) (lf 7852564549))) (node (node (lf 936845489248256140) (lf 864780748853870616) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1482805) (lf 123159664394326) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 140749300727828) (lf 123709085556881) (lf 123709085556881)) (lf 1957999)) (node (node (lf 1253401) (lf 1008900885470511148) (lf 1253401) (lf 1253401)) (node (lf 106115288719541) (lf 7379517383576880857140) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164759) (lf 135253084520516) (lf 135804116164759) (lf 135804116164759)) (lf 1693418338057388088))) (node (node (node (lf 1543577607) (lf 3359023) (lf 1543577607) (lf 1543577607)) (node (lf 100617059360903) (lf 109961363914776) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 1044953871208480856) (lf 581699) (lf 581699)) (node (lf 6376054815) (lf 936856486981173304) (lf 6376054815) (lf 6376054815))) (node (node (lf 95117487743109) (lf 3490145) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 11543363628) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 91268860657676) (lf 128106595131529) (lf 128106595131529)) (lf 7047274567)) (node (node (lf 46732801155093) (lf 12080144436) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 7527136360068471586846) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929188018558074372242) (lf 114361021677590) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7986913395)) (node (node (lf 101715094462601) (lf 918841539252813888) (lf 101715094462601) (lf 101715094462601)) (node (lf 516147) (lf 918839882334961728) (lf 516147) (lf 516147)) (node (lf 5973401673) (lf 129756868477016) (lf 5973401673) (lf 5973401673)) (lf 17249001695))) (node (node (node (lf 11208417415) (lf 3375425) (lf 11208417415) (lf 11208417415)) (node (lf 12416491657) (lf 6420241640352802766872) (lf 12416491657) (lf 12416491657)) (node (lf 112713432342661) (lf 118756383326216) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345490649) (lf 1044949475913433156) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 43433863536651) (lf 3391859) (lf 43433863536651) (lf 43433863536651)) (node (lf 131403519221903) (lf 112162266251316) (lf 131403519221903) (lf 131403519221903)) (node (lf 1053954476615417994) (lf 1153040261258608652) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 15503777959)) (node (node (lf 1237015) (lf 1335374) (lf 1237015) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 7822230229749414133804) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007239381) (lf 107763280150566) (lf 134705007239381) (lf 134705007239381)) (lf 16443662517)) (node (node (lf 1302559) (lf 6420151563962208682000) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 96767426232328) (lf 1466523) (lf 1466523)) (node (lf 119311441666201) (lf 891809494249029668) (lf 119311441666201) (lf 119311441666201)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 3457297) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 7379409277394614468624) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575607) (lf 13288824902) (lf 12953575607) (lf 12953575607)) (node (lf 679963) (lf 972885283463430212) (lf 679963) (lf 679963))) (node (node (lf 110510650499205) (lf 3391821) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745452171) (lf 8265006119719660945432) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 1153022668803866632) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 8707836089169320017990) (lf 1990891) (lf 1990891))) (node (node (lf 1224988445433233416) (lf 878288798419763216) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 106114751766673) (lf 116561655005256) (lf 106114751766673) (lf 106114751766673)) (node (lf 8117504253868195217548) (lf 1071971070053826574) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 59930564993069)) (node (node (lf 118209782161559) (lf 864777994370547742) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 7527136368864564609070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103366625961301253300994070) (lf 13960151096) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 7986913369))) (node (node (node (lf 9463472261) (lf 3260709) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 7527136352371890192400) (lf 1368103) (lf 1368103)) (node (lf 175926223011896) (lf 107763951951940) (lf 175926223011896) (lf 175926223011896)) (node (lf 6241820749) (lf 129756332163180) (lf 6241820749) (lf 6241820749))) (node (node (lf 1155085) (lf 3539287) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 109961766567966) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147973) (lf 1107999866670202888) (lf 128106595147973) (lf 128106595147973)) (lf 16443580645)) (node (node (lf 10134659219) (lf 1008895936929988632) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 7084333437505344225310) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912656949392) (lf 90170020102166) (lf 114912656949392) (lf 114912656949392)) (lf 7449927727)) (node (node (lf 31337759301641) (lf 864786790463569966) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719513) (lf 8265006135112823734324) (lf 106115288719513) (lf 106115288719513)) (node (lf 8191327264458147414166) (lf 127556637229126) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17248985309))) (node (node (node (lf 2617368583) (lf 3375413) (lf 2617368583) (lf 2617368583)) (node (lf 11879637157) (lf 117657945423896) (lf 11879637157) (lf 11879637157)) (node (lf 1630403) (lf 792710509358055432) (lf 1630403) (lf 1630403)) (node (lf 15101321375) (lf 972891881070067768) (lf 15101321375) (lf 15101321375))) (node (node (lf 774698310208405636) (lf 3309923) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026049777679) (lf 98967723868206) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906121) (lf 108861046964236) (lf 128107668906121) (lf 128107668906121)) (lf 7986798663)) (node (node (lf 117108257235091) (lf 12214362166) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 7896125284738862252062) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 1107999867609726998) (lf 48933972254741) (lf 48933972254741)) (lf 16443662515)) (node (node (lf 119309428007061) (lf 963875884313002048) (lf 119309428007061) (lf 119309428007061)) (node (lf 417835) (lf 963875879145553984) (lf 417835) (lf 417835)) (node (lf 6510288981) (lf 17181638744) (lf 6510288981) (lf 6510288981)) (lf 17248805055))) (node (node (node (lf 1122313) (lf 3506497) (lf 1122313) (lf 1122313)) (node (lf 15637881009) (lf 6641611576436974796824) (lf 15637881009) (lf 15637881009)) (node (lf 8412670172896167502018) (lf 134149546344456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345474257) (lf 1107999870696734788) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 81605370723237347941498886) (lf 3277175) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458746023) (lf 123157382692916) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 11812323342) (lf 59928551661581) (lf 59928551661581)) (lf 860233)) (node (node (lf 47832447000599) (lf 14227767363) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407757334) (lf 8264961094718503436332) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771093) (lf 127554489745446) (lf 134704738771093) (lf 134704738771093)) (lf 16443416757)) (node (node (lf 10551960982613777399822) (lf 7822104113566684741648) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 114359612276744) (lf 4362575925) (lf 4362575925)) (node (lf 123709622395033) (lf 140749300875302) (lf 123709622395033) (lf 123709622395033)) (lf 3293443)))) (node (node (node (node (lf 1597587) (lf 3162391) (lf 1597587) (lf 1597587)) (node (lf 10773348927598900822020) (lf 6715389541134645952528) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292335) (lf 14496784472) (lf 12819292335) (lf 12819292335)) (node (lf 1810635) (lf 1098986073030033476) (lf 1810635) (lf 1810635))) (node (node (lf 10268844169) (lf 3359055) (lf 10268844169) (lf 10268844169)) (node (lf 24741897609229) (lf 918817892102406168) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745223) (lf 8560172030501967134728) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990819) (lf 1044953874765250648) (lf 1990819) (lf 1990819))) (node (node (lf 149534722326536) (lf 107212048023568) (lf 149534722326536) (lf 149534722326536)) (node (lf 3691421747) (lf 116561923440716) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 11812372500) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906726093)) (node (node (lf 118208171532423) (lf 963877533244899358) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655861) (lf 8265006131814288850990) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415315) (lf 130854232637496) (lf 135804250415315) (lf 135804250415315)) (lf 7986683961))) (node (node (node (lf 11074117765) (lf 3211559) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 7822320286348798918672) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 869299194305118384) (lf 891820488761327684) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832804045) (lf 1044953872617767000) (lf 14832804045) (lf 14832804045))) (node (node (lf 24740152582149) (lf 3473755) (lf 24740152582149) (lf 24740152582149)) (node (lf 130304812884133) (lf 117658348077086) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906183) (lf 1153040260990173192) (lf 128107668906183) (lf 128107668906183)) (lf 15906676933)) (node (node (lf 14161436819) (lf 13087522846) (lf 14161436819) (lf 14161436819)) (node (lf 93089501971846011145191444) (lf 7084360459103108497438) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 107762206408726) (lf 1728595) (lf 1728595)) (lf 16040911023)) (node (node (lf 48932092846101) (lf 864790095440904244) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416622745) (lf 8265105214304626065460) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 14497218648) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16443613373))) (node (node (node (lf 4765048839) (lf 3424567) (lf 4765048839) (lf 4765048839)) (node (lf 12416589991) (lf 6641539518842936737816) (lf 12416589991) (lf 12416589991)) (node (lf 46734412161093) (lf 82472499068936) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 1107999869891428408) (lf 1843297) (lf 1843297))) (node (node (lf 918828891447050372) (lf 3244399) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11142328850567594852366) (lf 112161863598126) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560262138234951729288) (lf 134149814779916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16577798375)) (node (node (lf 117110136316053) (lf 12885450816) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 7896161313535881281566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762089264516544363790356) (lf 101166076067876) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1108019665060905138)) (node (node (lf 972878684850667668) (lf 109964249645128) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564861) (lf 1008918473160114252) (lf 1564861) (lf 1564861)) (node (lf 6510288969) (lf 17181769832) (lf 6510288969) (lf 6510288969)) (lf 140753998954686))) (node (node (node (lf 9739988966106397196292) (lf 3195205) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936280432230564) (lf 8264925054926368129048) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8412670172895966150788) (lf 936839991085285384) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153045214564942032) (lf 1153040265016705092) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 96216999387271) (lf 3424633) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781442908838841073806) (lf 12214452278) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12249124504285601103884) (lf 13959806990) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 1925227)) (node (node (lf 30238650327047) (lf 14362001475) (lf 30238650327047) (lf 30238650327047)) (node (lf 135802102669463) (lf 8265105209906579554348) (lf 135802102669463) (lf 135802102669463)) (node (lf 8117540287063797563540) (lf 13154779204) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7986896983)) (node (node (lf 855771350710796430) (lf 95667175669776) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559213) (lf 9530466318) (lf 12953559213) (lf 12953559213)) (node (lf 977398781112287384) (lf 972891879862108198) (lf 977398781112287384) (lf 977398781112287384)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p30131 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40162d3848ca007131c35c86fc8357108c3ef41a7835600440d350019bd635a419e8d2a9fff103c3258f929ffb04dc0b14ffb8cfa134c33f4ff987be1f943f0484991d62122426c87b10993fde14582de8ad715ac3174ff58156035a7f9c19902760d841e142558842109412a4ff1883e0e327f7c13703493fb62eb8a549fd7030c591421d841200b4152821c9fd31d4c3bd4ef583d23bd43174fe78cb606a27f2c6ed04a913fe20c84fe9fc7042c14980ab05953f8618983ff083a11127efc313088921ae1ee887b10d5217e480885e9fbb195c33d4fdb815603627ecc5470ebd3f5e05581089fab084414980209fa70dac11f4fd1883210fa7e7c2cf0e813f3600986a09f971b6c479c44f09091dae227805f090d088635882210ed620dc47088f29f930c841f94fc7841e1ba43504fc5907a201a7e1c13d0b42153a7e0c26f05853efe040883390663ef648488089f77158c3174fb9810222164428907100d3ede008801702113ed63788280915724044554fb38f2a363a266c455099a00ec23e4fb18d421d643174faf89961bf27d6cc2b183e1e7c60848ff881a10c23fec7fd11fd3eae2268464999300b401a8cc89f53241c4424fa7841208727d2c063014d3e8e36e86fc9f4330ac60f879b18413e7e15983f29f3b1d543174f9b866e1aa4018821e9f331ddc3e34f97826e05927cac1910cb6081a070c65d08521f8206ec0dd000e038276dc4211db53e4e7c286649f2318fc23585169f1f19643c887de9f1b079c209817303e93e2e0f3841501ea07da7c4c7730eda1a827c3c6671f0b10cc7c1c8cf11a221da101c1e904053e0620e86550fd21f7c37284010c7a1f24382816c9eff19547bf44ff85220c2418044fb89f6182427f4f7f8fd23df620e87e09ef716647bccf211051112632187c882db1f1c3e487530d7a1a820b3c167001205b2223c44907be111a7bbc04508f11fce40487f180061fcc3f84f6b8e1613ba7abc0ad0a0a036a24ac07109293c2e1848f0a90472404411449588ae16cc37584949ae3109c3f14d398d7211da087c04f00a2014c026804b021e33f46a08d811ae20bac1318db71a721bb46dd879d04be365269cc2631b6e083c12f82551b2a0e2c3ce8dba891f1aa410e410f8226013c028804d0096115c2478c0519e234e469d82eb0dde043c24a8f2d0cb61084101448f80a20134025848f1b0633fc6b982eb04c63cb412f8dc10716365c3ce8dc8891f044c028804d00963dac24786ef1eae097c7bc8f7704c63dec6814f798dde097c7ab82eb1ef23dee68087a719f13d5e22b8f569ed7115c6b586ef1ed53de617582631a053dde79686ef08ae043c0d084949eeb108c3ee4f738b4e124a7b8c32907e53dbe190838e9edb101420382349aef0a7418d448f8096123c6bb8d74891f115c2474d7780963d6c6bb84571ede12543758f6c9edf012c7ad8d770b663db63cd8d789ed73d6c7a984951b0e12e42d98d850f36363a7b4c5450c5d3d9e25b8f589ecb143429b4f6385220b0a7b0c6c7008e11ea440c8c511013d7e48488329ebb1d4c3c9448f8b5212e42474f5b89763d663708f529eaf16a425c84929077010c1ab81688ff71fec41d40b583da02d2174c2e905c60fca7aac457091d3d4e22b84909ea31bbc17e4f4788ae3d1a401c82f0cce200c4694f3d8c9619445be48259e7a20927a7c5251e9b1ffc4154f4b8d821cb27a4c2550dd21bb43f14f478dde12427a2c20f04a93d0e09d81a29e8314ac33d4f3f85220c1c180489f913e3cf648688c69e77055c0ae80209e730a441804f378c7e15fa79ac45709293cce1838d829e630f04189843e9e5f115c37784949e5b083c37782549e5718ec29585169e5315142c24f278d4e1aac3a64f25921a227a40ec8e11039237647a88dc9e47242443f48ad918e228e48688ac8fff1ffc45148479216211a45ac8d111693c863fe88b09e3f22d446888609e3b220446288389e37190c28e4f1983d207b40844f178a0618ba78ac29105f93c4e36f86fc8e530a44394822705891e963d287a10f4636623d2cd9b0f4a3732788cda11ba61e9c6ed4f0f87e6085418e83409e1b1d24474c7ff11d13c2e1ff843e9e130f0421f4ec1877a3b02783c21104260fca782c29105913c0e276862e9e03101c39587ca9dff1e5c3ca8dcc9dfb01a40844efb88163b7240cc0e3100321dc08d880110313be61e18d7c9def088c20182c2840b04141024ef5827a080a779c87110b3242c42c4ef188b2116c3174eef8a0a18ba776c5c70a821582775c7850b8e1934774c5410b313b9e06a822f05953b961908ede9dc703a47654ee181d219447654edf8522100c1f94a3d86fe1f8a50bca3d01ea285a402c805115a166276ec31f06e53b6e0f4818f04053b6635b86fc9daf1b0c23e4ed5906220f6483883c9a0f03d439c8d06821b0434007810e91ab21bc2174879900621e242ac80310a91fbe3f788d50d0521464758850909f24344274ed3826e0082768c1e904093b3e2a285809d9b08a41414ecb83ce103c21981f71d9321bc763c90d104920b6468882c9d8b18242934ec387763b061fe843e9d7f100c1624ebd8c92199a21bc6970d1e07a41018191031e1e4a21ac437078a10d275dc1e70c96103c0fa4eb98e721d2a335c4eb0a2919a633586050cd13ade1d0840b08693ad638883f10c5d) (ReplayFast.packedGroup 6 0x7447d2509f882e3b0a019c033066e087a84ec05b06d208fa84dc6790a7542662018f04a12f034c28c4ecf82be3b3a0c5c18b0281425644187fb043d155e2ab906891ef23dc24350939ebe0e7c10f509186ca08fa847cf5f043d161e0338586906f13c429b481d903a20da811c2ef02153fbe177904290bb20244038f5f107a087c7d3823d047e0fec199828b08220f7442e83728a3f014483145198a32187c28f48c18db6017c41e9023047915c609b88c11fdd159e2b88566a08f0174823508d8cca1fd4464508b86420d62844c3291fb1421e14c86a088ff15ec23f50858dba40ea841c42307e5420631e87c2a0ff0de40d4504d80b6413283ec6e71e6927e62f085cb13f141ee21490798cba3b4283bc159028141d60bb848681ef0f7c1cb4003800603da408c03b0d7211ea001c811000541c68138486a0af15fc3148516a04b19741005019a0e223ca807c65704013fce2bd8ed69f03019c7aa4f4989da02d2788c3ed072d3bee3fb88429537172c2f08a9a921b1b4411e490b8dce124a445c88b2065241e35f847a9203108447cc6571da123de4468553047923c6377849291df04dc7f948eb80a2403a110c2090441238602e88f891b3083c7a447a58f4a3c4246bc455204923462279018919f017c82b448f8412123a462cf811efd07c60f381f083ef079c0fb421b8412086a10cc2090431087e104821e88c711342314469889a11a243dc39b1df507e60f381f883eb079c0fa41f383ce07ca120c20b048108e61058238890f113c243423d841608f211dc20b0475081621282048e530c1c394486390f6218a417c87b105d206e43d881a914b2344467489b91a22292436c8d111351fe643687f8901b21b440647f7918a1fda449c8eb1125205e47588169123240444848bf921622fa3fac90b0fe90f7648583dc912f242c44b4867921a219a42dc90d10b5230e47088f68fdb241c3f6475191e21d4245fc8ef0ea11a0e46c8682917b235c34146199186186245dc8bd0c3122e645f861890cf22e430c47f5917618621eec86707b9000e3fa80028fdb1fb400147f78fee000a3fcc7f9000541ce373848ca0b7016482d50098bca4022819c05f20650e5622b8394871312841c4500b88ae402a12ac20f04a90876356821c9f87116c7e14fcb80be3f2a7fcc6551ff133260188cc89f2b07a47ca4f6b88b23daa7c5c6511f153dde22a8f769e1710647854f6d841a3db269cc4551a7105060f581408537084414d44ef88b213ba11ac20d046911e622a847888ff115423f449388ae124a196c2130659153e22d854e840307a4100420783d2081a0ffc1e903fd11ee22a847a88ef115423b45b38dd616ca822c21120893e3e2118f8e9e5b01cc7964f6188aa3d82780c6431e014096287847aa03b0fb41f4838e9dcb061c01048c181f20082166c13720490b1e16383e30599156630c83dd0ab22302484c4a5203922c6033887f8dce3d4a260c4c108ae169c1ca45138d7e144a434c41f1dc9211609d81a88ab32344434455390da2112242c0af0215119e37287050d411196019844f107e2114484886d10fe22342328467090e12142ac85530c9a139430c88b10b3141c63f88886a00b1bac802506f8aba41b646488a9921622a280ec44d0d4e4072823c44f208d3cbe376837d1eb915e60398f2e8ad715e42b5506b84160b5c11e5069889a119a11fc20b047d413610586d1209941163849044a0cf10141f950658dca40ea7f2c11501010e2e037820f07163f92831c025037a020a823c58d090d22c64588901117940562d8904691eb01c480a45678ace18ba2d9c45700e216cc249449188ae019c24848db9212236a46fc8f511bd412e0e9904aa0c315cc2ff502f8d7215d48174865921a21941ee4faf8d723eba81fc6e1207d417e3a086970f25417635a8086a0b71b4c29088f2a0b31a5c3a0505786d240ca0eac1d50072029a82ac41d1d85161e22b86e1098612422c1c5830c3a161a23ec45508f9414e3438740a0a318a431285b4a09f0f8c17d481f920e207a826c369047d144e22a80410a25412e2d5837f034d3f4e1058fd2a0931d6c1f950158dc2115c25f9014a0470b3c085488ba046222a289c51308f540fe35c903ea08f16b43174f7388ae1b7c25f8f72a08b0b9415980af05350e26029902c87070e0c1c483f291f31b5c22790190b26222c3c388c511f1410e05581210215410610580511fa71b647e940878e0a1cb2042c42707e500060428001010d40fe25b86fca07b11340148466a0771c143a0502f88aa40ba81cc29907e53ef67de887ea06f00a42aa503584161b641b6823ea05f0114817503384161b6c11f5031885219743ef502f899611f2816c44f0dae162c243502b885240a632e8202857b001400a86c30ae611f2158c2bd05620fca813cf23110d40961a98168a047231442145a58b4a16843174555889a1abc2aa84668b7b1ef41f945bb8b76188c2de4f4780e63d1a810c5e9203f15142dc501d8aae119a80dc6c30ae6133276bc4551dad406636b8593090d405e041880b918a202a1cac6eb00ce124a1c9c39307ce0e527cdc2091f35204647a8810a02b16a42495013801200140d15011800a0692807c20b047a40367e28082891b115c246500b80da12421b1c22902c20d7e1b183e106bd402631c86530cf5401e0c8865b0b71)) (q (ReplayFast.packedGroup 6 0xca40fca01029e27aa0c2c831103e0612911c14f043d2fe65fc862707d60fbc315875f0f6a1f7a910c6a71f55487e3c885bea43b12cc8f74c4b8dd20bb481d4c4598961274622520983d607b4904521b83d607b434c869b004148663728740a0c73ef48315217824a3c6290ac49701010d5e2bd835682a71ac419e8152906720cc7cd51f98d8647e2909ced51f4d23ce24e88f2a42300f406b520f83d607b4107807300413efe7df8fa6a41b17dc2f6848ca01b4034486520b800a0442627cec908612126424887498930fac31387e097f31f340b644f389e6219a5f9cbf317f1310e0dc858d110930fe61f8c4f093612946244c3f987e311424f8c42989f313c62552098d161a3401051e98d7e00ec26491e8a3b7476c60a52078d321a2c296872c989f126462752059e3a3eaa901c1eb03da115401d8020a4030efc13e51ff9f7a118a8fcc4c523f147f636f87e2a36b010c8da4fb980a63ee41c44bf5892e21fc5f984ab0952128c8fe4bf397ea126c5f94bf797ee12a46204f5187e20fac0f681e902223d4480551fd9886477c61f51f58d7e47d28fdc4c50a1a47e62b98476a3ef01147fe51f58a1a021a8f9c053090d0d5e1ab816aa3e31c147e351ef8d7e47a28f6c68f0e5947ae11782c2a3d3143423d51e780a647960e08082a3c7089402451e18d6a134437e51d9a3b208728efc4b910fd477602781b100fd476e60b849b1841476641c880b2195475e33c8532a3ab1b7480151d38c96465a8e8c0a309b93f167e28080a39f103c21851cd82ea07ca7ccc641080a3e628e5c245048e3cd28e4c24307720a128e3c15f077e07828e2c40b06de470e21891c190be21ca8dfc70b0c5d46f6108820f05f5067e0cd819f004146ee2dd85bf0a8a180a8dcc5450bce15fa8dbc24b050146d61ab8234a3670a5c18051b18c6a45428d7c76f0eea1a823b1c7810ec61eb28d6c4210cb6068410151ab8d221a143bd51a989c2136c3708f34a34f10840c781fe8403196c0c88200a34b14948d1c7ff1165468632d81910405467e210819d03fd467607481f72337209433451998cd2046c40dc81b11a5465e0fb82af904a1992155c2af07920aaa737ce6f195e127474451958e0e13ba8c9c30f026146467e2823ea31f15042e48560a31b027c187824304f945561fc9154846b1b1411a518b848a09f2181c6590fbd0bfe18183e905fd46262a08866a30f090c1c951738f2245ca5d7c3a907462eba8c2c243203a0bf2887c3a9221d460e2118792a303109c3f0517f87f210ba8bec77d1ae145ee31e86550fca19fa33dc6530bda19ea8b4c63d22d145e6329867ca25b100420e87e70889446e3f484010c7a1f1c896911b08021fac869517788021f228bac3fd077a110a8b9c197072145c620e916f8fce110a8b6c7e70f8d437e20a87390ca2139407a90dea2d703d442ac2df10aa149a760c4191d8145a63f587c8a2cf1d642a7516587fa110a416c2df105a214a870c63921c1458e27e860f0cc145861eb8340a2bf213c16f515d8c66175c330515b861a11128acc5dd0f5943b620087e721d93b061888ec0a2af175c2b0515585160ab28a9c0770505454627284fca29f05bc04f81daa29b15042e38598a2971af43bd86970e5945263c28372a28f05bc2cc5145876a10fa890c63d080e19543f284230f921f7c3f08721224145060679140a2870a441858427060145060648020a27f0c54111827ca27b189428d513b8d7e11f289cc78510f544de124838ca26b18f489651338c7a1f1a898c4e509f144be3f287c6a25b19543f2867ca25708dc1b851298826193c0c0878503f20dcc893c85f10514496361847aa2471f943e451218dca05b288fc1ed07e544762a48140920b21e4482511b8bda3dfc20e86550fbe1b947ae4f3187fe107479851198446445488bc7b505894456111835aa1d70ffc18490eaa22715142db51118bae443e3b487aca21b194c2f6867ca2171394293510982be0d72883c06b004144164528660a207034c16451019e9a149a87fc6571db543f620090eca1cb109487250fb8b9619a287cc6eb091943de328818109063d3c0fc50dfa1be149a87ac36107da0b12879c5450af943c63f48444a1df183c27e50ed862243ae20c8444a1d3159431750e782ee0dca870c65321c1439608088f8a1c717cc31c867ca1c3179433e50df9e9a07e242ac855114d43763758490a1b713bc31750d9808a241a86bc24305f543560388f54a1a7105c1db8442a1a3046c4f7c8171055221602884a10db6020c442848693db27d44f780f513d9433e35d8fa29da701a476950cd8db608f2833c77b0642419a41dc5771075432e041810f0001432632a87dea18f01b443f4909804a418c7de8908a16b3f3c11e50598d2241622abc025094e155a363c6c721693c7e1b98f1f0b314316419821ea187196c76850c18eae0cb285fc04108f142f6386829aa17700a404150b98d2e1a1c3bd4fe5804601347f24169826e0d3c0b450b78b5212d447850b5808e11f22cec5a30b3a18ba0a9c153043d42ce1759042a1630b5c48650af8d72131c46b4ff3808a3fca46bc04111ad3d9e0398f66a1530ce485450ad80e23d62855c6b31f5512ee37084baa1531ac410f50a789d61c42852c321072120760348fe282a720740a950a38daa08f225dc4bb20154286092810a9f4b) (ReplayFast.packedGroup 6 0x451a806c423080a0ecc19081e9031e48d432e8f0707e60e44376829521621edc77891ae86973bc40b641e3877e4b640f1927b1b4a4b641a5473384520d62381c22906bd0d2e21a886f10e2211c5828ad508160fe43818d7d15aa044c6088405084e0d2c1f98289052e0b9c39987130f6a0aa410a835a8e671ccc1ac815b01ae36746af82a519a51c0e56a811301ba2c8c0618cd286970c8c19283ed13123b1c202842718223c1c0d786430e061ed438f872506961a841af824702b64b8496647038c8613c4607870286970b3c1a5826b04ae09b46908d6d18ce366c02880250dee4032970c4270cba3bc435092a90e7e0c12399c26d1b3a367c3a18d9a8e0710143e5832f063a0d346098d9d1abe219438186ad05421cca93dc1e325c2100c35e8307022649ea98ac11325cd4bde39087270d414b9e29c8d96a5c30a442018113060e493477b91192466084c192872b0e421ed439386a125c2006c06c41e383c60efc089831b25ed4a2e18d8d7ca0f31ddc2c141e3877e4a441978113160a2b9c1d1843510de21d4763884f10b6205c474822320f22b045ae92e71abe07c40b7828f2292365c08e853d00ee078a8a4c29d09e21cac6ce86ad0e67086c945871c851f0a3c39982dea0f3088c20181e9085241e41f9831d26260b2c05b811b01c63e548129149165d4c4e3899311a5de1d2283cc429051241e4071930fa5de0b7a986c0e71d9533160748cc4a617090c91a5309a2fe2b52983c1d304054c162079276a6071bdc3a65301832a122c2dd52ff88be13ea97ec87508594bee30e86290a394be610992a0a5ef2c141d18d7ca27b186c89e52f5852a0fca772c18d1dc94bce9738ae6a5e3120c6d952ef8e722ca2976c42901c641e2975c4830a494ba676481f4a5cf2b0496f8b2ea5cb10540fb52e383d60c8c76f41e38bde078a954c10525514b86117815b06bd4b7e073841524c54b76035810aa5b7038c81252d987462c127edc22f1fb54b5e23591b8a5ab3b440559280a5a7197476d52d19da202bc94052cf803e0692966cac1259749dc59452c98ca23e32963cec903e12a3e1d683a3151d4b161f682fca587103c1d68c4f24794b0676481f6a57f10342078b3aa57b1c1416252bb8c5e4ae62769280a56f23640359078a0a71a1482952b582ee070a959c03d02c94ac61f982950e814abe41e823aa55b2aac0c08a6ca5570fb41f1835aa553040c01052a784063bd40d44bcd951e2f340ba8b4a8ebf0c943af52a58a3a131428d52a3a49a4a7a950c32300414a7e2018edf1e0e0c9435052538c7e11ac929857c905b3e2c20a882ca4d71e3c935529d848a041417f529b89d613b414d5299884e1e3c3c590879e0e421c1f95297881e102c5a54a3d8cba28f41015291881a4a4294ac0e919fd4a4e1118280a523102c5ca4f39884e3ce2947c32507e54a3634486850f2549469288360a517237441a481d84062074768528987e63c1c14a86a0a50f04349435271880649c2943ccf716bb2d745d380e916752d7607380eb16b94a166278f8ca5070a4c085528184063b44034810aa4ff005c0d4527d80c2409293dc5391c7949e6057829aa4ef03a432881f6a4eb40c490c80e08b0711ac2fa8582a4e714e46e55271858a0d141f9526f8cba10a43f1526d8e7e1a82935c78b0d4149a6397874aa4cf0a54853526586fe080a76ac21f1daa08fa931c64f03ed49863978748a4bf039c0b981f0a4bb1cf4853525b90f210ca92cc42107e518664178618a29305bc8a452578302193c0fa5255860e3c12929c6290a2949461f682caa42f088c14350f7882643da8f3d24f24a13d4690b8f50a33b19248ce51e580a247928ecc4a123cd3ee601691d897ef12847dc4bf597ea2fda8abc63322ad24262528908a46f106c91c52298c8e48da8eec6b1245123ce02988f2a2e7108c8b951cd8c9e473288ac02523b9432e01190caa163100c88a451f8956147a811c125204541fe02890b0953704ec83f47b38bbe2a6a3a8c7b30ea122fe3d988bea49b0c1c92650b380d642ca855c0352155433602f90cca2e310048b85037894e40da85bc071216d401622b900491a30174468520f883623e2102c1e9040911fe361847ea2d3115c90748f1880245a2408c4cf102101ce03988f088cf10747be84670fbd494632e80e120623b6c3728792a49f106c8d0524d884e1cfc1238f14a2c34584153524b8cae17cc33e52499ec2144c1615247880a057c3bb835c9fe3090c7f841ab8caa06aa922c1731d75490e1d68434a4833dec0fa523f87d20f7c18a82c4a47b193c0ba81f4a47717343345239862e111291bc5c31dd1435e20f90d68c33139431b8618a46b063c210838ca4670fb41f082230589441e17e83010156441a35ec72b0891144631a86668a0f141c288862e86ef1af48f8437586ee0f3c1ba52318ca23d3c0f9425584aa080a917c64d0a8246968d28596921b0144486447f808a11fa916c0350d6641a25eec5e30bc2174c5ee521780da485a915cbfb022a2ff2914c33d043d47ee35f91faa44f09a41ae4f1d80d20442515c6b31e3927760f581ed13ba277c0104a17942e28aa78ec0351e3942d636d805f107a42d2912c0350d663e9a0d6c24303593f3600a8fcc97f31c145fc4f1d9f563c747d351ef898e47ba80bc0330376405c41c4bf987ca18845fc40338d66))) (q (q (ReplayFast.packedGroup 6 0x5929bdc405001a46bc7ebc35d00860d6a17ec30105fa01ac7eb40db801e001406d536d8036003406b511f88d2447c06b5321880a1ddc32087ca97b741ec2128bdb0889427e08980dd26de4db25edc2ef01c12a3e547937a887f0eec21f4aa9861a427a54eca9d0bc617745ed4a9d9552176c54e4a8f951e4c8221fc1e3084e0ff4186843ea6f72a3c5e34b6182ee05cc5b053798d2e1a3c3c953778bce151479bc46b1e6d4dce376879285e71f34179536b8422083c17e530b8cb21f8a8dec10923794a1e12382fe85e70bcc1c751e98a8a179c31f846b0af940de37b8b1a833b06740cc80209f6701bc17d473386424c2a357c41324ed130601e803f06bd11a61f6829701ae0d1601e873283c720740f1832f022610149b9936b06364a1c668936f09e2190c2608c65022a008c67b8d8323d21f1c3e58d8d0e3e14346bf86af24f20d146ae821f107222048558469206e125c2a886031b090d16606834504e20fcc6c387d11f6547a640e928703c6044c9b9831b19a20d446ae8d910f6a36241528ad48983207494381e302264dcc18d8cd126de190c2788405065e09bc13d8d5d1b0e00b4354821f107222049bb87cb1b1a1e543d08d8f1b0a13046c08d8323d235fc24d90aaa6ef044c9b9881d0636078c9438cd126de09bc6ae832f04f6361c354802d043e20e444084f10eee1dd437b92211afe00ec23e84c91b054816902821e9ed318fc7b45287903a044c9b9831b02264a1c32e842925a94dd6002810aa6e70eec0f153718cba4a029b7cfeb15a942f605790bca6db334421e8ce2a6d70efc0f153698bba2fa2159c2b326bd3ed610a8fb4a6cf190c224871f06954d9693e80a6a1cf1e1487353638a8a16142c085e70a254d862a6862ea6bf0fe4219535d846e0e329adc8291046070a9acd1ad0bf94a1e0899286a6af0d64362835ca6ab1df42df531b88424c6a92cc32124b14d4e145882ca69f0d6c1f9821505120aa24f7d29b07e5045e4f7811683c72074089917103c54d364168b288e07056c381534780d2068a9a0c65b040d4a2e3268f251146149c309859883c72c440f18a59075a4a2a970c32125c14cf63c9926ea623196c0d08206905b1ce441652e78f0a15042e381810b311fce3f98082a56749e41f952a38de21d3293dc16f0385497e1d68938a3fb197477851498dba47f26cfc0eb023520766cf87270e42262440e8307181a109c951481da6822c446cf881d1e024d34389811315ce45241cc843510ea23a49885149a1620c8454792e69b3f20749a0934d0446100c3e592950c3619045888a59165a2b9c2068d9f07320ec421a8b0510de21d443985dd1d8e205c411925f158210a4768820301c605bc08d81c3016e050c9284d9f8446100c858835f25560c8c95982ca903b20743da872b022649ca40ec113269a088c2019295269e4d1c9a7840304464a549a986bd02264d34197933d151e4a4493d8d5f1b3a21bc52c8ae7160a4524763870124be367c56087d50fa6207299ec7770446100c190842306b24d5499e931d003a002c0b25355852a4bd416581eb25654c7621183210eea46bc935931ca6a7044c9a6822308064d3c9a9934787624a44582927b14b22b9c4378ec724be2b042149346a6a74d3c089934d14b20eb497353518e86367a9a7d34116214d369a0934b83c62c429a4c7850a8249063279240a68f197440e529585220c1c16240658a724a52030c06100ca0bea9a2c5391b054d0e1f6834d05890d2e81880e10cba1b941a5534188060c4c1dd9341087d382e7078e0d0e86382a9a0c3bb0626100c1f383e92232111a99fc7e721d54cf6006801f02c94cee20d8442a673100c3ba87270f894cde074811ca66b126c652533386420e32998c3b1256d4cbe03e85e3038949f6031927ca65b080c0348ed09b1735ac67b82d71b154cae03181a2a6531bdc3a553278a9e18ba992cdcf1ba21d0c6e6529fa53e4c8e03181a8a6430e9454b531f86263b0a721c41b1d8539067218e3f0e86390298ec24b071d4c6e0ce9136981f109c6075319863a0d8298bc16f20494bce2128ede9dd3172477452e183420e4296ec16f04054b360b98d3aa57f216c4278ed10406038c0b782d907ae0dba95bc65d08524ada94fc323026e0d6293dca8f086945563c887e2a28f21bc21a50d187f22b52806c3c90859379e0af835e985f3c645fe4c138a7633fa607c73f0e7a4a7a4f3d27701d24342173c6f70f610ace42491548563304c60783dc83c7078c15882b307660c84202841f1862364478383f305ce0b9414c8ff11eea46046f38d0d092a1e3c30d8dbd02da14844f342b383c60ecc19082b1080a45cc15984f515aa2cbc56083f9081e193c219886f1d8e07d40b78ff089eb107c0f4818f246a0fcc178902485670c841488405060e4462158c1e30562044c18d900d1b210ac60f18405201a1af41d98321248e108c8b98989130a2cb45978b230a8218dc61883f3052a451c9798ac1185e364461988270c9e0ac415987f519c613d46f1514787660c8491a90310dda46bc858500d87660c848b9900d228e2b545978ac116ba0fe43278ecaa28f108c1d98321080a044c0f4818f246a0fcc81280af25b940361d9832122e6108c923900d257e2b045ae8ae7165a4bcc597864f1d96171c2a0882b10520f244288f2105b208dc1c7838d0efa) (ReplayFast.packedGroup 6 0x19742148a5907864afc158814f05a642f45964037962200fc57b83f715ce10341d4842d10e61ff443a881710e22164437884f131210a40898f0f1646206406080bb00f2063c1dc90252576038c3be879105b22cbc01b910f165900de21481e91e0e4d740c790250c820d2c01b87ca80f32c4401f8af707ee1034216887511d21cdc43987fd1046205c437884f130e260c32e842914b241ec10191ad01c605bc597828f023a174c03c81c3028a1fdc3fc876727351cde39b86f30e954e6e3d687b10d9a1dfc37a88bc9e1f2c441fb83a90cba10a4787907aa7331e142e387aca72f0f0c98a535d8e421c9c93540378ec21ed43b98341068608540a18036a577409407192ba806f1df43e6926b0f5a0a5438885c1059602c401b81e0869710a40f48f0706961f2216cc3d7063a4d7416c4f0f8e563c043b0932d03d24b447878fe2a72b43049c7c0170022042a95dd26f271e0e4a85ec63f0cba10a40f4907b01c60b7c14483f3217a4aea9c9c46b0a754e4677087e71fc14e0e39493829fbf0ffc7ef434b8e420d2a95ac5d325694e3e11b872f05b94e363c89020a59f1d742a6832c978f2f1c9678bb6978f0ea41cf8bc6a7170ca41c75389863e0d029c3c3070486107c78a51c5863e0e6c8e253838522091c17c86a10e46429a195c32b07e54d9e34e801f0659451620b9144868b0c7c1cd8344a62f089404c8286a5470834107827e9fcf0f5c18e8fe6a13f089406a82c6806f00dc06c4f0988363c22770cee115a93fae38987489dc300fc98b8af716220fec7f58ee115813fae98b8b11007e2bdc84f84250cba0ea421a886f10b63fac582907b040605bc43d877d0f0a49bc59782ef23424d9a89cd0251f2a05bc89c8b2e9fd74c5c588803f15ee427c1d4843510e6208c43a88e9102e21c442c865d084a26144c3898313120b3c1b2824310323fac06180bf01724a8c52c91ad20f6080c59780e302de174c08e81c3021e01f40a2814f16361fe43f88b2d08d6220c41f8463047235ba951c6430486197421283fb031e0ee41038ff1230e038c18e83e1023a01dc95183410ec21f2c38f872524d54a8e10a82a525460a0a77dc44f1df54b2e0ba81c29003200421a4819a5962a5c40c4ee19dc22ca29b7d31d1b2123ae25086db11d5206621a881920f54d9e1e18a8f1af94d3624b853a952f0ea41d58a96a69703a48e6531d81c20bbc83d53178fce427c8adc4190802456a988cf0726cd4c2620c915aa13f427c56a52dd875245fa8aac42322a94b1620b83b50881427e84f92c48ecf1d943b38682a4cb1da41a1509fa13e2b52170c76105c1427e84f803f02260c6c214865d15ee2b9c588828b081a0ea48bf8d7d10de41ec427885b01c60b7c397926f0efa49941dc8b0525ba21ea887c5c7221d499693283c2a59f0e8c5d852cb831e4b6c08d516f88424c4284fc4010fce07a420d8f0726ce427c20d840122dd0bce12190d705fe0fb41794efb80be3bec86651c3a386435a962cac115ce2d74145934ca4bf07cc0b791871fe21f3496252578826216c763836f03e208dc07182faa3870fb47f8512b875210c2893c3271fe1447e177831aa17b15242a3832c85eb0bd485e4fe7871e08dc16d443781c240c421b92189f9b1df48954c2787020bea610c32707e50b8e171901c85c308541a042dd85c20f4416e4bdb9e6e18a47c84aa9a06203843be82ef262e0dca49bd1c310f5207620584308c5b104c92b44c1830e0cb221fc1810c9e0dcc89381f4868b10b4779834083c7006400580d8807f00fc1d881e3007e107c190840527063fc4121838f087e0d14260835d06b608ac114826d1f2e19042348c11184e1e8c61044698f9e11a2260c321080a1dbc3ba87b50f6e1f3c3c8878f0f9a11a40f4862b03d618b40d28eb51f9911a67789298868b078c01f8aa9270610141a2864308921f1c38f846918222c4492f83ad126e4c72234c405068a190c3e384490e3e10fc0f1803f06423fc49c1841f1e0e0fcc172931d20f63e3c00a92ce887f078c01f8aa9083e0c84121838f270610146068d7d162211a41ad822b087d11a619084050eea10fe92f9298868b10140f1803f083e044c40e832108d20d1488f42eb81ba338a01fc1e3087e109420281e9007e0bac32e907b040a080c23486431de213045478b11086a21d443988e90ffa2f6c3e587130e4a1c7c7f38d8d1b061d3428187a1254e45662d28d849fcf10940f48f0705ca0bbc1f9928f24de0c8c350878d03512f6e0f18425080a07a478387610eee1dbc3ba926d24de2964596877d22b11306175934a88d32074089936f27090bae21f840503c61f9c5ed403f83c610fc212840503d23c1c40e811301ba4db432184c11fce2a3c32e907b040a080c7fa8009007e00f40d482eb25961f2c1b087250e3e0c94350926d08d14b2e212840503d23c1c3b78775069249b484384698f1a49ba175d07b1fea00fc01b8405084a07a478380dd26ce4db46be846905ca0bac17787b5214e0a0c93786df235d3f9e9a584c18226207406e81e3087e109420281e91e0e1f9c9b34469884a07a423484c107e6035c7fa8323001e3b447f381fe887f20749c1843f151e2b04588840f261221bc76392caa70b14e466c5383a6960ef61de9170a7030fe41545227a44e0d82936c73d24d94dfe1fc82ac8e670efc399537d800a)) (q (ReplayFast.packedGroup 6 0x172c7bd89fb257e19743f38a050746102c101816f1e3d4e0e9ed90fa9ef7181c30281811ef64e0a194c633141a496430286311ae249bc32c89fb141e0ca487d4bcd8e4a1dcc3e54329918e3b1c3168a0306520f9c1f08911122a2f342078a050fce1f1c22487730e3e49b493587dc979b231c763862d14060c8450088d310f2244448a923d03ee27ac0718bcd140a4fde1fb912a979b0ca41f783ed07ce0f841db87e70f8e11045e6877324da0c12880c0f522014fd63f38f8ea7e7191c9f8c5cb0cc920b607a882ca7cb4f9425484a31c254b9e32792e6a0f3057c83c4f51a18e3d428ecc02723b14e0e2099382a24f0ee48934703877e1c0a92ec29924b9492e31c924aa3bb00c48ee523787fe48da9b5c0271ac52176018885ca20f4dac883516187f6458288cc403223115c6034857091df061c4774bf98d222fe2195c1eb06554fa62d493e8a7df003c00280dea28f451c75d53ed8bae2af20c5c15503152fc60738bf0a7d7103c91e52e581ce4b929f4c07109254ea69d48666a7cf16042bf8779008211ea9f2ce19093a38a29d1d3a308f1329e7328c9d194e32ea9f1cc891902126c64153e18c52187c2c053df880a1f2a9eec66927b73e0c21a53d9864a3f629ebcda909ee33629eac13902c93f6e20182c51fb60b227e8c3fd1fa14f4e05783f2a0ef152483b52598c6a28223b8c3250ee139ee0f492589ccb399473d849d1d294f467328c9d194f126c6534e65894612a47324bd18c6a18cc5e84ba18c6a18cc5d0418b8a9a062a9e7c5df12cd4f362ef8adca7973d8423b8f770d860d7a9e4cec926bd4f1e31a8633163d4e8e02393a296bf172c2eb8b5ea687100c9a153c5880a46bc3e553c38c8614529d9c20d27654f06325880303e54efe114804881a3034401053bd86424eee211838ca0ef0c8c83b418b8646062a0a0c1a702814ee62e58b0ea76f172c55f50e98ef20d6a3b8c7711fb115be2b790e8a76b49bc21485b304053ef67de91e4a513100c94453b3841e09f29d8cd5f054a367287ac40321e94ebe35f8476a717108c3c5938aa75b056c02453ab99fe4eac66c53a58bc24e929d5c11518d94ea641281f4855f192c15781f4a583103c96053a7a4d61f8a9d2c5cb0bae2a9a841c32121054e8e2018041008a49428a3cec7228d4e860c885ef0b6d4e7e034806b26654a8678392a107e528fe2eb85df147d29ae2f085d714d548061119200a73b192c207939b8cce20940fb437188160dc254ac5e115294e5e62781f697e310548e94b3187462cc25f6cbf117da219254ac5d71529465e325840f232d4e562f087aea727191c2ca527f801e49fa9c8c69d0d261e4a168c41503ce0b429c1c64f030207e29bac69d0d161dea95fc429257d464e04f9192a47310741ff9238a6cf19047c487c686df174c0ba935b24790b46763885b10ca07c4168836e979b0bb41c18f7496c32d845e65165883a459280bc029202d4d1e1da83bb06594c4603481a4a5732edc1f952ada6224d1a5b0cb6125593ce61bf83c2976f0e1495c4a97952e3ce45db434588160d1298ac00726e94c4e003800502114c4600b8011020d3ec67788fb0a61f006408452f784fe09f405286fca57f07a498852bb878245c295cc13b2379495e1df8229013209f28dec75b065910fe209843e84a7094c1c9518f83ce2b02893c189224d45961dd9164a27305cc92b4f4380de3d0a85ec65b203d3ce621591bc85a70fdc85e82d29dc30fdc1a14b5d829e0d0a4edc54108be157249bc625257120660a7918e8e530a2c1fd83dc8d7b101c35e4037806e3b845ae881902260c1c2138729080e044c213829105fa3c1439589368e531f4c7878407060e109c1488c0d07e624dc3218ef10e5124de0899344903300dc770842705224e4401f81e9126e276c40c803f13b6109c148830703d2044c2038f3907e61ca49a249db884e1974101932d052207a401f9387031e46b420383f31536276c89c91bd952e0eb45455139860e35f24edc03f176e276c54b8729262942f611b8fb49e7307a41488427080e0fcc926830724de3ce478a875b02064e0c196800901b24bdc7824729880e3c04394875724d93ed618f840b103a47041b84f0f8032004c8de4b5d806e3b841838d90926f101c7834819a6ce1cde20383f28a37090c1dc9234806f3b84203803688670ea421a4345873624da16cc63f0a3a4e4c28d42d3875210cc43987fd068a3ed43d54037806e2d7401f8af727222c441fb8ac11d960ac63288b28851f19445ef417d9e021cac3e6878d24ce3e2203cc0190026041a01bcee1272200fc08984291306261c57b8ae7162210341d483f7085a21bc438887510e6216c42c88170ffa00dc582831f00f22c8c14781af2272038c08d811d016e030405d810f02fa2cb43b4834302921fcc37b85db0f6105f657b8429160a0fdc20683a9085a21bc42d913901c606bc43a88e90c8205f498987ca82fb19041a583f7081a0ea421688730ffa21bc42d884f130e260c4c4842903d23c1c3b087b5068a08541658289052a0b7c7c4872f24de1df43c6887b0f5a2cbc0be85cf0fe50a3e01f939680f32bdc582831f16220fdc573840d075210b4438885910de216c427842903d23c043b0834300f244e40718f0115ce4e541f98289261d01e657b8b05063e2c441fb8ae7081a10b4437884f10e2) (ReplayFast.packedGroup 6 0x134426986691d06328c46486cf00a6225c27c84e509ce40623e0c6430d16003400d8f6d080e1f04202894501be25440a78d2d1a6a0a946654e9d81c607ca48dcc311de1245e48b891f1f16246a74ac10b20f513fe08484fe9ccf18f4a034c9d8a621bf261fcf1924562faa1c4cfa907112476295852f123924e62c58d448b1b125c349868b0dfa399c22a858d1272115c61f940b1d2924e67338c9d0bbe178c49c4c9d993a027c74e4e9f8836430a74ed34d0b1937be7158def054a339a74ac4551d2a126424f8e829d2b115c22a8e6b094a3a72733c4551d2a3a7c9f28e66a82710948d04e9f9d3e4f946e64e9fa8263a5464e849708aa1bc424d8e9f08aa14eca058e7ea827327422b8455187e09e460654118daa427274ac4570dee4f9474a42f388460bca74fce67025638fc24d8e169ccf39b424d8e9e993b115422b8c9d27ca399673284a10956129c73353d18cb218ba64fc499093e327a64ec45508ae125c349868b193a4f4437e8cba993b1a2c349849708ae327424c9410993b1a2c349849708aa327422b8c99093e1bf464f4ca9894a32a2a08c4a50dfa32a2a07cdab1b6a127463753a98c96104c9d45071a0e24882a06c4251da1266607489988b1b115c9f2858ca817116422d86710cee18ba9f2c4970d261a2c37e533589524cd2337d3e5183619bc6e55409862a088c163493388ae116c4cd89e50bc24e844994e859cea19e4742466f8cea19bc77849e98b9627a2a03c6551de14f9633c8c310cda19cc77853e388aa36c28f6c68523d941d608a807e9f7f20f47d49075047d350602980271f7d1aae9f293e28a331ddc28c402f8d5600ba2c6d4071b7d162e2c58d410b1e36ea2c5c58d0b16352a892c57f224a1602a03cdc1093e36ca77dc03520d113de167890c805f00bc27b4bc180a600940dd80829767082c77d424184161d3c1b686830aa609020b4c04302d12ebe35384a92079222e5d78bc1073e2eca1abc88b0ed5011e023835689ef13dc7d550bb895242eaa02c5ed1f010dee2d490d484ab0dec12a54038dba1ba414042d1881e0fdc18f842d05a221ba613c3ed184d50061e482dea7ff103c3258f86a6a703d49a953a7883e4e9a9fec0e927394fee1d1881ca563195c20d8202a1f3100c76f92b08b6316c487c53f9804e02023b5c6db0ed54df636987eea6170ce473a5259a1ca1d02928c6290c3e15f2922c63f0af93abe6b18eaf06723982908c01126f946e620087c4a213178433450f182e6104c1574f7b8806088c9284ea7880243c228cc32107664422234c4250cba41ec10181872551119e3a4832991d2233218ec31d08ce281475383291ef610d4206840b075a0ea44ff8a0313d61ccc500431d88ce28143198a0d0eee28041d483f70ee61db475384290cba07a448889150c620ca440e8431140610344ff926d01c21f8c18e87b908d10ca65058ea7085219741948633141a1814304865f10de21dc79288a50cd243ec2f08a0f0a7627ac2a28f950a324e82753c467140a18cc5068911122a27ec2078a0b1d4e46e43b687770ee628041fb83a9086221bc43b8ec7114a3e2c87d89ff141e109c936930aa37327ec2338a05081e3dee92c8f0113fa119c50283290c662834318865f0a7611ac9af8877114a19a487d8f7aa1e710c47e2cf830cd13a9e5058467140a27ec20783290c66283492c86310cbe14ec2358fc5080e27f49af8877114a19a42e085cb141e15142be87731d4d3f162338a0513f6103c3198a0d1222245492c8631179a3a9c78087cb13fa1c7c935935f140621dc1d188a5270619a47bdca0f0b8243ca753c467140a27ec2078633141a244448a92590eda1ddc50083f7075210c443788771d8e22947c590fb13fe283c93686590f1a460435087b524b9119e3198a0d1222245492c86070c0a18c43048401179a1f9c20e91770d7a3e643e392bf0e3e27f450087610eda27ec23386591416283c2e58ea70fba1df49358a0303020e7c7bd4ea792222454397926d13fe0a2c07a841510a90ca65058329140a1f9c2008633141a244448a92590c6245dc3e3871f1f123f1450386f71d4e1b7436f8ead0e7227fc21387dc9f8b49643198a0d1f32245448884010c621f1c8bb871f1f12280437c8fc51d4e0eac3d389eb0bea3a8a7e2ce61080218c43e387610c662834303860507820ed44f58a030bc23a8c2f38a0f0f0a05dc7bdc7ad0b3222d448143298c66283492c842b06521af47cc8a01075238f4730831b04be09d41348277059e381c65c8d631d4e0144013890d0dee3f1228cc0e309021492194ca0b0a3227ec19486691b7e231c4698ec710f2103c5058633141a3dec507923d13d617d450386f7090637046d990a78dc212327bdc633141a17a44f583ad248a365c2188a0307620fdc50043298c662834488891524b218c42e085df0b9617845038a0f13d611ac83c8545237219642be8a010f6a0ea41948d970f1a072c8104519885214642e585e1141e46844f5451988521974101816f20f6038c30386050c1219a46df88c71e4a228c293872f0fc61df42d58599141d10be1b983c7085d0ca69e185190cd618a42768f890b0a3c04908431d87da496478f83e10c6218cc5068bcd07ce244448a83290eb61a84376830501c60c7278fc71f214d0c763be92590c0e18141f383e1063a1e343c78a0f1406)))) (q (q (q (ReplayFast.packedGroup 6 0x1f6632a87da8d3b2624337c66f22691a66298917a8d27108c3f044ff8cb2444a1e0c0e31b1500563f383c1247200520d6d3072675007e32e868a803722949f84015835a0f041ff8015003641ec085801f1e1506b61e08001002a006c27f81ac889710548ce41ad8782112c3f388d10a7206b2322cd791bca0b5c68544d9927e03d44b9445582e64ea21e0c3c1122a115495d892709b2231c76383c1122a00043f3868b01c2196449f8973269626022c6c3af22e1136622589890cce19a42e086448783136495d844b00020f044b3858d0c021964345c7e71ef90f0628b92070c820f0226cd2bb0a2e112c000941b12ce481c26c45558d16246222cca9b07e51156225898902264aec22c845526da249ca0a8f1b08021784389846712e61ce44a587e70aaa0c34962468b81d226aa33ac00124de19749d04555800210743f093910a4310743ee41cf83b2073c2dd45178fce372a28ac5e10cc913663f391770c363df20d6c01b002a042c00084571d263ab40d68d18889700047bf41ad8a42266c4dc80e7123d036605393aa803f106c0f4801f0d3a0a442b3400d82025032000c1ad001a000431e8e6707ca1f22000c1ad001a036400085c10e5e26244a2845509b2190c28a8db10896259a1c4c40f26bd06b600681ad01b200042e0872f0fa60e2433a86431312251426cc55508cd0e262e091fd1de2308c1c487e5131219a4469887909b2269c38d89ce89b325b426c871b13191366207935f12890e2628a84d912cd003600080d90d321a2c1c4872d23fa00344c487130b821cbc233400d80021a4c22b8015001a115400d8e6722f630348f090230a56476c5fe89dd133224721e0c7e722ed0e2634c868b0c861cb20d6c1ad0fce1a6434990fd0e8106b606c86990d16116422a936d071219544788e6722361cb479581ac8713000428b87e7083a1a6434987d90fbe19642fe874107820c341c447d98fce036447b87d90d321a2c6f1872d0c86246a47bc5170fce1c4c8dc916526e9155638d896c8a2f23dc00086990d26145c0a38c0c835b0054006936d035a029c2aa8c3f123923de34c86930e821f4c8ad4515801a116422a801b0a2a147429680d6828f0c343a040d981b2051c6c14567a68e0fca06cc0d90d321a4c2b3414781b21a6434981470acf0c2c3a0414781b21a6434994250d321a4c3a0933f01b2159c60688f7131214b4a0a800109a2134c0a380e312c24e7449f41478d321a4c3a08427080e0a441f982910002115c00f80150d3a116c86b832d242e0d1c1df83491eda068c2fe86590b7e1f340a38dea91ef159c06c890f0a65159e337800081b300042e0872f001a115400d856701b225b433789890a724f5c23348d18fce1af22b3c4f1053a116422a86430e561af49e1851d0fca1f4c29d8ef1092e30546068a2b05723022233c4670cd1155624b86930d16115c00a84550c863bc437e8bf5188a2fca28bc45908aa116c2b3856f1a691366349868b08ae115437e91da871310043f38440835b116422a936d0c86145a000c6930d1600040d686fd0712136489a89890b1a19643e989e30b96375a0d6c001035a14b434c86930e821554177907b226a262446884d90cb21f4c6eb8d0d0b9624844f280e9133d23461c48c310f9a09dc7d645558002155460684d88aab1f4c6c844d98c863bc21c4cc310f9a3e820d6c6990d263f3c26c40018d321a4c3a082cf09b2000422b86990d261d0489a85392846044c22d8dd70f9a1f4c6ea85b5035a04ac6c241ad88aa36ac22b8db50b1a1a64349801f002a31bc02980290102201c7d490b511a235d40d68d44800344d434c86930e820b3c26c8539022626242c6845708aa116c47b89df1ae61f4c2da8935035e0e246d38c6b182e00a40008ef110123c8c2aa87b71b710e2689a898908b6115c6b987d30b6a24d40d7858d08aa27a40008bf7100e0e246d749e988b6115c2da913513122fac77885d70c8227a25fbc7d30b1a014c014808117ee20246158f231de215543db8de89ae7115c22a8ded18f636c46de802917ed277e89a86990d261d0416784d90a721f34499c30f1b2123de89a85391312115c00f801508b6509c091893520f619642da85b70f22068a26cc6930d1636fc26c86fd1b82372c3cd87cd1b9113666df84571b6644d44c4858d08aa136c26c80a5126a099c2c48d730db6017c47b4645a26a26242c686450c92192c323893313bd509e29c80a10a6550963a09423820241eaa10d3eb1d92473aa0fc5391d4525e63198978a83b128c64d541b892e180c2c654199f0610c2a0bc4070f91487e32c845708b6065c90f53a19db64e828fec1e923f94e4632c9390a82b18d44b6540b904a442249ac5e10b9624d2a03c1f724ee039c4dc4eed8ed23bb29f2c0b722a1111e3f38446a0ab0c6482a53e38fce3e6230cc65103ce150430c93ea9c870c6472153a18d261a749a6c793218710a48d05019880a0d727b6c45508b61ddc69ac6410b0934b66ca8c670946366a4f0c31f073e1e1421f490f88b2115439580d31e351f0632d93a089cf115422d814d8c8215fa0a3c91b0c82051c0a693e30ab62784225c4571b7a4f9424d8dde829b007c00681651a55051e48d86430c7a007c00681650c6211544878979124e26244b687c10f8a1c4c695855b029a051c73c845508ae39ac24b85c10896) (ReplayFast.packedGroup 6 0x25f42618cf920f60ee40d2893b124605d467844c3802600640848f19263a10ee3de8f06882f107c009820d00324ec420b810905de28f220bccf5054a3412204d2c1086908ee083823b07620ee41da89a3125226941fb8409082e262c20788d5081e450220bc423235a26b42e9865d20f6080c1bf87df0fc60bbc9c18d831b0a19e44d74409820e08ec1da89a508460ec44d183f7022600644d0840d085a21bc7639371134a268420689a9131508ee0838113047626842048421131601e40738cf8881308ec0838c1102263c1c6be831b0876369211dc20d020e357c016820f1ada304434a868d0d3e084c1b282cf083e3fc44ef838f047620fc7af821d1f4e367435887bf1b4108ee819823b04723654368810f0b66366c2618c6687fb10047834107820e250214fcd89054a3572083c10707320a7c1fe8113002610246178f0687fb0ff4108821307e610262028401129a248c1d3895c87fb07a419dc93b01d225ba14fc113041e002c009820d082e107c18d827d2546360c26a80a6839b0c6c67b41078732083c08393bd041e084c91a893b022608340b7819712fa193c0e6835902be07244ba93b3067604540f988291e420a7c1c7877d22990cee5f58f07053f105c20f831a839b0ff44ae840f279207d2083c20d129a041c0528963039a07240cb81d112fa173c6b283371a4907361cc820f04264eea083c399041e084c9dd80bf129a041c107839907f6084c91a893b02de065c4be864f039a0a9414f8331067631dc63987b518f50cee49d8113022a07cc413893b03ce0cec5ff8bfd1a1234141ee84090f7e3c1a19dc013261d07360898013041a00648ad4107841a083c1cc8283042648d40d781130026006419c833b1ab6318c68e811519ea358c08384bb059e3fc46b081cd11d635928adcc63022a042467a51419d8e26a693b89a89eeb27747ba51218f1a3cfa767c7771d9d446e1218f6ea20f0c044d582fa9933327c64c51018836195c99692b1241e07a420088f10fd63a9c221904508b13b760c0839f0f0a104c76e50fd8b8e4d22627cc4f03e942d66d18d990f36366a849c6571889421e14c8f1ea0db18d49ff506382ea173415750618a7e16120ffc425020207fa811cec91f15106620c830d1d85206e40d811ca02317343324fd59cce1f7a7e7c6471aed3f1e2a6819b0b713eb63c687890d413e9699180091f493e862e185410cc641b42b0466f8522245418582fb1e0a19bc16144af8b2612ba7c4c58123ee15f27bfc45f09f13db6058907a9e7f19643ed4f3b881e4d6c0fa4f2b880a1f1a785cec71f153bee32a863d0fbe399c3f04ef1a2023e2a15fc02700a2484c11f42b5856a0afc1f94ee58dbe1d6c350408f8136023c01040ab815600f40004ed38eee4d8c9904e678dca1f24382816c9bd717cc89a4de380623c8c7af92231df5252e0d8894a9b73013401190749aef18cc3324d7388523bd269ac5410c8e165a622c63b0a5e19fa61fd0830f25308e36187ca982f1c1c05684ee800300047694c0f80024e9a234c00108d13026000928897f300049e24bf780024be25fac00125412fce0009366953700049ae417d800205f20cec001033928ae0008ee493d3000493649e580024aa24f1c001181d277e000908693bb000493549cf80024a624dcc001220d26ae00091f086ef00041bb49a780022fe20cfc001033d267e0008f3a933b00048d7499b800245024ccc001224115c60008570932700047ea498d80023f1a4c4c0011f11231600088c482db00040b646a180021a82010c001004101fe02781b700fd2606227937c92f31b44028802712f208fc4c083a5010526063549093101125e602886a9004e20fc4218f5f1016087c1d5808292e73d4c34784ee92db214497e49679b6e36e43d18d948aaf418c2ab496183a613148fc90610a1614042d2495992b231ac24c8c6892b3129c2508da692a300ec23c494b804e013c041494590f20e6c40e493f80a24fe249ac051004e24349fc848f059e044c6bb49278e5221c2377c6ef27d1245e1d39420921f30341f9469d87da0f8c1ac40d18002032c06846759a7a319c0d88d208cdf000436091f08aab00a48ff808089b30024808445780024e2c93640158e362b52000c675127e115c33789890cea0054000840f0c96136433488c71d8e07dc071869d0aaa249c4878916924f0054207866f1312192c22b84d90cd2231c76381f701c61a742aa8001280e243e2138f3e8d3b19bc4c484570cd2234c43c83890029136634e84570cde262400a8389128a13648cb890f2829136633a800101c6450c26c894a8d3b19bc4c484571f89139e1d193dc885f231c469885b10f210ba22dc40f055d115e33789890d3a19d400a845708b6170449385cb0bae267c4ce921f0cb2264c2db83a30c82139c77881cb1821249e493866f1312172c4c049278cde262432585c10d3a005422b845b0cb216dc0b78ebb1d8e231c49a89510cce249c83c897892a319bc9e78988926b19bc4c4801508b6115c32c85b702de3aec414885f0b6a1df434e921f002a254443d8958924f19bca0a89889243164c6da491f8752506233ac6750d39005600a8960913322ac44c469d8d3a247c2f08926923f00544b08927075a4f7248ec77d2451246e1d68919a7b6442248ac29106160c0247bc3f7074e10c23eec65b0019)) (q (ReplayFast.packedGroup 6 0xa4417d824f080e19bc4cd81eb184119be203841f052230347b8866e93cf0ea41fe49bf8cb226fa4d7c3f7135d277e2e18d3493af19746b949c98bd23b3a4e3c6411da5243e209890e922f0fdc48b49c583d24bca4e1c4a1193d27061f38c26937f065c9c6421384263b9228cc65b1f8d072e202851882d3072c0b449bd8c862f32458c06d1ea114262848c168e471c8c93344bd897a22c2169c3a305a526ee99692a693630f3c7f3417d82fa1af24d7c39b1f690ace20682b2935b4ebc9d1434587ee0d124d4c3f72389269e1d290e6934b0e9495a49a380164dea4c7c64d25d525be32e93b48697101c1a549558d3e269a4a0c6591ae2421c7d6492f8cb23eb43ef492d8cb22216200841d10071f9c7ea868a888b0ea49c14439881a1814304852710aa229c1e4925a87fb5064332433b9e16231a14fc7e51df508ee203872b220508461088213080e303408c83f2842f1a543468c9c834714c42fb8fdc823310a408c8d91041e004c00c84270faa044467b83c1042d046608c8995037e004c00e823b0846272414f83bf125e068c966429f9392083c6b5820d1aba1a543468013137e0f0c4f081af013e275c1408c650dfa009c2f78d85110a36047ad8d828477078c0df4217841e35ac21384230fa21f944c789b11b1e26ec1b5836d228d078e34a868d254624b49d941bf8066244208cc401083a1f9c6188f0680f30e6c18f8ee0806704641088213042e01e40df81e9084a0fcc1fa8407080a00cc4ae896f129a2554324839b081610d47c3907b0cba40a4437860901c605bc7928527068a1cbc8be41bf83c6085c49d864b047606fc14f833b1d9506fe05b8079042208340df8407071b0c1c161429f83c60fe44a083f500f2083439592948477078c49d840f13ce25ba0f1c11912b901e608c807912b9041e3258803098501e610b81e3020e04644a3893b022601e410882130c96039c9868bfd19ee34341fa83f308720c6a10bc1071309078e089823a82330464186843a823310743f3811882d7302c5fe82d7184904662008f0702260ff403c8119088a0a7c221414787f24c32084c6550fc1041e34d86950caa041c34581470875041e4d186550fca085c89a86950016007434f8109080e00cc3c990e10bda05ac0f1810707863482084c9a30caa1f9410b9135071a18f434a868d0d3e1f1c3bd81090bca460a4d1c6550fca085c89a917b02260e3431e869504221a7c20287c902120fac61f85eb0b3e3c5c29b41098026006408981090422084c1f9833b17f90e368bd8113071a1a5434f91350cf2135481884070b5600cc3c943fd83d20ff24d0c72b059510e618a8439084e108c4ae8947127626144aa89110c960e8c4c8c0e70811262e4a3893b1a0e25ba4bec399071d25a693782ef2049258e1d8911a92b3195c101492d81461bf2495c64b1f1924a62e987850f5913560f484d4921f060487e4905924624ec4aa897d077e27844a648eb91a621e4218840d128d07362e981cc882f083c1088425082d1efe2ec8d768b671eb4482843489ab10a478341e39246078c4ba4107820e26f44e483a71259130e32592e48877107410882130802243a20bc10105f50ff620d83fc873b2564a07438d8cae004c00c900f0406109408542178d361a543ef82170fb50d56074811a842f109c3a041e3829e25320e6c64f02ea3cea0dfc941018625a208cc00b0032035c35e81e2822f37542c98d44820f041c1ce839b125d041e49583a1137d00ce109820d039a00cc3b08107080a0d6a083c1cd042e108c109820f071e0e3408381bf00ee045c8d692350226002c00980a725da24ac4e2816f0efa00cc4e0864d0232204c40b88a3119a3ba44e18355254613546c143558ec209e491d89c70be21e9208bc20f04260e340b7838f1322045c07489c0822f045c0f9864f0f22271210bc033039a041c089800b041a006406b82168477004c00c8e94842f333419c8cd2837f073410782132776083410781cd050600cc083801306ca06fc6668ccf19a631543588339004e087c4188839107a202c819904119ae33847b985b319b6125c8f241bf8226002c00c80d68067108c10b81cd020e044c346820f0016084434f8213041a00641b2838f071a035c6668ccf17f6334c8338551037e15dc2b98cc719aa33243598033106220e441e8881206641a466b84970b6506fe08381130016006410b80d717f6084434f868d039a084c107838d07e6419c6698ccf041a333466d823b198e0cdc0df835503ca1e9c66e827919a10d563bb892a847715441aa857b1ffa33540e480350d6631542538fbd2079085e089800b0032041c06b8cde839b044c005801906ca041c1d883b901ae0834666800b003a058c66380311282085c0e68922842f083c667820d199a334413b827519ba315435486d100a23b520e6c20f199e08346668217067a053c66f897519a209dc13a8cdd18aa1b4402881bd00fa08fc66d883f0ae6378c66a41078476251c083823b0226105c83d84c3076a10ec08981cc898741ec67c843b81ce24ea20bc0130032042a14fd22b04ea2faa11dc41f0476044c005801d041a105c606829f1e1e3c1c32e8edb080a1ef43df81632002253220bc41701c641ec19d4417883e08ec08381130026006420b84c3235a3e3c0848bfd0875130e08981070476105c20f8013003a) (ReplayFast.packedGroup 6 0x1ac41f8f23244213c429b8dc880d7011c6ee9033209a0d946a581d11f49011e023806b1b4609dc6c7406b80d63042034c06903f64ab2035c4cb1af201440158daf005230a461686b300d6045440488071e463d7c41e8fa9215648b4912821f215218dc19883351b92021c25d8dbb219a40cc3b58fcb05160d9c2a0864d09ca1562043cde90d6e0a740158daf215613c49168fa9107a132c6bc8d8f0d66082c2268c29185a342c09b80871bc200bc150871719c204a406d8f5b1b761b6c866876b0fde0b542a0886b0ea104de6bc8de50c8a428a08ac4cb1af201440158daf00d6405c694802923ca02046ea81131b9200ac6d786b309a2045410f90a9065e37a476c85772355045641c8881106e42aa035c02b1b5e00a424b849d094e36ec6ea8dc90dc223d46a58ed91bd242a441c880b1bda01fc33c8031822614ea015c0311bba00ac023cc7904f2363a018c02b18f201ac018402b8056359c02388c11bb900ae01580471bba40bc6ea81151b7612dc7b38d79215a352c0dc813702a63d6209bc02b008e377408a8dbb1ece363c25b8ff31bd2009c6e4821904ee0ce46d14115822a35e401580471bba40bc6ea82651b4604dc6f481691fe5045601580471bba40bc6ea84a1030a009c35c80451856310c36d8d4b1b9242bc26391ef0a02338423e8de10ad61ab410e82a51f7220c415f8d41035e20f41b28113022a433468582cf03fa4ab20c2c02b008e377435c804508f605a62638dc8826f1ac401391d906724312023c02b0062075c6e48031092e00ac262850f0a1a37546708de1008e359c7dc81af03720ae46a54047808e06146bc40478062125c01586d1008e04dc40488071ebe3ea415e846b1b921314259850f0a1a37546dd8ce11bc2411c10e8d4b02d2359a15ec0310056075e23f8de90f420af209bc0510062125c01581371ace009c04181af1b9213146ea81b91a96075c15cc04508d63e5a09bc51f008f00c424b802b1b4625e46c78d67008e0bb467082b9236a305a023c02b100e20f482687a31a9637a409b804685db008c24b91e50579061612c8da3030a302a15ec85d1ba9075e23f82bc830b2174018c02b1fe637a43d1802b1fe637a40188d670d8e15d40c240319b4600c46bc825f1b1d00c66d1802b1fe637a40c28d8f04ea31e402886d105da00ac0228c2b03ae15d47bb913b1bc23724018850f0a02142c09c813719c217ec6a5821d1f7236ec7df883085db00ac6158d8f04ea31e425584a31baa36ec6e481d70aea00c47bb81390a02142c2fd41858f423752018c0450aea0592015c4931b4600ac6ee8c17030a00c46dd84931b460cdc0158ddd1a52406c2b98c790d8e128c5e088331acd061642e83368063124c6d183370056377425a80311ace1b1c2b98c16826b0dec6a54031866e124c6d1802b1bba00c46108c78806304d42498da3005637740c28d79006225e20c2c337096a3d1a09ac4931b460cdc6c7802b1bba34a436786d10d9636ec6bc8de5096a095c85b807304c20bb46b38d4b0b1231e47968f9b009e06c409a83650309124e6c7802b1bba31546c786811a52147c6b384930ada31e402885a3000e00140208ce1129637a48ee8831107220f4405823d127e3f9416781130216342a4a5c5a30082338428f8d67092615b463c83371a5230ac5f5894b1b9225846a54beb90123d7c10e8de10f6a37b22d1c51f1ace124c2b68c79066e168c6f486c30ae611f442ec4c51b91168e694833723ba20e4405893f02263724262909b1bd915b613a8d8e8927147c6b38d8f006209d463c4031892e00ac6ee8237066e363c02884a31b7637240188007000a01048ef8ce1092620c441e823d059e42843224493866e34a48ee821d1bd247ec6f04031866e363c615921d1bc200c414e82a519c2235c28781290d0a42fc06d8f570ada16742494031a43a37840158ddd1a5200c419b8c2b091e20c441e823d059e168c3a18de48b471b9c3a0848d0d0e168c5f5451f84d2363a19bcd8f185e368c613802b1bba363c6178da318aa375419b8c791a5200946148c2d0d52318c6bc80510a3e2174404880702de3d7c41e81dd043e08fc1978365078610f46f64c639b1e30bc12f8da298ab1b443404c2f8056302c6ee4c2784d2359a340c25f1af10cde19b8dd489933d1c6bc43379b1e00ac5ff8ddc83f7042c0fd93d2857b1e846f4406b89923722015cd8f1a5201ac6e490af04ee33846d1802b04f231e4613826d04c6359c19b82199af2342c02690af19c241d440488071ebe20f410c821f043a0a743408de1047a47d4322406b857a01ac6bc815318210af615e8c119ace23061368d8e857b34a415e8d790997098c6c742bd857a30446dd42bd9b1e09e463c80310d7230ac6e48125215e131c67082bd099612846ea88c11bc20874418883d219a0b3c29d810b0cda001c5f548c1898e04947b244cb80a2020c7dc88071bc2230400391ee857b06ec13b8da282a7363c13c8c79004e1ae4002806900da352c6dd8c431baa132c81782bd08fa34a46f48551036204d40a94c27838206ec6ea902f1a5130965ff8dd49843406c60bc7a31bd1304625d8dc898171e9c6ea4bff84ea1e9c6d14bfd815a14147b54bfb8d6e1ad43e14beb88f611f45e6c50b0a023eea2fdc62f0b3a19b42fd4a3d801200140d4466f8cf21344300424f883e))) (q (q (ReplayFast.packedGroup 6 0x20bc9f5811912bd135621182188997114c22781750b2d132632d9112898f0db415f44b781d6103432484391f0e3af41e4915f118d12d60ea820689270c8480c448f81d207cc23fc82521f511a622884530fe9115e20f9184887b0e8c1d2839f150510ee6c98d9b0936365220bc63d0f950e1e02f8499205a409c91643678c7a0cdc3e487c307be10143618fe921910cde28693ae803b00d400e4331883a10043218330866b109c1858f14849f040417f400b8016093a198c00b10050bb6005888485ab002c49642cd801624ba15ec00b128102ae00580aa8573002c7ba408f8016023a14fc00b1f5909ae0058e668433002c14f40d18016034210bc00b08ad000600580008423002c607420f801611a2106c00b17f1082e0058fb083fb002c5f941fb80162a6a0bec00b02f90676005819c83c7002c51541d7801627a20eac00b13c9070600589dc837f002c901419f8016067a0c2c00b133d05b6005899c82d3002c4cd413580162662095c00b0ae104a600589888233002c46240df801605b206bc00b0d4100860058020803b48b435990948033016c81a401389ca263a005c013087600640098c0d0016007406b8f07080a058c6c88405129a004c10687b91aba347c19e8d8c81af004c08c40338fca364200cc033003206fc009820f041a027c14082170265006600982110016006406f80d7022314bc8bd403392ba04a408880130d2a1a34107820d25ee06bc009800b00320e641dc83bf127626144a689050066084432583f7122210c404f8c0d10de21dc76388a503ee45740718975026204b432c85450c823bbc06f412980261a54346820f041a4bdc1dc83bf037e19742148013082e1a6c34a869f03c61d041e1934d0fc50446088801308762572088c40f127610340948946821310143bd4013837e0c6408489d1037e1a6c34a8013132a41eca1181250e8226d439c8dc4802704d40f7810913a21a6c34a801300321d044da81111a0d04260df869b0d2a04ac09a8108822b1ce407a8439273904260848114826f3e347648eb6822b004c00c8114826b0c3c0df412b861e1d02084c109037e1a6c34a84d50256261492c8ff88257135420283f50252248c4a683a711d64422094d423037d042608481bf0d361a540098019061e1d0408ac111131504260df869b0d2a1a7c81594232186063c3a0933c81b73adc0b992c68153100c8414087884e0422041c4250e6d01ae1139294808f190c3e54031845e2fda017c38707020fca001c0550152000a015c0471bba00ac6d7802f095231e404380311b4600bc24b802b1b5e011c6ee8dc9093636ec03584a918f2019c2528dd51b1e3d1c0958d7903aa34a47cd8831107a427409a4031808e37740158daf005e12a42b68c78805f37246c7813718f2011c6ee802f025221f4441883d0ff637b401881691b4500c609b8c79022a36ec029802b1b5e00a40178083035e011c6ee86cf025221f47d491f30b1200c426f80db0a5617f45e087a31a5215dc6f44129808e377409b8c79005636bc014922109e2036e09b8c79022a36ec029802b1b5e00a401780810226011c01884df01b614e2017c0471bba04546dd86cf005604dc01884df1b1e36bc63c8029185230b440488071e463ea45d7922102a647cc278863709ca150432688b91bda23a433c8539024a04a46858ce120b600bc3a44115806212e46ea8d8f005636bc09b8c790052011c6ee8185107e210c791880b175e1e9c2ee8da3022a020a0c2c031097237540238ddd026e31e43d08de91b1e0614685812500da075c0fd8ce1219606bc0e081b9037a368c6a58d2906a6097c6bc890d059e042c0038ffc83f7363c09b8c79008e3774859904309ee35e20ebcd8f005636bc0238ddd10123c8c6f687b51bc200bc3a18ce11fde37920c2c031097237540238ddd005636bc09b8c7900521e846f48d8f030a2ebc910855103ae20247af87a71bda368c3da8de10e36123c61341d7826e31e40238ddd005636bc02689091a523f9485d8ce1035e07040dc803d1b460b346a54185826e31e40238ddd005636bc0268d8f110620343fd90bb0382368c6f6816984d2097c21e8d67126a35e20a9c6cf11e504de6c78031008e37746e484d3184901ae0238ddd0da21322018cdc900d631e401880471bba00ac6d780291e4648842788ded02a637543d08de90f6a378401781371b1d054e0358c790062011c6ee802b1b5e00a4791922109e2475c6f641378a6e04a467040319b1e20fc404806b18f200ac6d780471bba1a9c0188dd50f421e9c6f48da31bda315421e81152176155c0d78d2906a6097c1e190911af104560288680806320240158daf00d631e40148ded006206bc0418051009e014c6bc8d4b0dde36ea018c809005636bc0358c790052011c6ee86f3022a36ec6e486790c0216a46a5804f0062020208ac88700d631e48f985890c0219e46e440db8cf237b2035cd8f00d609846bc406b80d6021e6b3826b1b1d01ae0238ddd1b1e01ac6dd8087107e09d45ff8da31baa413409a4087805636bc01a80471bba1a9c7918f5f244248b4247821f09e2154414e871b065e1da46f0914b1bd101ae6c7802b1b5e00d40238ddd0d4e09d46d1806b110e22347af8553043e0e7c819406b9b1e01ac0958dc880d71dac2c480471bba363c0158daf17fe375413a8da3006a) (ReplayFast.packedGroup 6 0x4ec4194863875a0ff242ec40d1f0d20ce03781a8905f1b9490c90f906424de240ecfeb0b29200e0868d0c8ea31bdc75c46818dca417a0d1c63d22f6068c29786808d4f11c48d4469b8c7e034423a9056892b1bac24a4645853e0f622cac64102521f0a24acf35092a01b481245578c821f1c3e183e10e4a1c7c0e082b91fb2075a2a5c40122d9148637880a1061e4722256c4230f161f8a228c54b0ebd0f2e93785450cba40941e585b883a712b40e98986889b0264893808d0041081e32d819f040d074e228863312ee18d44b581d30c6211342ef85cb12ca25fc96b907923d2050c4a787610a42257c34d83a9137e255c40e8ef300f1148622881d30b9625fc234c63105a91146228897088a715142358f3709b605740ab848b004203442768f9088a311340e98ebd11a621e42eb85cb12ee25fc32089bf05aa27244ab895f129e113e1fb93fa889b074c2f0892484d71f341354441a04a132403680b103aa042a1ecc6590a8a10a40cf926f040e42f41e5c5bf0bce431a1dbc4290f224b82176c6590661074e0e9897f095a261c2268453089e114432c83b7127a079c32583cb12be107417693f50fce1a644ab87df12ee43c449283d9117622ac2ae91750ed2253a1eccc4d0b4e3142176c63105d90f2e1db893d081e12b44c3864b089e11444b8919d1226191433485571292231c46980e3084e3c9443c852307121cbc48a8942876f12b44c38669118e3c9483d80e312e2113c22883738c9214920e9c4ad08a6113c2ca89870c8e0f2c4af83b7127a19748158edb02de255c2cb81d3116e0f4c1ec88630f0a17141b943b78796257c0f3859503a60604419895683a70f2c4af83b7095a261c323859508d21f9c8b88c5103a6301a1e5c4ad130e191c29086a712ae0edc211840f08a6113c1578665079605bc463839911464e4c3be84408a4324f425689870c8e114c2278451205641ec40189708883429443543b7895a261c323859508a6113c1db895f088205bc2cb88b7105e21e475d893d031e255c25689870c6625dc31a896b0d364fea220c4ad130e114c2278441272622dc43c8751076e21744af4441876e257c25689870c6625dc2ca878512ae072c4a783a908824b4c49e4441895a261c1db895f0c6a18cc4bb896b0d363f148e743b7895a261c323859508a6113c22093930b2e05bc1db4441895a261c20085950c6a25ac45b8863083a1f9c2e8917521a624f44a78edd12ad0ede20086310efa1e144ab841d0fce14841db83930f92312c220486b8752253a42ec4ad130e18cc4bb863512d61a6c32385950d4e103c4ab81cb2256253a41bc0fd01f20082353c453089e1a9a419c3b722e116562ca8924904b0ea49ee480d81fa467a3a8d02b127916562ca817509ee24f234dc3f707f2253c35889428797114c22886650d36231c1e683cb10cd15ee3958f010af6425a34dc45308a20ff41e983d5211916562ca844f08a6191c2cb8f21119619a234cc64105d9174632e83308b8b0e648b84595895a261a27bc16f2055132e1458854895b046425689d3095a17444cb87e509961d444ec84f7139a171434c80f5136e109c04390c90e5e1df42ca46998ea212b44ec85d1132e193c3f284cb09ee27342e28453089e114429290f71142272c790869b0355174625684cb0ea2276427b89cd0b8a113c228902b20f605bc071922f13a5132e256811913a612b408c875113b213dc4e68453089e11443268699126217442658997205641ec401c16f01c6469234cc119095a37ac4ea44cb8ea212b408c89d90c9e13dc4e685d1099622cc44986988b2b114c22784510c9a148c8d185948ea304643a8476b8fd619fa3a8c4ad0ea2274a19bc33723f21f0a3a8c4ad1006265c89a84f7139a10a43b5902b0b5640c437b8750900712b489a85c10bda24c427b89cd0ca6194422784510d32223c7638f251f1a148c4e5872f22a9191620a86448d1b18f43f5867c88d3114c2278468895b12b4346896a895b12b42e091348ff7452437e47518caa113422786791cc61d44744476ba0f6431c4b74751a2923eba256c7510dee113422787e5095a2244473874b0e9a1cbc3898ff908911d4627b89648e2f101426a4699889a113c34c46ef830a008423a857e8da315bc3e146cb81a61caca0446b18eee3c02353c1810c5a3de42cb46a1891a3d54342800508f51a7e2db86eb20151a6e3be85948d2b13e444c855c8d1b1a3427891350b82079c27b844d08a6113c22889650d2a24942f985ed12ee25fc31b864f0dee12b43f2888f10ce314c69c8c468d2b1a3489a84f712ca1704226844f0fca1a5434cc6f709591a56207888f112a3b1c43c923d12fe3e3c75b89568d1b24f427884f70d031f948bd80e120621b9429b92590e0a03843858697085240ac818865703d218f489a91bf0f863bd42d585650a9d191607a85568bf70fac1f282188b471c8414f4575884e086227bc699122645ec295896b0c7a13dc8bd852b089a113c3f2834b128603740618ced096633aa2b8c177068913de27b893c8adb06843c890bc8ad70c841d9917288d311a4457859688871fac200863d08364ac432b84430cfa074c2f591008ab317c433e4557889e11443288f4f03ed002e185800a89ef13dc89a451f90f20e22286c63b1e81142e05081dc89ef17dc49285eb0b8225fc32784cb116e)) (q (ReplayFast.packedGroup 6 0x28142ea831d0c0a192c207866711a621e49fb8a008bab17542a28b53144e192c32f8b071616177c074919d0cd2105420988c715b62be4763865922aa1e440f9853b0e7e05bc67f900b0b7d289e5a98a2715692d4e302840f174a19a48ce8b52974b103c2ef8b1515da49dc76493f68c0b289c3024aab92ba3af2302cab70bbe2aaa2eac65f144e14ec2ea8b0715d62c343b486f71b8e28c46e045d58baa18143198af3157a2c945adc3f71dc517562ea864b27fa103c3338b5391a621e459cd3f715e117562ea8aab904a2ac22eacabd0baa2ada551c63316192a8624d8dbc9537039c5cc45b98b7216d40ca887e95131a7c83d4a838c524f0a519c53b1b7d28c68d58ed88d3f064432d869f200d289e32f853b2186289a515c6bb0df926762d3899c944f46b44cd40838522020a50cc3c3087a36924fbd1ad15f127a63b48a0093cb07ac9b049719a5a00ec21d40cd92e20334010481f903e28324eecec713a927663258649143127565148f8b1471274e14a82c8810b0a4404249d1881e4fda4e6ca31145e289c50980f5232d272e97a829e936f192488549b5878610f46cc499f8c964e6a263c6d90d66131a4ced26f218e40924cdc43d0786365a4ccc9e31371265e385898f816213ba21ec997087a263a475c8eb0c96199c4638ec70986175c5cd4997887a0eb41d48a80932b0b1c16482591e21263e54683ab1759262e2eb8a32931328549d48a2e930f180c6eb4985876242924bfc5d70bc227da4bdc321072d25c64b88020871b0a441c6481b903619a24bcce6f266a507473144b5884a12d24bbce51192e127472a497588e649124b8c9931e91253624480d69293005c2a690da92770efc1838223011a462a496c5d717a9247e1fb891f0ccd248e2f085d7154124561938736922312042dd490987d24cb44c948eb8bae2d4a44fc649128a227c8ae481da1ba407a3adc89d018243ac3ad865f113a1af429c881c8eb7227481880e10dca030420d81e9080223ac96991e7225a3d743ad8f9f237123ae44e865f069619042b485fd0d7a227432f941e91ab1a7488b835e917f088c77b82c70f6a4aaa44ec7e70181207650788eb021a346234bc5030a7115a69d29369155508463f286bc818315a45878a0f018208443f286bd164e2b4c55f83d18ca20f422b4c2110d2e2c3c06087e5257e1014925889d20620384372872f092a18f41a584350ad221d439e88e9103915a610886e50cae07a431e831b243240ec7198e11237e4de43e18f2f0ad215941b28df71c46391424c83568d2f084406087e5257e101431e80e120624dbc372921920761a5c343877b0f85204e2ed87690f61030659082110fca195458780c10aea460420284070e5e204c4968434913b0eb41d48a88902721d4474893d15a507c6074840881b73b1c1fb83a711a903064098b0f1212283c108863d03e2101c09a897b15ca2afc3e48b0301ce1c4c1d180db0181204e108863d069607c618d89148183102421a860510de21d44098ec7102e23a405d80c103e205e449d413b82760bea399d3a510650d1606e890d19c50846597889d129a283c587892315a622fc1fc8211157e192c4888eca84230fe459386490e6621bc43a88771e4a205c47488a50cd23af48ae85df0c122cac58c907915ea08441a28b02842319740c7902501c604140818527030a1cbc2c190870ee608421a2c949068a26bc0b7902501c6046c08e8525017e310a399c43527f624b43998b029247283c5878923113925be05b92549247248c319895f165625ae3958f0112cb4974926812892470a442038b2727fa3af455f88d310f210d449683a31cf62c0a45fcad3055a2c8244ecb0f1246283a426c10f0fe5183e3c088be89fb227c88543d187f23b8a156c3f90c6a030c38d83d10a22183c27e889d10f2213415643d187f22324469884710f20ab615683d126bd0ab6061871b05591d6639c8ff6827b1d6409e854e929b2cbc4a68b0e92c321a41838c0c92bf18d4590495d91a621e42194957a49a253e393872101ad253648d8a5692972d8469e49498efa1e6c934926e928f1da40a78ee08e331bd438c874c928b192407589438e72442a4a0c8d307ee25121c1c3830eb64dca49ec71b0e9124ee08e874d021e24d637b87f2926318ec338862e86270ffc1898f08925f0e8c47f492d87522bd2492d39f2505248e57284b7164d245650780dd121a33a2450c64b1141244e8b3862e922303a459348eb91d62ce40758b5a921b2c840618ad283a7050c93d40db881e036a001c1d3000509060e982408fe7074c3f9476783a61d9a3fcc1d30ff11fb60e987ec917b074c45e468383a61a0a3f7c1d30fdd1fde0e987f68fe3074c3f84909881e103459c47af8dee1eba482cb551f162f5a479c45f102923ae07380e9174920566d886791b55204e073811b10262054763889721de4b92473d21726624a4a159c0c3056512de39c84b6918b103446388d3109e21e480682de91834b8c43481a89177192459348b9947a2fd245bc649154522ce235860127c122be9478c3e86130c241dd8fd091570e8494248a18c922d6a44cd3a50bfa361244ac24305e6038c92f4891885207a4200801f0fce479c17a90492061223e328886a910b101c10c486b8e7203d47c58f4d221520ce2fe8dd6835b195c20d84010fd644040d6868c8277) (ReplayFast.packedGroup 6 0x19047808721129a179c29e8c1b0c5e13bc2848007001e02c406c44c38cbe00b41e28589152a130c278872b1e021dd4034810d0b421574680802b0c0633fc24b84d3097213142688c5919fa33ec68180530dae00a60149070898700b454a865f078a19a44638ec708de2ad42618ada88df07a4237896e8b43168454d8b508b4303a40758b368ac3100c77340d586ba3f5c7cb402d805a0f144b480d4845f1964390872713c60a7c6b840d5924a00b62b086bd0cbe158411785c1005a0c741e2872b1e024c843b08a2713b2043433288cb0ffa03542f7856b0a76273467f83a305ce285a06ac22f0b8200b432f83c50ac21cac9908a27021a3c043ba855d0ede196432184030c0616841909155084628fc4c684eb25ea2794952862b01aa03348b4806f0b7d28fe19083b1071d168618e89d90cca231c76385a113d5289e0f490c308dd1586117802d078a197c2b085e90bde14f43bc8da9141a282422f8a068ac3251c32f83c5005a08bc2e0831d080619645138545264219042f387210a7a306c334862f118e3b1c27782930162420c83d8cff139a27642b089ec944f0f14016822f0cbe170429c8c1b0cd2231c763846f021a33fc4f683ad1b2e0ec42d0c9d9063a27342b0cf8d13f511be32c842920f640ac96a9281271e4c542d080b102ca18bc3dd87b71ef508be5138561005a0f1435e90c303161cac78093210eea15740868a3f2602026e066822f01aa11bc04d93ac947f197c51f8a32944f1584016831d078a1cac780932112fe01a44ec810d0cca340446989ed13ef21e492140698cb246b4034907a935b404c7cb4561805a0f144a68561134125362a287772642190432c87210e4e15f42c0829f21b216d4228894c9343197c4b7c5391b7d251e32f92728ef311dc36189ac8abb1f342ae42218ef225d2018c5450b6a01c480f402d80620f1435880310a8a15441e2832f053a197c3bb93210c821c843938659053e00ac29c8c1b1b8e18bc3a785091b06336415d8d63005a0882440d1c7014a4372034c42903d2100c815932d110201a2491c19f205522f6491866891030d347f14031878a22f4440803112d225bc31993fd096e2aba018c881078a251c212829103d2100c83d808525c6041408181d5006203544d04947917a19241e2896f22ba234c43c8947086925be25b8ae2928f0e641d183b7096e2b62440c8bd278e4ff4440865f0a7212dc6c18307155d220645e93c71d7a234c43c8881124b197c29c8f3291030f1420184350732220473d8421124a45ba440c4b7110122f61e28723118e3b1c4a388bd1576130c57089699e021dd43b78bac928f1c8c4638ec7078a22f455d86cd09862b8432f853927ba306c1d1886915fd22f61e286cd27ba0e641d183b715fd22061d18ad88fff088c94a47638c860832391c6690d9b175c592456d8bbe175c58b455d8e460a7a1e2c3c5140a15b42ae87ff078a27ec20793f710ee22943b145d58c921394292456d8aba1ffc2ea86cd0bce0f143b188d310f2113c2b68a028fff0f1450546cd878a175450586490d9a15723b1c31d1d791b361fb831d141a27a42b083a922ba0ff446488cb079e103c205840d10b21ff44a389fb140627fc1a087b113d6197483d91550f2206844b4810305f2085437885ef0a32023c14045618bae28322aeca01078b17544b783c50aba2c2c32485e7156a03a42b085e70a8a182431a8b090cb205f480f85b502de1204918455d83d225bc2ea83c50aba151432d86410c5e138c20386490bce2e9451390070ffe05f44668511161115764b78b0a878b2d4c4b785d50aba2c2c30285c10bde19a446388c91d8e216455a9277078a0f3c5868a4d0ed20eac5ae46058c922c3455a863301d2158675e899f2782231c209816f0cb23c943028af88abb25bc5a98b0b0c921754586863322ba175c46388c911963c9445487fd092e41ec07189f70ed2256c1cf87630f5a1ec43be86cd24de1cbc293910b0dea184c27488bd0ac2157444081511f552d4e4b78aea944f179c2a2907b174a038c1b984810f8125be2ea896f144e2ebc1d4843516a621bc43888771d8e21644528ebd0cd218d42f093051572290c7809377137e1d840a1807915652ebe1fb8b5307522aec325930d239e2b8443b8407114a199c31a8b1d1e0226f43b68bad83ae0af25a9c3f707522d4c21a864910de21dc76388a522ba4c1455e4b5395762c94325840f0c66175c1fe4a2795e22ac420793fd01d2467493b86090c6a18cc2e0882b15de2bcc3ff854506e6120432c817d0b6918163c891550c0a16ea4b7c5d516a6179c2a28a2712de192432d81e920f615b407184070c8218bc2718ba50f82401c240817d0a4a229c3ff8879119a113c75e863515f92e9683d865b0a8a07a431780b10ada10a4815928103363e24860808496a725bc513907b01c62d4c3198aaa96a7101c1d484b7100210d457180b710ee229475e93c70e564952513c65b0baa25bc5138af30c8207a42a2862f09c6179c83d856d01c62ba41d18919086a292443787c11e4a12041b94a2792de175c25b93dd12362b5c1cc83a314922ba40c88791230d25be32d8af1144e2c9432081e90a8a18bc2ea85e7080e0ea448c843514a621d480387c120f6205c3c687890916038c058811b129e25bc0854a278752175c9ee46058e5e120429445d58baa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d468d88b50980f1fb44034bff81f62fe607f802097ef03fc12282fe8a67090c78890d680070314001412f825e04b405185329783109c32c91810e7a0b343ef87890e7e101c4a7806a8a2b2f0428a8bf717f2192c2b3864b118e234c76388791f1a2be41c48ac697ef2f045fb8bf992362ad25fbc02d0a2a2f0432587910ef21cbc2b3896317d7233446988e910f22fac49e8ac897d7103c47b899987122b1228acbc1005a2fac28a822f133214445f9c649157526664698879156a2ac42278ab28a2b18d4325822f17e61452117c42706164b8c606842706160a4411790991d7e033c118899897e7192c4638ec71f1a234c43c8af9081e23dc5744beb805a2f5620f830b05221de439f8407001603fc60680851ee20c9c1194bcf87f22ab25e0d0ed00592ebe39789b68acf18d428a419b883a1964101819b1d3e07a420087e722e21a2c3ef82f50f12159a5d2c28b082a139439c916a90db18d4452886d22c52e464638ec71f1a2b625aec31922592d4e32f85178a72145a59bcce301862ab253cc8c70e5e29e254cc5110e72231c53ccf25136d29962ef85e114c91c3e38784ee94d30c64761423382d2253c16482c7052a264c11980d687170e2c2da475f82da1d7a387c70f07e526763248510869317842ef85d715310b563f39238805b00b432c87e7083a1f7c3c482d50c423df4372869908020c0c81d86870e1a46e43bd83f3069245c2120c64714d1016e02d82408b5316a44ce4a6f8b863f3a1c0c3811e851d6e302875a92c7107c4b142d388160b4a168c39b05a129a63198fa0947f103c62742418db20902494c3a5125128de206840b172126861fc83fc8bb31764878486387f21784431488d8ff222321a6c63515bd00b60168adf146e0d340168115134100b651b891b14d228dc1a6840f0c9618d433388d310f20e24537802d0c6a199c469887927ee29dc20386350cb229e48aa8791084628fa53cc66711a621e451a8a7894d328dc1a68635273a03d4529434d946e0d34534891b14cd29a651b834d14d2246c52e4aa191a62a4e43c89ca94d328dc32c834d0b122a4c8aa8aa10e5e0d9448d86350cce233447488c71e4a213c2068a6909ca3ae4291885d0dee0f241ab82da95272a4c550c649123629a2549c63512362a4a54dc293052a13ba549c66711a621e451a8a6094730c541644a3795b60d3451b8a39179e2d3ca058f8a94730d3431a8a390cce231c7638ab515233e2c5854a3f862a0ec41118f6f049625a251cc6490c962d4251bca911526298c31a833a93e717841d690f2939710349af434d869a27cc3c6c91b14a50d364e589f312362942165d0310f121e34070842903d2101c491834b129e1f1418186410e1a42e497a834d0595272e4f986490c6a199c4698879118e3c944e5891b149628d61d184349457030c6cf4a278e7224f2491c0cf0192248a4e5c65b22aa45bc39789ca93e72c244f98ada942f10143ba87c493e72c2c31a86490cce1ce44638f2513bb4bb488549d9833e080a4e9c3f911fd27360b48ef69397038c4db44fd8cc21ce427e49c9909e1d624d0c91b153d263618d8d8291bf19648aa879111bd26262f3901e879706843c883ca92df1b842da43ff87fe45124b4c92d0e8125367b092490589065632c85b50b6e0a7c0ca921b176e272a4a3c6410c5d181601686051fc124b614a92bc8607486418149258cb21f342df48eb8f761c8486d48df85f20e4a46ac5450299222630e861b0b6d1ffe192894e8e7740ec39d47798cb24552244c5e709111c4634e8ef6814f15143bc8711014d1de601d80390afd1cee4e987408e23018c0339112891304a424486f909bd0e2e1c585b68daf088c46a4075891601d2369c285145609f230fc285219e09f2302c7e70059169e00b8009271e081a0dbc1b718b90f1631583c48b43039c0758a688abb0b2436082c2878b4b3c1f9402f932600ba04dd32d1fc501a65508dde805b00b435e8947005b00b403483c50cbe25a4990894d045e179c29e8c1a805b00b404d8a3b063a01a414883c50806197c2eb89690a7215742d08a151342306c2f7908313e628bc0b989888b4325a414881e920f608bc1838fda8abb25a451b8a3b080628d43bc845f188208bc3ff42ef8cb6064425a409b8cb201a414882cf005a0f1420185890cbe25a429c855d092e306c042822f1b8616842e08669119a205c1778ab50136278c6b88dc50b4e16ac14f87011b66350c388805d0da6121c30f888927be237c1a6873b059602dc1aa42ef884e1964148907b04063f6c2d582ef1ae116862d08dbf2826181449645a1952a36fa2aec65f0a76196403483c5183608bc6e1809b13c635c46e28f1308df1d0c6e0409b880601aa034c3c500d2130c016809b145201a48618a15082a0c7451d85d723a6036607a8a3880d300b404d8a29078a27cc03480d92642253488487130bce233451a88e90dee1d1439c8a3880d300b404d8a29063a0f143958f0100d228e450a833b86763af206cc02d013627cc2f0865f078a442423788c713ba285204dc3c501b2026c261c6411391026e06c90c3078a130c78087750aba16840c585ef2602043404d45a1a18600b432f810d0b42304a261c65f01b2430c01693c711d6130c2f7896e8987197c06c90c3005a14f408685a119fd036632f8659078a130c2a287772642) (ReplayFast.packedGroup 6 0x3450789fb005a44b418689fe804b0164006802506222c3c57586350c8e173433288cd11d22b2446388a31616289c56d8101204a05bc38d88c9112e44c422e91b1018a02f405b88cb104622a442d83ab06f2070c0e28b0d0286051403b8641045a2be43c283751766166a116c30f0202409432e81e921ae090c14b8299049e13bc0ce862f0092151c11681d686230034184c65d08524cb4815907b03d2100400f917105ea1162012c0590c6a00340128b0f0c8e17341ff8665118e3b1c55a91cd21e2038c57c830f04860bfc3978bea804b0164006802483f7197c419402583f618d42e686470cca2334474843d0fce100446587fd119221643ff8311088e0e6440c81a7061200945568ab31562218c4948abd0ec219042a540258b9a191c33288cb1046231c763865f02ea43c48e68a21038a35644a98ae901e203b40128601028a125c3a2481988021f9c18b47ff955e0c5c5c8443d8c6a00b45568a2715750c5e18c92c483f71f9c20088a1103214440fd8ae506224b12184cabb21e22bfa0fdc8c71d8e0c5a02cc05903f60c2431a800d087a030451785cd21e228540f484290cba40ac9968455a4fe2304940443d862a10f421481e9001a1154148810113e6409222ac00d0bc210f432e8429080618d495b8b0f0c8e199446388cb1e4a208c1118845205611541cc81c5038601dc0a188e722922384496816d0ffe43d2470c4290cba45249378f5d26f24a341098360908b05bc0bb9025171e038c4a18bc28fff1ffc1b04455a53e09f221ec403001a10f4148842725c60c2c1118ef7252a033c39389b9181a278a21ec63507fe1152184c309001a415421e81e9083a1f9c00f882f206110f650781a7108a05d421e4845942605dc21ec7e71a9907ee02c800d03f610f222ac63508a910f631a8a05161e10f42e68291084e0c2c57c90f1156a07a4080902505f601bc4228736887b2c3c31a86470b9a199457c817711961ff441183ff256e0f0c21e81c500ee1e149ca86f1062a0a120fdd33f03f5206628888c71d8e2c0c7c68abe83f7003440c85cd0c6a197c16a87e7178a19740fd481985aa283a18bcb271f162afa02cc05912c20c5a2b3c8690616303218bc31700b200342b383210806108c40c88e08b8b0c8421185c491c318d41ff45678642100c2118b9d0ace20660f4877fa5ea17161d890b102da1e3c1258f6e8acf178433488c71d8e241218bc58d00b301640068317161e281431a85cd0c8e19944638ec70016038c08091cd15690c5e99f805980b217141d58aea80b300342b38bd500b228142e6865d0cbe1f9c0fdc69902ce207c2fe8d3280b3159c18b8aeb0c6a191c2e6866511961ff441188cd11d2232445488c71e4a0d944ad8adb06f22c340fd87610f5a1ec43be877f0dee49bc3978b0b09ca442c29180ef00b223840e281c3004a05143a2cc0701010de63b4881883f70c5420381e9084619043e587130e4e1c840fd926f0e5e1d1437886f7160e028c84480d7135646dc5858285056a442c1bc92da97ab283c18b8b0e8acf18d42b383ff062e2f164fd802d13fd0ffe55a802d15b50c5e18b83fe8acf2f144508566978b231c7638abf15ca3e2c593435d87da0f8c1ae4baf9f3220ca5bcc17503890e4616482c707da0a4c112819d07210d16507889d0eb60d125a9c1770f0a1662510c5cd259511565aa8455178928761878243049d27ce7d988c0805b1054831400d805a003452847dd8a8a4f4228ac3f713e500b6006802d08d3246c584402d801a294401684690fba197c29c87e7061a38f2234c00d1572003432584690cce231c7638f8d27ea2bf2006ca1d001a197c29c86050a2a03744f580c319b128760068605148a145632f802d0a2a00343028a1d0a72196c21280dd20f6336410191ad01c628841fc89f30816302a510c5e10cd236fc46385ab1e4a35c45d78ace943b197c28a800d0a72181406e8a1d01c6336453c80c314162814510910894f318d45648acf1d7a288653c801e943b41ec28a494181864e12431c3a507f60c7c0a79264801b145432d800d00591a2e32489410a211456345851514851a2e28a88630c0a192c31a86670d162d4c431c51510c628745104b519ae23f3417f4b3791d22cce9308778944318d4325868b0ccd287631a85150c96199c469887910c600b41178bd5149a292c2278a4890c700b418884270cb2192c31a866711961f9c34c84470ffa1f7c1cc877d077629548888a488d17234c43c8a450712293228ac5150d16218c50e86051442030c38d82ad2212232444b8b509443246c5994a1d90c61a2c28a86050fce037459b48638d1614544fd468b8a2a181431a864b10c6199c4638ec71e4a3e343458a1d0c6a192c33388d310f2233447488c9112e030c1c4871b23621d2439787791785287650e891b16e928763bc872f143a246c5bc468b8c9618d433388cd11d21964510871b0e921cbc3454a218a2a181432586350cce231c7638f8d27ea2b1a50ec0e9136d218e32586350cce231c7638f8d11a621e446688e90a2a1814016865f1822218c7c787910ef200ac3978539143a1c6c3a28dc30f2a1ed46e34a1d9442103c47b89631439218e3258a2f081e218a608c64b0c6a199c4638ec71f1a4fd450149c18486461c1c7816f1d3a2702607c41f1f91218e50f8863145d302e50180c3158d)) (q (ReplayFast.packedGroup 6 0xefc9008e0f0dd225a2178c3f7105e21bc792885b05e22cbc8618ac10ca203d44a142f18c9a3b744a192ed15810a362e085ef206e1ec2017cae7080e108c594802f15ee0ecc0c9c31500b2064c61e402f8e72108c1fb83a9105e21bc4388875109e21644748eb90de20c5404f83b9186a00bc707828703b638443e68215028626c419f405d80662ca456a805d099507e604f830f02590176a11871b231e2b044c1840f00ba07e458283a322fe21c443a8847112e23a4155937f22a213ec3a493030e3200d41eb828d0c0e18dc8348735003a21f43f787650c1d07e60fc83db11da2bdc43c92dc80bb508c560840f231e109c38d80b700ba2bdc20283db160a0e8c8bf887511d24c0c3a68b1b0de2028418783bf050e0a14606812d04520bc412280fb17e90f6e38d84e50ad60ecc0e58b2f165a18dc0fc88e311ca1bcc42383db270208548c641f98e364c0c3a685211635017605e80c5016e194420789830e36139496e886f10ea3b1c792885b11d21d24981874d0e6a2c6c37880a1061e47240968b0501c63b7429281f900ba121c0bc888c89971394352865d218641ec76d80e325222cbc56a8ae70c9a1ce426546a58d4a2b52419c94307ee229c43c882e8d4b2b9c3528ac0905f0ea447f415b82aa056c010481986160a445e392e3101724ec4e64193862a064a402c3b923851ffe5be888f16cd1cc639a87310ecd1eae8a1872f0cc62492388c3150e211e9e14f84508e23088c1df871085a31844168417f82fe301c88a477f958210fe5978b050c9e0e8c0c08785087e0f1c51f476ba39e10c42068b3a832717141908295223100be0c48193262e00bc142458f8f62163c3d545a18b4229f40748a5c8e8b290c0c08a4a8e6718f43b546f38c9a4622364d07b01c63fda184c7e10fbe416437292190f26167c8df4219880a08620cdc19b06111b0632d89d88d4b19445d24699881a0e6c18f892713a50b2e21480e1206207a499c89e3059620ba175c30b1e0900ce52c811900660baa279c30f21ad0bae52682eb09e629ec53a840d139621bc4278a9f26a61ce45338ff70852038c47c44f3948a0bac52389cb10ea23a45138a5285d729443f289330fca13cc17546638902148a30bc7a726a10cae0158eff1ba61e6c6ed42f78522091417b832b02d101ae203872700d51636148841f1229145e6538e65193113e627086e109b500ce3f2813500662864203863d0fca1f2415d87c722f644d48fd85c10e4208641f3834b026a0a747cc816d0ede1b241bb88151af635a49128831107220f440584f904ee09d46ef8c7b00a242ea27cc3591b4a26b484e8d4c86ef0ddc37687d889e727ac0618a4488ab1bcc37b8486875f16341d78311004a2c243c281770b9a191c75b83ff10de181c40243af804a003459043118b361f9c7cc83af004a4f1c28b90310efa0c443238455118e228c27c4311801a1f9c28b84f30cba283c3ad83108b1b00941d78afc8a2f166c3f38f99278e0ebc012800d0cbe069c57e85170b9a16342fe8d588a2f145c5ab44f995fa13e458f45d9a38221ea2cdc59b0bb118562a5860721e117661d7800d004a2c8455c8aef13c22bf22c6c17702ea2d2228ac3f9258511a62078514875f00942c685d9075e11a2309c3b105690ebe2028e7b0fce007c1d790310e1a1e3c0e0816d142e1b0495545d98b1a166e32e802508d20094006865f0fce1a642f085fd02ce34cc577814f163d1636012800d0b3616345848b211572502c9f5459b804a00345908ab915de191c0ba891716121f9c2008b1d091e0c5c504455f915a453215ad3210eee1c241ad82b51e95152e20987852481145e2ec8be089f305dc77444f3a46e0c22232c17702ea2d1a22cc1a71a890dd61d0837488ab191c808444787624cca1ffc5e107fd10f632385cd07ff19944fb88d2870b10a40f48059880e016209dc42902764092170c2c505c21f2a012c91b004907ee29c8c1a80b30c843bf4025804a044c0fd80590cbe037483d80e30a7233640618a7886f3197421492d08623044c006865f113a243434c80dd274a17f467741fb8c6a0094089875b0c8e173433188c703f6197c02c8f250a72197421481e90226003432f902b265a36fc60e8c190bfa1904188845513350c4683d80e320560c44585434585e64a02188c1130eb6191c32e842903d218d4272910b211a1cbc29f926f0c5e0e1454d873685e70a4c054927e83f7009408980590fce197434c875b0b9a00340fd4059804a016455a8635004a044c14c80590b9a191c33188c71d8e4d2c5854299801a0d1202cc65f0226145a012c059001a009414c82f3161e18d432385cd0cca23344748ac906f22be40bb871b0c6a191c2e686651192232c3fe8823119a23a444b88c71146216c1d28929134a1e141888375272a07142cc859b00a21b6c86686a50dee184c30a861708ca13e21bcc405085207a41908e7b07620de41888adb052e40e44b1819d0f1e268a1bccff115b60c465138b0a85e70a640128635001a197c58786470b9a19944638ec7156a281401691cd0c5a038c57c8baf15b60ec418782f28533009400682990cbe17343f38bae853300940069055141d08b632f8732804b016431a800d004a283c06e8a050c8e173433288c7119222a43f3822d0cba1a640b3881f141a300c6658c010a8213cc2af422d8c6a) (ReplayFast.packedGroup 6 0xfbe82c84ac85a701e486882d287bb2a941bac7390d910b4e52c8ae715822bdc2068b2925a641ec39c8b0501c63fdc1cd896c82ab47a42dc407982aa10ac017843f00f20a36146871f0e4a2eb414f876f08a10a3632193df24ba1d8c3ba873f057901e6868807882ff05e4089830f013e05fc632425b978e0f0c1ee4079881e10ac12d8bc7085a21bc763865914b22c145948af70ca207d40fb816f01c603b403c8b2d0bd215148108789175a09f63b9897480f305e418f8983081e10b443987fd10ea23a4438885910de216c32c81130ed201e49c4828d02a205fc187809f190e0b4c5a88bed0f361cbc15087468467065c119425b94b2065c12d425d8ede121c0eb8f6f210e09440b6425b877213ea0fed2ef1fed05560f781550efd07864de86430e7a1cfc13581d703fa04a42a38fd90fa6011c2c283ef0a0d05560aa842b005e4344211827d080a0c8412e839909264d5c3b781e103ae121c843838f04a2035a0f0c40f03c205bc9af886f1d8e132a0f0c4930eee1014845821506424d5c211840f0c864ccc852826b086e07042758f1f05124d7c12d887106ea078442385f9054e02dc952425d881e0974216438d896607d4071816f071909764378ec7081e09740b784cb886207d212ec4050846190c22383b12116429412e825704d610dc70543db8e86383213ec42b005e0f6c27983990996027c121830f27160a1413e86bb03ae421c0e0845689f73fc41f0809f04860c3c8c3828504fa1aec24344f38862103c868842d25d2103c1ed90d1085a21bc76384b301c613ec1f184f289f705bc207842b005e0f6c868842d10de3b1c25980e30c860e32259d26303ee19445f344878c8609ac84381c0871b090c187838d04d60bfa1eec30f1af90f6e1ee83da887f2b9c9a98b2887bb0ea41ee43db881e4344216837510de3b1c0aa84b30c9e07d41dc914e82ab10fc207935f07b605541f1840f10de3b1c21881f701c613ca1edc155080a0f8c1f0842b005e103c1ba83dd25ba0ea420784b30c9e21bc76381f502de07dc07188730ffa108c243877d221e0f6c27d83b9226d13ee0ab818501a23d221edcba926a62f920aac40f26be10ac017840f10de3b1c21881f502de0f6c0aa8a58841b10dc4b141558846190c0af815507664ccc85286ed0f1609ac21b854f0f9208343e784eb1d69132e1d48a8a87b74344215802f10e61ff44378ec7081e10c40fb81f507b605bc071823314b10f6e1ee8375075212cc1ed848689672eac9a98be6890f00ac0b78593077236542bc839287b7190c3be826b086e1f2c3b083db0b1e16cc1dc86171b3910de38f8725038110c63278b2e839b0eb40e6428f96b22f241d0842d10de3b1c1478f8c87bb2e349a98bbc8563038c0b782b086eb2a949a98a7e85630c3c1c6424f8516272c424938081b7103c57b80db165d005656a842b09e200bc00a82b11582197438d81af151e10d4582886f10ea216c4748b29144e1d24573872f020235c418790250efa093c0b7823706e90ac656a8015085613c4017871b075a10d443a88e916522b04513874915ce1cbc50e4015885613c4017801505623cf409b8b7685630fe42078b05056222aa00ac423002a103c21584f1005e0f742188791086e258c5b944378ef21cbc38d935f1e1a21d2218c43116fe43449614431881e0fe49af886f1d8e48f45df8be7075a194451f816f0486111a1eec40f0ffe0fe438d935f075a4b0c43a88e916660f6e0f78bab06822f9a168c26b0fbd005600a842b09e200bc16883a7035e10ac187832f1df10b4621584f1005e103c1fb83a7086221bc763801505a20f6c5ca92c9174d0f6e20783f7074e10c44378ec703ce07bc1a083db17950b465b38b771f1a05cc16843db9f1a184434c40db81b648f21c6c41f0a6500561c683db0ef21cbc21584f1005e103c1fb83a7086221d447480150e910f6e21584f1005e103c1fb83a7086221d4474886f1d8e245c5f38b7f0ca21c6c0fb874901c61cbc121830f05fd0e36207842b09e200bc1c68b670e364b7448b8875166e2eaa1c6c40f11ee21bc7638f8b16510d06811876a832b21641ee828903290cd61f382f787da0c9488342e181f2027c0ad81da85832b045828b2d121e2cba124c28b0e720b7c4288875125d00be0178b2284670c3c40242318492092c1dc8315080e088c19090b106b21dbc0aa8232805f00bc5884225880e0a441628f05084e4b8c11889b90e7e1cf44f18621041907fe44b93e503f104be0ff8101030e06340b481f880bb19742148436805f0174019802f284604bc5604195880e0b82097c42707ae2064097842707ae206459484e50ca208bc57b83d7160a101c1488427078a2f0432c830b013e01ac19a8215044a0bdc3b08769165a19042f487cb0afa16040ca82c121b212cc09942f7863e0fdc17b8340866b0c2c203838d252a032460688ea85ef2ca432c885710b23c9442d88fd051a0bdc6b885b50e5e198a17bc77d0f9a0dc411b8334825f109c597812f15ee4b8c1858291101504be1eb8b05084e0c2c1488407063e3b74894886101c622d48a182fb25ce1cfc39e8b2d025e04a4320806b05ee441c3e543d7884e0c2c1488407001603fc606858d1ee208cc128873f06690bc60b487108327108c0c9402f880e00cc573802f160a0e8c594873905e22bdc18a809f0446))) (q (q (ReplayFast.packedGroup 6 0xa541f483ed213e101c78082eb0c86070406d8129049640741cb826f1e3a04b206dc77b07de189489e851d0a5a11f2055c12120f502a606d80ab002a0b2c05440ab802a00bc0d780db01520e14214865d062a088c203907b20564cb40ac940924660b14055816915360d843db89d682b341ec07c865d062a088c39087270f6a1eec27789d7137620dc3d3829f012a253ca01926e8283108402c40a981520b5400a40a981b602a40a0802f035e00541858291080e109c1178a8f034e2d840ac8c0524e24a3c4ab4159834e252a0a0c01501b605040d081591581068699c83150446101c3e487c5246648fc30d86210ede4bd43f087df0dca035a0acc01501b602a40a08f9926720c5439081a10ede05b416082cd22420fa44d5908504ba3bda0a0cac1002a0c5406d8223005e06bc20381410c821ddc990815906c20f9c1f6832506463bdc4a789c702d20934044828122921be4311860127cd056600a831501b605049908c0d0eee00bc0d780a9151e088c0a1816102b20ae41a382bd01920adc0b4873701121f5c3ea87d11fb2253c12682810dc21be40e691bb0002362c57341cd835e2a3c0e642bd81b6050c00a8315181a19040178ef715361f740e642b9a6421ddc18a88bf216205a41928089129e093489f4141805e06bc0548a8f002a0c5406d8223080e0af43da93430ede1dd4a04923f058a033c1f88b05181205cc15c8353028209748a486f90cb2180c54e84588283093446c89930c4619640a042bd805e06bc0548015062a036c11181a121ea26b49668b0484bb005418a80db044600bc0d78281024e028c301825c8343005418a80db044602a401781af080e1c8439381a1057a069c4d68659053e11441b0894f07ce0c8c1c0914926560a0215ec02f035e0b442fe82bd1a8a174c5f442d19a920054393872101b600bc0d7829f08a200ac4a787970f2a35146a386f90c050af60d785fd1a8a17242b442b9880e1b5c4d68d3c834302a4017817303410a9e310862705a23122054c0db0846005415880a907e20162054c015181a02a20e6c2a7039a0dbc20a8b9e83432e5415c8b4a81b7005416a8b1101b606845828af701b6109c00a830b05220af4080902505f605bc11b89a8857b0c7c20580db084e00bc0d78a97002a0c2c14888f7158244e443741a187ae005206dcb1101b6068415e42db953618ba15ec02f17620e840d7801507860c546be42b99792223c5e541a181b600bc57381a115820fdc1d388ff10ea23a40d783c3002a4adc59487511d722c6c378831501460a120d0c02f074e0ae206dcb1116462b9c57b840d005e036c47b801510ea23a459483150e721d243898ac1080e108c15e892303421e444ca8390857b21bc7928ac116522cbc326873913b9036e01781af152e036c15cc2bd15ce0ae40f783f706822ca215ec1ef17be2ee45d183f706810ae64478bbc854f2f9c2188bab10d62f8a017c02f054e005435e87e716210ac618a8014805f005416a802e854f0af415c82a7002a101c39580d305d64a44780876125b229645828b2915ce1ce48618b2f20f61e1416d80e30f5a0ac447d88ff109e500215ec2b9057a0a9a0bec65902fa408215ec015080e034c39582eb1582005439580d325b22ca457380f50e720af215cc2b925a6296215cc015054e034c3958ac116520f5c573873901ea0af41d482b885b7005406985c10b9e171c58d8b2d0a5a15ec5ed42bd9582103c00a82b111fe0fdc15cd40915ed0ac600a840710de213c16f828914710a9e215802e851f03ec8d94157864e055c88e425d953a36fa12dc3bb22e103ce09480f283fb1f349ec81d6838b224483d401596ba00520aac5e90a8a09f432c82bd175a1e243b6815481e714b42fa925281df190c4b183b1086e09749ef4015802a2c4206dcbd3173e223c5ec40c787ba155c38f87250eda075c15c401595aa036ca11801480f31ddc8f44015802a4a44868842b00f206bc547842d10de213c06d92ed03f9005606d942301b6197400a80791646190c21081e921a2031c202832121064a6c31783ef205606840cc854f264226f438f843701ae49bc07786e912fa10d2077c4050c8619740f49083253618bc81581a10332153c99084210e261ddc1908871108e0ec49a740c7875a044c4c18ae715ee103414589d310de21c4439884f108e208c3fe8b2903fa1ce407780e301e60b6c8b79025165e05bc2e981c3038a052c0a287f10fda202440780c7054e0cf4173893e81b701e400a843f01b606bc868825b051e0a345b081a7061e34ea147d297051d096e0d7842b04b5036e21f8079002a434406d82b115820a34321840f26be10c4207840510de3b1c1c642b196b24b0c5f1879112c5036e56090d115ee2ca406d83a70ca21e4420482b1147d13ee3008d44887f10fc56044cb8d524312106c6430766097410693de84bb1014213877504b912ce766822922923ebc9d642d38b9e1eba03cc07905a6508c56043dda4ba155c2ca87730e7e0ae2169c07905a629648618ac085a701e416983dd09664a44560907b2056038c07c816f26be078c4378873109e228c3fe84cb09e71ddc38144cba522132c5d58ba7172a3bac5d444cb8eb22f9c5e58be507464e643b0870283fb07f457344b3a5a62b021eec07914fe29b420689cb07ba21ba256c71f05350f7642783dd14fd) (ReplayFast.packedGroup 6 0x2ae02e805901d602ac7218ada81d701740cd80ab94ee02ac0128b848157174402e805915b5017602c80ab01d62bac3f3805c8573071457542958eba0cb20ccc5530d0503ae0558a49075e02ac32e805906622baa055c199015603aa103c49520fa49ba055c3bf057210a483d92b7205603e40f1865d265a056c04981e524ae02ac25940eb8852081c98f820700b203ac0cc426f9f32057c201826e81d7100c075815f21860a54137c3bf05761b5a075d0c30182191c201826f01d628bc51d878522ba231c45184f7245103ae2e58647161a2c2c57c80eb113e1ce48ae878505be2c2446382e710a6240c78082dd0ec20da49cc4207833207140cc805921860304202826f140a2c2c2e580eb05e9067e39c86490bae457446388cd109e3c9447489430a52119c16e874b0a4e017c37a86f708aa13a41ab88870822236c3ac871c833310a402c819b14d229340cc86cb075d06662148a69149a067c1d7907b01f240ac32e842903d206642028207264212b48414199833e0ebc83d80f92056197421481e9080a190c103832107de06644f79326840f190c202932d03d228f44dd929b17e9067e7218207001a067c83d80e3152a0bd65858ac915f21ce432484110eb20b7c42942f3859a2c2a158c65d085207a4070903105621a02170c62905e5068611590e883370b8432e842903d2066c30281a085e718fc459858485e303ac29342e781d64a2a170c0590cba10a40f4907b20564cb41bc9281271e0b84058831b080a420c0d4800d1ed2190c54a9158852b10a40f480e1206248643728295115d0b8630282f285bf229444d8ec50cc10aee3bb93210576379a16ac4c316190b3639c846680b3016456b8059081a0b5486192d320f640ac071816f15e22bd457486490e72172c16642d580b20b4648d8a48839b11d4239864480b301640e682d105aa0ae41a68ad908160e8c861902b15ca05bc32385cb0f0a10bc33042d585a20ebc52342d185a20ae456c8ae10c92430c83d902b15ca03e40b781e30f0a13cc571855f22b90b4652383ad0bc20b44571863305aa10f457242d5840e1b2c56c8ae11586102c32489a085a3291c1d6819f27062b920cfc65b03d2067c99085031ed1073602c84290cba073486192d320f640ac99680f9030e056c16882f1205605bc83d80e30492191c2e582b7159e2b3431a84fc856f172c15b42d1839a40ac83d80f90cba10a4996815b030e034438881cd21860b2c815907b02de038c969840d0492191c15b8acf158e1ce4166c3a30f0a4a2c43788c711fe19841e4860910a90ade32383f9056e2bfc3c2892f10de21dc45188a50b32181c3304249881a2c9c581824915a50b2e2e585df057a41e458c41cd839a00341d78a51058e295c31a86470cc2231c792907b14a6038c4a141cd839a0b1c48d8a5304420adc3658a44856f1ce4206828b20f6038c3ac885510a6182488241cd881a081c365891b1496294c52283a313a621bc4278374833f101432e842903d21ddc99089bd1ed20adc8f481cd0e3e13b40b085a9053e067a163c5e10b96295a160c5e11fd90ade32182b6857b172c2eb8b2a8573469c1d9818f101a0b8215bc777264215142838f2885633da427583028443191c45b420787620eda0e6c65d03d23da427684eb0a8a088414f83d9006214640b0869a82d305a443b419f840e067c2df854d106d016602c81cd15ad09be19083b304dd073602c8141080a10ac0e680c127060e641d18ad9064209be73d818f2636121481241cd898615ac5718ad90bae139a0a0c91b148d016602c8a0100b212dc57840598282016413781cc84930fe4124426f881a0adc158864904de288a15bc31d0bae0adc261856b20f6262c52080e30e723af41d188c4849b192442e41cd839a10ac18d840503d209346c284290cba0de4815907b250239ec058927f0b4a190c006424d92fe27e4126800c80b3181415b842b0c0a0304323831d0cca234c43c81e9086a0e8c214805914050ade215825c85630c747c983f913f909762e580c0828309743ad81e927060e8c0a084b715fd073630281e90399097612e82b1056610ac0e584c301824e0c87d83a3119a2bfc57e8ac7102e28aa158c25d05620ace15985d704de12dc56742b3896e2c92158c42b0cbe130c3bb932120f20304389853b21f64e0c18d8e39119a1e8c474874c84df2a84334425d84de0ebc12e93210e2629141598a5084df093412ec26f04ba234c43c89cb086a0eb4522426f8c66246c52a425d9d7a22f2126c40503d210a432e902b06f241ec9408e7b01623da493f424b8b2636f2120c1910cb617a48108881099108be1d19382844f197c3d986011bad0736214865d03430d148154169914a29ba0accebd13e90486111840306b242c40a18761048100f601e8039025902a60f4842901c240c483d80a9205503de31f86ee81b70f8407b40a985ea4ae204bcd251a3606e462e4045808a11ea045c007241500be04b808b0041005600a80a911a2005405480d30e56502400a80a91e02034c39582b1058e1b1411d8293052a036c32e8429080e0bac01781af152e04840949149213e1b04484907b205606641e192b7050a028c091860117ba395a090d1ab0ef61cec3a9926e81b7005405480d30e56502401781af152e005418a8ef9002a02a4069872b062a0b1c113823b0526)) (q (ReplayFast.packedGroup 6 0x21e421a804c848f11ac31f82472396035c26e87710a061f3c105426b8732191c0db863f00de0cbc0138281069e161429f86231ae219a43be88c7114616649ee8464848b0a6c32f8601065e009c20281b7137a1ddc99081fd00de069c83b8c0d0e3e109c1b18091048a19bc6c140918122134c010829709da0bf47c84245850a09ac12280d700420a5c947429b865e0a3401342059f6e4c420dbc32f004e081432f806f036e0cbc013830d051a03bc2fe81a71a8a030412cc74512361192102c28d274906de19780270cbe0a3444c41a98c6a294206ac40501aa0fca0b6cca70a2e39944e18ca882770ebc0068a56820306cc0db40d99a921e8c6a3406f80de0cbc013865f20f6040414d927280df03642c4832f004e01bc202865d084a07a476882052056040c1728e7b117101be14d865f01b21624197802704ae01bc080934480df101421281e9204a04ec4e2903907e605b406a83b104b223bc1b081a926464844037929d05024174990425982da08ac12c872d05fe4f7c3e6873f03ae18743af40d5880a0ad406a413b87da0c8409d429b81b216241978027084a07a4202829b01de41ec081810505ca2fd451e902a853740ac19780270cbe03bc32e80d90b12109451e927f20f60754000829b113105b63ba876f02da075c943429b8c7e1ddc1708ef484d7091c37c828484b731b46d48db31ac6127400e41cd8a8a07a431f93d109d6073206cc0d904af0cbc20c802682ef0c2c148840323d505ae194930282570a5c7a440d981b20cbca11802681b303041978027051a0032051c5a113d901fe23f862c804f00a42c4825b004d0136531862d1519009e02c8121004e2934521811514a5009e01380290b12016432f85cd075e013435e402780b210140148589024203640518321084605ac18d8113076204ac1d884230642162432f93a50bfa307c841802709b23e5c9ab908b04da095c1c781c10e1a1c249924027876236646a2844704ae09841318d6518de373401384cb00fd05ae14d80a38b12069c0b5831b02ee028c20a86470e8a07d4763886f148a272c52640a38aa2044c20a86470b12197c1d7802d0b9a05d491e84f10c0e351441486011e42125c23580a30b2e34fc62f80530aa905de2c481a70cbe4e942fe8d4502ea1d120b5c589034e05ac3a28d3a82d705d469d40d980b210140148589024205dc190842305360c6c1d880d902571904990877706c6489c1ad8257277a0e3c095826b086e05ac15a908281b3191c2c493a504361994469887901b22ad214dc423064210142c4865f11323034320932121061c2493c829b19ee003c00b81a5130a09ac21b83c106fa0ad20bbc0590cbe00a42c481a705ce290c1d785cd02ee3514300852d1a850b9e2c481a7063634ec521817782ee2aca16fc38914e5096e3f3825a85ab2b4c9a98b2684b73e64116402984b600a215dcf2d07150a662ef8b0684df2f3c7c9421b8c662af2083c5d7161900a60908029020e2c3c08a8b26820f00a408381210436045436684c30bc2294a10dc1150c96086c59284c30f19086e3198d7707fe234c52988790ad610d41d18afe820f0484083802883372a8c0b4c33b1615041e08385e10bae0b545264107961601e68cd8f8a8053016455f8059024200a4083807909864fb403c81418ad6139c559410780b22ad203cc00d0d96003455a80d910ee2294083807914ca19a2083ca6b0cd10366206935f086a0eb452d402980b2048401480c1098615ac0a084150c961814083831d133e05a406c41078c964b940838ec70c662a8c437838915a105063028ab502822af20b4c6671f0e234c1fc8879146a287a0a0c5d70cd24f744698a93166100a6060860506360a6432c81410532197c6c18029058236120a0cc0d0cbe4c847b486971b05048602e8ad681d7027c89f405d81d60ef402e411f82b60792055c63315c5017602e80ab0b962b92055c05900ba2abc075811f15b605041a6845b01562b940c08ad906420ecc0e5812082831b2c055cae502822b940e580ab02d22b8a0a0c0ab10de3b1c3168ad8823f03ac56d80c1023e09bc0a08321076604860908ae282832b8c4878ad8823f3f1405540e58302152a02ec059155e03ac261819b01d606bc261856b028201743258ba10cca234c43c88c9118e216c763865903ce2b6c75d80ab02de2b6457093fb07462b7c1e683c709ca0efc04f913f0fea08dc796853f26aa0dc202ec64b1742199446988790c0a017420991d3055e01540bc88d310f228d446688171192225c42389b3173628a45b28b970186039438d92ff0556047c01387f282830504261819b8bae2b8a0a0c1410cd2234c43c8adb0d9602aa0a0c56b0c0a05045cc84e71725050633488c711a63b1c43c805d0d5e28a41c48a1a81d703ac10d8b8b01d629dc02c8b3502822e040ba819b0c9610043f38b87091e0c5c512421b81d629dc2cd82ed033703ac53b891b1705017602e8b8e81d7096c075414182ea178430a411787f218cc7ff40eb82822b6a055c389158501761c48b62809b088c14e84f10d621cac2fe8dcf1aca1ab410d883511ba1c7437f87010ec617146e886e7034e1f3408b8db4805313c4086853b19ee125c26984b909a213146328d811b0e35fc02686cf0051016602e8059015603ac5c1831300b2017405580eb038a2e0a075c3bd15b5) (ReplayFast.packedGroup 6 0x27f44e589fe818b0ee48c3404d809a2b4406280d9838a2c32062d42315c64b4c5808411164a41ec0718059089e2724437404d838a430c02e863328460164969804d15a62c0c58783fb08163e1a026c63320f6430c07192d32846170c026406f873e4e62026c04d05ea2b6a026c05d057a01641fb804d081a279a02ec647117501365618ae115b2192420586611f064b72001c05d0c6a01349908713018a0cbc001802900b2000455c907902822ada02ec32f000600a42e580d9065e031400180290c8e016402e866511a621e403789cb1569036619780c50006016455640c5865e000c01480d90b96031206cc32f0002013403793210e26072c3bb84050006017420a81e702be00a42c4860b023e036414589cb07f2093c4378865042a4c6206cc07f158d03161978001009a01bc0e5800300ba105401486470cca0abc469818110f203144e58af8818b000402681cb158d01be9f1804d865e000c01486470b12016402e804d16be03bc10d8ab5081a09ba026c32f00060174077804d0c662a8c56889cb10de3b1c7c58b24809b0cbc00180290b120af4077805d082a191c8e9866501ea234c43c804d13962c2a026c32f000600a42c482bd00ba10548e980f5159d000e000800301b20004062804d000601bc7cc81cb098622741178ab2818b000c06280d900010316001800126421c4c0628f99113a01bc026813b20f24f8c5a6814182d643ea09dc3bf0eee379c10a93210e262ab49f18a15169e172c061886d10960aaa08fcaf900fe2c3a026c0010006013406cc30f077e057c3bb9321248e0d8c6f3835d07ce0c94191822b03ae441c1478bf8818b00042618002809b000c7cc87770c9600040af83bf248e379c1ae83e704560314463804d1d8e103c75d81f702de07f407181db0602098418240c58002130c7cc90fb11390136001800109863e6444e81cb118e3b1c31693e315f1000e001806f0189000e026800301c90136325800315a235dc4698879118e228c000841915920efc08f8ad301b20134563411f800215ac51a8ac6800701bc00180c584362af420c8ab527da01bc0628abf27e6191c46388d304de228c43c840b086a2acc1cc804c818b050400040038c960004001840f00aa4d7c43b88a50a222c7c146820d05962cac06c8b0080ab18cc2eb813a80071064586864b000218cc00183bf0832041c33288c7119a228c4748055161e243c0268af880ab044c1468b0901ba030c38d930319b617bc58340038bae18cc32580010cca231c451815b1d82000c587890f023e2be2001c0011d82256c32586330cca232444b82cf035e15ac1468af91612104c38d91d3055e01540bc809f061e000c58385ef161603b48d880c50fe6321a001c71b1efe4bfc272800282b71064502413b8c961994098c51f11a5047e1d9804d8642258c0268ff081df0ef400040e58bae2b4206cc4130302039430382ae81af03a44cf4091830228fa037d42300020244065927d084a10640f4865f20f6040c20280a5013214ec0378bf501820b94068c5cb1c69032e0e8902a812300041df8001012241ec0818105023d0246000907b020a040c0ad865d084a4c1c0f484050122032c068835906be1a74192877503ae49bc1c1937904260a0a068c0010452083a065c32109e9024683d81050206056c14680dd077e09042f7806f27964efa037c18b05dd00763198a6f0a8241ba000c001065e009c00e856700020cbc013801d012202d4006822101a2024403781a90196199a068c00d0122295a00ec32f004e000432f801d01a207ec43440d58056350c2c98db281a30244000875b00de00740d493f30197231c7638a430c5a292a05ac42725c6100c18580b5181a021205ac40305220c2c06980b502ee0b242ae80d900410246000832f004e0ebc148872b0ac20c1c112404d82de2472000c091009a0cbc01380cb01aa0ec43bb8321083e101406884931fae090c22381a103da0fc410b8001060903560658091001a013419780270cbe4e942fe8c1f07620346190840505d2303c20f82e3277a273c3ba80d4819702440268321065e009c20f8405019630343098c0e8197024409d8647075e06a41978027083e003403793a5045a19944638ec714860ec444a404d80de024412b813b0b960ebc0d4813b0c8e032c33288c711a63b1c43c804d0c5a0b7a065ca63045e2982048c091019603447cc834881a30244065865f1f32261a065c091003a14b46e54091865e009c0778091065e009c00e8427080a1ddc4de828d03fa0c3c03781a720ee0cbc06b8026816b0a5c07d84ed019602d2017c52d005e04c409980ff01a1036607f82f681af0a3c5fb80d1004211d40b08095277d024600e829b0cbe0cbc013830f113100760db8f99065e009c00e828d0b96227200ec06f05360cbc013865f04ae024407781a7036e1ddc44e825909f6154424b846b1a7e007469b826904da036469e4091836e4c8438f8405137a1ddc1978027084e01bc6068091086e420c3b881fd052e035c128897b1dfa0bfa048c0911b09027632f8a3281230cbc013865f080a06dc4de877703fa0a6c03781a720ee109c2a8860108d60914048824704e219bc25f825a812302740484247848a0e640db829b0cbe1804235832f004e095c20289bd0eee4c840fe889d181a1c7c037824704d619a446388d31d8e)))) (q (q (q (ReplayFast.packedGroup 6 0x7405ec155276d01be31a8ab880ab01540378669011f0fdc2078f8480df000c7e2899880ab19a44698879086a0ea4037404980aa012400e8aa3156a05a456d40558092041c0248b0d0092000c02a8aa3003a2ad4325866511922b24584871b12b62bac44b8859011e2c2c272913122a2118405e8769061e034458780e504662be2072c3fb063e0e7c9d4817f06850346213864b0cca231c76381e70b121bcc08f8c5101230ee444a405580922c342eb8049011e007455a8b0d0c9635dc46587fd118e3b1c0018aeb084e0154583852d061e38d202ac7690dee204c3d48399073e1df457c830f138101361cd80908093034402480e501a2023c024804d026201541c4887110de3b1c75d816f10ea23a442c88471e4a103c32581e7164a3af408a86090c1602ac15e865902062c043bc87910e5e198c2dd410387520fdc18f88650512040c39787490e960a8c15087a122c1040e2138d71060a1df411b89ae80ab175c024404d80062bcc02a8ac480930074026804881a3040c00e80d10006175c5a14103803a012400e80d18436027600e8aab1575023e2e0809d003a023c55a8b0915921c6c06882f315b50346047809d278e2c2c5648b090e361704325866503fe2322057c1f927ca2c2a04ec5c1011e2a8c00e8ab50c9619944638ec7013a2a4456d409d811e17045518003003a2ad432586650cbe02bc5758b0d0ed2232c3fe85c1013a2c1a057c52d232502762fc86f70f621ea41cc839f0efa2be40cb9186809b103c026863315a23f149af408f811e1704412408f8b820074024406f803a000c558404d87ee3ffa024c00315e62b1408b8ab0803b0714024809d0852013400e81e900de41ec0c885450b4e4c54220864127a1012600e8049011e11c4107408f803a027483d806f0a8a1a7a037c04d011e197c29c809d00de172c6df4049803a013404e808f0cbe14e432080dd20f6040c082818511aa15fc037854903aa02640f2804904d2034204ec01d0cbe013404785f50a6a263400e804d011e032c83d85f50cba10a498385e9013a040c32081e9015e158c2b9862f09de4de438387cb07c2146a057c01d0bd241ec0828207009a000c2f492d3251a054204ed26f05f2447c30f408f838a007409d8141003a013403780030cbe023c18d809d02c211ac0579025271e4c547fa815d086e4bec78d827d09d607020aec42903d20ac40ae87b902bd02be0c78bb726f24a3405741618cbe14ec068409d8bea14ec6c1408fa05605840a08495003a18fc214865d03d2063c0c6818726f24a3407b86290416452404e846b09be41ec081808e813b0584026806f0b9602720b0c141003a0134001902b20f6040c24a818f03c64a3423a815082bf49143de92fa82bb4de48de92b282b7063c26040af8c7e10a432e81e9126e4a0410586e5015e03820a8c4290cba197c06585f5260e14ec6cb8f1312f2222a0a0c01d009a000c32f814081ef18fc31784ed01ed0506818926f0852197481592d3030e05049409059065a02ba0a0d03124de18fc107873f0e7a057423a812903c2160c2c287bd0a762a0a09dc5e90a8a196c0c885b720421bac0f48f6909d604a48f492450d3e141c9a083df008d03be1cf878505a502be27681e91da24b5405785bd05b1013600e80ef20f6013407192d3027607141248b0e82770074077804d28462b92077d02b02de4b4c077813b038a2b1c15b8af8827703bca1192d315b103bea11907b205601640b780e325a605040e280ef02750506a11907b205601640b780e3038a03bc56d413b8b960bd2077c3f701de2b0c56785cb0f0a24bc39c928b10dd03be20587850bb24b72026c20101fa03e40c281910bd2142c02640d9a20a2182026c5451511007600e80d901de00740268a0d05662b8a077c01d01b2013400e80ef000641ec0a080e315e62b441d48b250c9210d4400886f10ee02dc0618f25114a2c7c09d86670cd21e24304856d175a0dcc392846d09024bec3e0414180060c745168aab148103be00e800315e60af4412401d803a493c077814115b641ec0718589033e2c2a0a0c01d249e000c0778aeb15920fec4ad804d140a41ec07181910c6606bc5858ebd1192232c42c87fd020e466440d80bf0172043c0a08af90f2203120a0c769063e0e7c1a187b1029224d2077c0ef00b2013483d80e3028218cc4ae8ebd05662b820a0c059000627f44ff840d139621bc4278ff70e5e49bc4f4877d0752175c2d940ef8c66007483d819101de0ea421a8877114a3af439140ef80062b1457883f90c923af47c388d3081621e457484350732237a037c1c5018100760a080ef009a07145648003057218cc0f781af0182256c2e18a6f118e232446688cb114622a440b88e90ffa1da4776801d02920544793806f15f2063c8128b0b01c6047408d810f0172030c3f887f91042220c0c18fab0906277a037c76900dd0506026842b018229bc4698879028210cc02c4141809a10ac06085c3104a013421580c114de234c43c88c90a82191c319865d03d2000c562935f07a60f5420587f515d2138c0c78af109ca2bbc321912712260312077c04d01de071450240ef809a283c53788d310f203bc0268a0f14de234c43c85c3000628042278a030772090c0c7839313d21df41d485b2827706442128f95164a038c75e86690c121704488837281df) (ReplayFast.packedGroup 6 0x344526800b001a03442228a568053009c02c8a5e8037192c20783a9272d002e0058f310039002e014832f0016006c55a801d005e2b6c024cb0b06761ce43048102805f101c325830b0522109c1eb823b023e0f145858af916122f04272899d082618d4463899f27523c94071816f0f5500a6005801b156a00a45848aeb003a0364090888f161500a6575801d016a0484358819a8037002c00e8091025e2b6c83d90c301c62c2c02e8a9901262c22005c00b0036012431a8029005e04ec1a6402f809200740148633081e192c1fb802f022a2c941d48445147e2c9c0b7817c805f02ac9fb8877114a43ec3348ae500ea4f32014c01d0c6a182c318840f0c96079c1fb830b052208ec9e383d707522bf49fb8a3f063e0134438816f12be065432c90210e4e168a00dc01b0c6a002c014802f15720d3458e907b0e72038c21c402f8036002c0148093155e086c55d80fd088a21d455f88e900ea1d4455b401b801600bc01483f701a641ec81590c325a6038c0b7801a805f002c01483f701a6002c1fb90c325a6024c5908a37005d034e557824d1575024e1978092805300740978291061608ec55c83d715761a2c559400b81d6034c0058121111e2bc4075864b01a6144446988790016048444788c71d8e0074014862d086a0e640c98afe801703ac207864b01a614444638ec703ea05bc7928635273a038c00e84070522002c07c8ae90c5a2bd4213914317820f14578872f124a139433140d3803a034c57780f9024204ee08a8b1c81a7101c069872b05d6048408a940915e103ae00e8091156203e40148647003a1b2c55c851111a621e421a83a301d608c455940f9803a0366185842701f24b8c1128bff0e4e0cd46068ede8037017400d8b2710662b9200dc3a90c6a0fdc06c88ff003621da06ccad90f0a172c06c887a80eb179c03a41318c920bc208bc5d316a5041e34883768207194477840eb877e03aa07ec3f7105d03ee1a48a9c81f3033c0bb40f787ca0a9a079c1af0621020e0f48082804f0cbc0134029865e00a2072c13f05290096278802481a306bc1d740c7884e2252062c023109902fe0f58948817b131419b40af8c8e123a04ec7e506cd024e00e872b01a6101c1758f01013a41ec81580f901fa078c0c284750126478a04ed0b9085246ac86192d30cba1d047ae87e2812304bc02c401da5760072009c0e90025023e3b485430292455a032c76913b50156323864b16a90126207864b123d00be32385cb13cd007602a802f140a007432f8ac900924c4c7fa806512822c22032c055000600bc00e8a0500924c4c55a810d1616038c03283b90486023c06288df1fe210dc06083e10b96121c023881b0d6e08d48a9408f8c9605bc0cb848f018100be0248055003a2ad40178b090c6a192c0f380e316161394288899f2782231c1ea84131e4a219c57c85d5136e16443978779161d00be02a80491592007455a80e316164d4c56d80fb005e019657c811f08260554551899e805f027c18783b9224e090c01786d30e7e0192037c18902ad01963c7845680ab015402480650c96038c20781f71d8e231c437800300de267459c406f80064fdc5774065803a01bc02ac0550c960124071840f03ee3b1c437800327ee266202ac01d155a01240718055155e10344e5886f109e1d6455d4055803a000c558895d013a086c05e866880930074024805500ca03745028ac9156a2c2c58480c31989019602a8049000603940478065163a2bc41fb906c80cb197c032408f941602444fe405580aa007432f8049140a2b2455a8b0b01d24d4c67f8adb0a76029462c808f02aa17d406085cb1a01023e24b895b140a06bc5518107278234048cc85ef017e02e4060817b109901560248003011e192c02a89fd158a02865ad8ace80ab103c32583f90122282c1c4930d1f0e21dc5708633114a2c9402a866881230fe4207864b071221bc7c38ec7260a0c72047c01d000627ec55d8ab112ba12dc04e8669155e086c02ac15504b9012602a808f00922b2456d935316150126047864b00aa01240018aeb159202442e080af161218d438d8511118e2324320885b112e0a642e580a1161e151432c89bf061e2c2c57c8c0d2262104c18f839f27a211745a8870b09124942057c1552771024602a8ac9011e024458486350c96144446488970e3602ba048c055011e192c0248669118e3b1c0aa811f018e109c1878090811f015400e8ab480eb0284296845280ab012402a80d1011e01d45618115159d01d6325838910ee2294288807515be4d4c58e4075871221bc7638ebb02de17042e580f30a8a19642ef81030142045c00b81ed01ee26fc15d807482072b749a98b1481e70b54572408f81a2015402480f30c96000c0818acd158a023c28841038c960e2443b88a50a222bbc325838910ee2294288887110ea23a442c884710de0fe420781e727fe182c2e58b21137e19640818afc81e7034402480f300062b14047815521f62b4a079c04900aa03441c4886f10ee229443a88e91e4a192c2e085cb02aa2c9c75e85df0c122c64050846b0a5a13e426d84e109021bc4291874d0e5e1c4c84380f2822f0284235852d26ee136c245818481a3015402480d1003a000c5588aad155e172c55f89bf013a2acc305860d0d31034606880e5803a01be0378003013a2ac2068c04900aa)) (q (ReplayFast.packedGroup 6 0x7c2c4864721f6231c46688cb114623a441187fd00aa2be4077807908d62c1a02ac01f1616203410380250e5e1ce450e8ada804b00bc994874b160e1bc4296846b23a1008e03f801b80360154009801f0cbe006c0d7907b01c640ac0b7804f07561784320865d03d20cbc032802301820f2c1e189b500f6365a011c01f0bc20eac50281af01a200942a8864712b62b2487d91991036231c46688cb0046043c05c807d1e4a228c40b88e910461ff458381c308d6051403c8b0b0fda1fdc57c810310fa210c56d84630472090c6b7406581a20eac2f086410cba07a400f84070eb63c044de87610eda281458590fb118e23344658f25102e224c47488230ffa03f43d68b070efa11ac937810303ae2b6a00dc04f002619740f4832f003e197c03283a9003601ac00e843520f621d443b80e3102e229403790fb01820f2c7b483c309d613b46cb811d039a14ec03b848923d101be18e815880d711143ad401b80ca007c00d4065809e004c00f806b014602ac780872b12ca1d6c780876100de0e641cf801f15f21d6c87d88cd102e181420389bd0e56197c83d80e3262a046c05b82d909d613b403281c1033a094c085406f8b9643ec46587fd119a205c463884f003e1eb43d8877d0f0a1e0c37b926f0e5e2b6c976881b02360b740879191219501ae02780130146007c00680c121f629344638f250b96197432f8081073e2be483d818f00de038c29c8b0b00d6023c56d4081803e003406090fb149a232c3fe86410b9602ac1a584070cba07a4197865f01022b6c04285391616026c57c80e50f0a18bc3d687610f963db4475409b803e0034060865d20f6063c03780e3011f041425a820725e2206c03b8b070bea1a9a040d0fb118e3c9400f8b0b00d72514584404f809e0eac2f081af00260cbc00f865f02ce01ac48d807480d7348469293590785013e00f804f001629341d4843510ee2294334800b0581013e02783a900d61d6c00e82c127b901ae222804f803e013c3ad80aa809f007c19780ab080e162400981e9009e3c0485c91ab00ca02143ab806b0ef50196780872b080e10a432e874124de3d7404d81c0809f007c2e590fb11922814466881711522a8c586895b16120194047907b01c6046c40d80bb0189004e009891b003e2ad4009801f009e034405781130c860eac2f08b0b00922b6c33488c711963b1c411892b15f2020458787910ef21cf439f8129048642245d689bd08e6036c0e98f288103178433488c71d8e24ac57c88cb10462b6c4ad83ab035e197c2c491cd144203ac07880ed028a052c3f88809107e020411c8243092e18046ba40af802602d42348bf30756178455e814f0ed202ba05ac013003e01d40d7865f065e059c068804f0bc23494301852d1a4502be31983f70f7e0ff446483cf10b23b82027c013009e01561d58918809f004c00f8ab50bc2007c502895b161619a44638ec726961d6c0278ac88027004c005805514860ea41fb864b13a228fc43b816f114a4574057802f0c86002c33485c10bbe0b1c52786590a8a14b48f4846b131209f46e587b50cd60a7a057c00b14a901fe005801f1499015600f801300162932016c06b0059006e006807e8027004c1fb8055015e181400e8a43003603a452940af803e004c03fc3a92706030202ac0550eb600744f54055863a0ea49ed93f28027007c02a800d0182004c5e88ab527e6231c4648f25140a2c2403f8b0a8027007c02a80a3149a003406085cb0cbe14e46df85f521f6231c7928ab516162c240098b068147007c502400d801a181400e4055803e02bc051801f00aa030405a8aa3156a4fcc4638ec701561af4526811f060e0ee406340b58146007c526896b0039028e00f80a3015f1814055c01d1499028e00f80c10b96028c9f988c7156a3b1c4ea8bf115b5028e18e8ab515b6112c585407f83ce191c07480d7015e13942ea83d50b221fd203dc5e70a7501e649489a5022e1d840a19060809f0fec88488cd102e232442c88c71d8e0eac2f0864b01d2467499b835503e60f3c0d8807b009e02e40b8833f06861fe4152873108cd007e3f384012612007a016d3870486085a00fc4010fce007c02c812100fe002c017802706621af422486590e26028c0168b45016a2dc2016c5cd005a173403c8af0814729c4543935314bd01fe00f805901e900b61668b40803f1f9c20e80f708020cbc00f80a301e61f9c19886590d7a00b40558ae4805b03d405180f30fce100422487130d7a17340168aaf059a2aea016c02d00fe0c5c56c402d83ce1734016841500f2182c91e8acf104e0eac1b783fb0516211c3948333055103d605180f3066204343f3840108921c4c32c81af22e244b41138d0d045a09a424b846b0aa235a41da827704be09d46d8922d034e377c6bd8c7b10fa353441e81b920fe119a054c0f501ce282a00fc01f0ba240c401786e522e244b4815907b01520dfc5db86051eba1cdc82291b881472d743f3841d01463f7c00e41038e72367c0988749016e138c38992fb0c5d03f603e932f0dee12bc16940f988fe4b7a051c0a3100503ae2e68b7881b31b8c1c9409ba0f61b1404d40d3932e18ba05ad353177502ae16a8abe81271c9438f829e81234d4c5e14075829e2c32036cf811eaa0176036812c809b00bc2e8800b088a2932017cb5d001600040688a490016) (ReplayFast.packedGroup 6 0x18bc33e8015016614bc18a84070f6a0b2416280c906a242e427740c3862a303205dd0d500ab077402a40b9802a024c20391230c46008c00a80930f6a19f2011c015016614bc0498315080e19e433687c90e42303405880230c5d02c628484ef016204b2011c015016619e404984070f920c5429885650eaa008c4a78351020e48042ff859f28063cfa05bc315024e3f0205ac6f7006502ce8bd8014815f0c5460684d704e6025404482c313262a6c05f856f0bfd02ae0b393d500ee3bda054c315019e3d8c045407b920e01ec23d4003802a000a034c03300d236c2051c6ab0065028635f84cc8017002c01f408188be00ca03fc5e3006501be2cf85fe80ab01fc00040498cea040402a403380921f94024803302322c1a019c04900660e8c1d48afb0e2e2bb2019c049226a10ac0198ab71b4a01bc7c781ab0846135458c877d04320fd457691cf258621cc52787fd0be6443c58b406f809245ec89a85c10bf600cc55b863d15f601bc52783c302e60cbc202806b1f3235342ba835106a617fc04e904b0b4a2b746b488151e7e2ff435980a121be2c52019c0490c7a195c00f8033160e020487f8afb0746028c33e80e1069610a483d911f260e3842051c7e50091020602487e5149e01240198b07075a195c31e867d01022bec21091ad040617fc7cc90311e723692040c0490cae18f433e8033149e2c1c0408b171f3217945768b190f0a15c2040c0490cae18f433f8a4f003e2c1c04086bd0a6d020620583a5003e006c8bf887110b2218c5768405257e03740408ce280df17b42f98b17121e2c62019c65703d218f495881ad00de23c43f5867f0106140c01940a19992481204dc43b12e23b5a04bc0b307e5024e31e801481030a740408b12811f1b54835407580ea2baa040c081140d021623b93af1845020e33985a48103030c00d407f812e01fc0d881bd1a8901fe63781b518bd01ee361841680f3401483987d880ef0fc416d40338cae1ccc01984430a6d01be32b868c80d718f47954065824641ea02cd17b0a5e000200fc01f002900ce20d920f0cae3a9c0928732803f007c3f290e50c7241ec214865703d2424c3f092750cfa265c38286d0803f00cc00f804da26a45ec29885fe806710a4872865703d246b431e87e5061244d2016c6390ab1006e0268119009a1f945648033148a0eb421a887511d2006c55680e10e5e40c43be8429009a18f410c802d1f1e2b4c2e985b30ec23fac3e1402d958a2b240168033148a0eb421a886f10b6006c5568ac708160f0c18f8e1115520c6a016c04d0fca006c5568429009a439432b8ed103d203848189093005a1b9482c903b132e1a1c31e8219226a1f0c2b7877a8067006c5568429009a195c99690ff158e46841d187e5226a45ec92580e10bee4c1c065809d121625dc565401b809a1f9400d8059148a01342f6913480370164522804d15a601944fe801b0caa438c56885c70a82013432a8c45159a18f4202917b0f921f1c56785310e261d840198aca80cb193c0378ac5009a01945618427043101960358ac900ca0132037c06b1592193c0504065a61a26441fa83a300c901ae08c804c80b3013402c811915910166035805915a501ae207804d27d64b0c41483c707ea217c4d3806589aa2b1a02cc04d0fca3e3c56381370ca22b3a02ac67518be06ec68d4003800600fa027c4cf007611f2019c4e50c6e117c34a4001800200ca026c00115a901260008b1a807f0004508403798f606c4695402f8bd6194c286402da1ca49d2014c427219100560008014804f162c490802a8037006c00080151bd6008e0008407002a15d4203863d0fca1f243e387212356037c81d87d88037000400a863d003644d48bd87e50b8217cc2fb852f017a2dbc5b588f316d9006e00080150222006a00fc0010346005200ec001226a005200dc001002a37ac0008015226a17dc89a917b0fca02745688acb0ed21bdc00d845f1599006e7428a311d05004e32881f0801b143c85f400b800200da001c03f0003006c0068003084e0a44201801d001a006c001800100160a44201842704460c1c77b8013252a0bf44aa928e803b07a494780138806088c926894f2529003600680230016004a006c023001a0074009c01305a1003600d8023001a1d6c0098a01003e246c9c183990746009c014802d150100a678080830eae056c8154027805a2cf200fc013081e00a2006c0230036004c013801f001a03049c18399074600b457440298b964674578402781a2007453889f1055a2a12011c01f00262baa00dc0130036008c0058027123600a2013c01b1236008c00580270026048400d8115150d008e00d891b004500961d684088047004c011801b0242016401284b715750096009802300b227ea011c0130242006c011864b00060074538814713e1008e009812100461d6c07c831c80471d6c00d93f300260484206864b118e3b1c05481f68037004c0908059003e012455a40138026013c00d8023123600bc005804d086621dc45286690b82295c32e81e90a8a3da413e84eb09da0a7c0e6926f20a2494437381288047004c027801b004601541d585e100160cbc00f8669161e231c46688cb07963c9447487fd078607a4017865d1ed2138c00f8b0b004a1cbc39c926f15b61df4049830f07b64e52012c6490cc6009202ac02f0c82))) (q (q (ReplayFast.packedGroup 6 0x3cfc85340478976099413b810b01ba011a088c27704f61ae437d81110cf203ca088c6fb002b005429d40e581ca389a023c015008e14f2085c679200a00a2081cc8500fa389206bce8b00fa32c205ccc6d00fa36ca048c7d90052414a026c6b7003f1f94840401d81ae013418a801d06322dec5eb801f16aa4d4c1878b9c803b00543f280150c7a00748bc8014803b00542f5801d017209dc08180b50121040e00a86791b4902e600a85eb017203f605a8dc08173005433c80fa8123365c13b8dc0803b007400f8319062a0eb41d5830f01222cfc5b48b8326a62ed2048c30f017600741d28319075a2e3c18a8b75003e02445a3404d803a16240818175002a1f9431e801d035e007c89a804d1a9a17c40d381ab017203f2081c0d7003e0c6455a404d803a06bc026801481af00741d680150fca369413b80fc803b0054088801c8167307c60a80ab01ad01ce7478cb500fa39d2021c39500e5007600a9135002a000400e810b03561e2c32a869321c60c3c059867320ca414c021401d802a000400e85f30bda0c3c00a831522f61f94081410f816a330475880851d35040e31e866d02060f7c1f28308820718f408187c9226640ec8a5876f0f261f62085c7e5002904268298fa2820f041c65e8ca101363302083c1071cfa01d47404107815202ac7584097812e18ba082c0f51d01040e348868523da010a080cd6326d600d464d40fda2f61f9429880fb816a377a067c0cf18d903e67518e79015632e206bcc7101ae31ba07bc545128d03d604d80771d3503ce7118e3300fa324a078cdb31b5201ec6e040ef997201f474940ed823203ae00a800a807f005401f40e5990e01f470b40e3810a01dc64040af815e01ec04d8e2681bb0f7c82740db9986026c65140d7813631a2069c02b216a1e7c3ce8dcc815b39dc748807d196d024e0568092819f37040548da88193032406740d1a51a3c4a067cc6918e201ec63540cb8fca00a2064c0c91b5a01f46db40c9811202a46d340938a0a13ba047cc8501563852011cd5d0412008c13d82650192032c0498085015638c40478df31c261b6485791d51c66339c71687b51c5637bc356821d0e020afc41887810fdd024e064809318fa320c64883870f2e32046498c8f215e475462b8c8d019e1ed464540cf8db6017c10486ad043a1c04418883d13021e0411f40cb81921b7c0658c8300ee400c64040cb8dbe021405590031c25032664280851c49023e71787971c61008e3708d5d04f609940118c7d207e320401a86b3190a12ec62d86fd0d6a1adc6458c8f0f2e3244649808f0f9a3232047c2090daa015c380883f0aa61d9c847402384ca02ac011903f1be1008e06580ab0dc201fc6ae8209207e385425d8d0f0dfa3b6435a8e1f0f2e38840118ce50f9a0322011c6e11db2387c3cb8e210dfa1ad470d84bb186e0994049807f011e008c067800101f62a9c28285ad1261033e68783bf0f9a387417f86d500ae0b5c38085530ece2e22011c5b10dc21bf43448ed924a2008c00083b90f26190480a40238046429a065c0ab207e388a064cdb91012201c7af883d043a015c72440c5807611ec061c685092101ce0398392817f001423e40bb8846018a018c0311ea5019632e902b01c240c483d806501a502e65fd8f12816f02dc6db8dcd00ee36b205bc0b70106026c6d340b79b6a01ec6d540b18c724492057ce170106384a019c4b1006502ae2538032815312a4019409b894a00ca049c5db0065023e2e780328113128c0194085894200ca041c49f006501f624e803280f7126c0194077893200ca03ac4ab006501ae03a8a4c80af015c04740658b5e04f2027c6b9009d000e035800280c70864001404982320302021c7c902121f0a013c027127100f6387862e807301f401940238a0a3da200bc015226a005405985310046005c24886850d223e0418a8127181a14bc04984070cf216742f287c715363bdc3bd40178046027c20380930166005400e86790f8e19b401181270a5e0c5400b85770071005e2038093002a02cc2978023024e007433686790f8e1f2439080af000214c40218315181a048c01980490aca15bc2f2807709de02dc00b803d00c6019421d4063802a02cc29880b48093101c0498015016614bc0118127003a19b433c87c70f921c840578531006617fc02486f70002018c032cd270366351a024c015016614bc0498407003a19e43e487210cda02fc0118049026a4caa031c0bf00c602dc149809501120082031c09b006501260598065004500e601c80aa808700ec03d403d80c64c8c48081a48047005489a803d00460054059852f01260c5420386790cda1f243e38721181a02c4317856f1f3a3f0c2a7813903b60124000403d80460054059852f01260c542038653003a19e42f685e50f921f1c0008721181a02fc0588083009220ec0b280cf007a0b0c1f48958804700540498407225e005432a8022807b0c5402180a90079008e05c80bb010a1ddc0118015016614c42978093062a101c03b894d0afe030c39087b5181a438c31784ef000e005c0b140c381260054203912281770054059852f01260c5420387270d8a1f24162867100ed02160498015016614c4203852f010a008c0618653018a46ac1a980bb018f0e7401940c580661bf4246816c8187024c00a80b30a5e02e401180770186) (ReplayFast.packedGroup 6 0x1c407180c90b3a01e2038c01f024e040400e80a6808318bc02083eb003e049c08080510165010631780e3186100c60548db0803f03e4080801d11ae42fc7b080410a261a1c0888093003e046c2b1862f07ca0fc40189208803f42bc08080f9217e007446b868701261a14093801e80630b149f7401f8222007c61d8c891c7e02140188e28803f044422e801f190e2fbc0418c8300633d4c3508071023a405480f401f822201d40448c39003e389c08e9015006102f63978e410e8638a40428c888173045c09140b181ae02f2055c0e30245029e05c8e191c7e02ac64440999bb2374403a8c748043047408880a6801b04740398021018a0394081800c8043034c052809900e611ec23c80c30161003604680d3037e029404c8073013e04840278ed7001a09d43d2400d823a01cc04f90c30132023406980a5037e04840278951227611f43428491018a04a4006850113ca008408680e50d8e05243e682f9039e09fa010c021019a04ac18d90530291048609081250a8a14dc280813a829338b471487431c55034e0a480a502964374039814d014a1244069832b077e46aa0a6c0a500e604742a2814d039220720a5c149014a01cc05b4149814a002c37e86e100be01cc13d82791c4e00ac3cf8d94828f1b840114145818a07b478140eb823a008c02f896e815b026c05640b189fe15140e480b08197032c0754091812203aa00cc01901d5050ea0280ea816302c40754141842203aa017c02f01d5012602480ea80f301e4075402d805a03aa09fd10d01d500a601480ea827b2214075413b926203aa09cc81501d504de2fd80ea826b1f64075413389aa03aa098c57501d5027604e80ea825f483407541298cf603aa092d0e101d5048e89a80ea82434024075411f9ff603aa08ec65301d5046e33680ea8233179407541178be603aa08ac5f101d5044e2f580ea822318e4075410b8bee03aa084c7e501d5041632b80ea82071fa407541018a6203aa07cc52f01d503d629580ea81df19fc07540e58cfa03aa071c67901d5037633b80ea81b719cc07540d98ce203aa06bc63d01d5031631d80ea817302e470b80a9190d02e603a809b1901005e00b91ec815b03ac297801d097a031470d87431c39025e32a80ea80b301640754095a2f603aa043c08701d5019e373805d9ea60074033805c811f039404780e31c25023e07280e30156320a03ec01d1b21016e00e809500b5018e1dc800b00c501ee03a80ab1d0501de06d8cbe80e717b4075406380be036437e405f80163c4a02dc0410265015e028800b084e3c4c08487da80a3002c3fd404d8852018a025ce3300f6388a019c55b0065011e06b8e7f011e32fa00fce170d42389a00cc0190cf2007a01ec097007900fe042808300ee31946c388111afd00d636e802380161bf200fce711d4a01ec7454019803203d408280831cd1006673e8eb100f63a5a005c01f0d721bec0058f4704ce098c0814015817236a2005c00b0d76007c6b180150d721ad435b86fb0d0a006472c8e711d52380401a90a9106220f40118491201632c468a904100ae1f346f04023802a007c35a80191cb21adc75486bb1ac61ae47388035215220c441e86fb004609e408b40198016007c00a86bb0d721adc37d801920a61f34167803f0096011c088404b9c12393c72982790099011e023804b04f203e4056883106d61b64957404b8f3238ea023ce3904f201ca01fc01920a60b3c00587cd0d76007c6b180150d721adc37d86850d4612448538f53215a04042c4804b022600fc41f88411ebe230c10f80471cba354472f86d90e9e0db43c3403f847208f436c8e5f06d2355a00cc6bb003e358c00a86b90d6e1bec34286a30032124480590ad020200fc028805b00ae344468b941119e5016e6fc8e0318fe02ac6ff900501dd015e02b8cb31cb641040558eab200a3a82028cdfb1ce6015c689403f907e3d7c10f803f107e3d7c10f80471cba37e464a8e5b1a223544055870105ae016c72b90051cbd011e19c8dc680331aec6b180150d721adc37d8019107e3d7c07c82790216385200cc0150d721bec08b82790032011c06e4019803231fa023c04700be3294746805120821b5411f80ad213a0d9408a8d5480bf011c02f88cf20663f4c1b280ad251a16ac630807d1aa5045e7048e151bea389403b805f119e40cc71a8fd31a9e0d9471d81158b564a32089cdf91c0603be3cc8e04807f4c2c727400b803e002c00e8e3c8017007c35c86fb001600fc1338f4701dd040e0818e1481df03bc73c403f803e005437d803e822337d400c827918fd042e01a8e09215238e207ccd63020201cc85480dd9c9e394c026c07d192900fe35d8d630d721adc34286a31cf2381c7578035043e20c441e8091007e414c16790cd1d26124480280f8807f021c0708ead021a015c68c401f8d6e1ad4026801f007d035e06b8085015639aa06bccab00ee328a047c07d1d31013608986fb0d6a013429d4047808e39b464d80851cc5011e02380ab00fa3a1a023cca500ee32b2011c0d71ce100666fd807d1bf90056132827704f61aec35c86b50d6e1bec3518d5d002a385471c808f1c6a37d4642810311ea353c71b8e150412401471d874f0db2131c00c87150331005600a86bb0df609dc0118d84802b1bec02386790029011e37d86b70d6a04440239053200a)) (q (ReplayFast.packedGroup 6 0x3982006c04918f5002e00d800b084e003401e8032801b007c006400b803e002c006c00d0049002e00d800b0ca23b2c00983c907ee0e8c4168ad701762b62012c0ed1499007e0f7801b004a00a4005802b016a01fc027801e8057011c01f402581da009400d8427007e194401b8041005e2c24015872f0ef22be47c6882b11d200c2020c0b500fe010c6e6403f807e06bc2e981750096006c0ba800b035e07bc6a680411a19012e00d800b03de012c020804f9a02038c67f404b9a8a038c6a140258036002c32880248057006c00586510056442a024cc6d01c631ba011c0b51bbe02d46e680e301f9006e02481ef0036012c570802900460424686404b880e04c2024c0ed0092011c084802080932c9c0248515161501260068a52808f044c0914045821200b2013c0e31a49007608480c50042005e07a801c800b005c0024015804e0012004c0090029010e04b80508083002410240398072001201fc009009100f61e88004805b025c01640138026001201dc097023d008e0738004801703a4002c0ed0012281400480230246046408a810900160012011ca0d001a154401d8023000200242ee8023141202540848123186602c409c808108c2134c26884b9022631ec6ef8dbd141e014c90a88071f52054c30c89fa807700ec00d8429027900ee0118001053a0eb42158009021201340b3881f0069008e0118122806b002407090311a5e34c488f8f392049008e0118034806f044c04b80b500a200dc6ef4023812e109c09b80cb012a03d40118051200a004201ac009006a0504215831b0212364201bc0e31b8100d601a8097066100d60048a0480573c94471803116162b6c39c802a8063109c0188033827a006a018c93d0e5e0424043402b81ae3c94471893d003604247f5941680070d4c00140298012043200bc0090a8a04640d7803900fe02d400b80eb1975009e1d6843510ea21cc44988230ffa177401c80b5038e00cc3d840238a02036c08d8007179a01bc3174021803e1bc407d401f803e377a00cc0371a99005601d9364800b01e407e80070bfe0044002811b01c630c45e68536802302dc07880e300d1003e0a78a42801b048c003c109000d002e084801e800f001c006810b0022042c00f4007800e042c1bd4007800e042c0a3800b00be003408b800f003e038c00c400f800a003c00a4007801a042c01080e3004600c4085800680470084071800d021600460088c7a8043042c07e400d83a20032008cddf011236f2006c10b013e01cc7c0800d01c60044078805f00334aec03980d501810046039810b013e003407181d9022e406c0508d431f02013c95d80c11b86004401587cd08de3712008c59312cd00360528dcb0022003401080230032045c08d8029099a009c9464029801a017c7c08068804f113489391670289006601080c50031008e01480108043372c04f85368023027c008800d80e6003409f84811111004605280210772010c01080a500c600441dc81df016e3fcc3d2402180224aec060808d014a025c0728111018a254401080d1072a02da010c13510fe009a008c0a502864aec0608011014a007c08b8023251a0082011c0a51b96007c08d81170d2601a482984cc80431334034401f80be00d409a401d812e03ba00ac015028e033a00cc09701c9005e08c8020802300ac1258d4c801f001402d847c8013001404a400780e6045c0978f550d0a02fa002c00f003e03e4080801d000a00fc2408587008e01b425e800d002e04640088e40800b007c080801d025a001400380c701c603ca003c00f003e03e4080801d008e01b4458868f131e0102002c0190202007400286850d721afc023805701c600f2002c019003e0074096800f01f20404022847b000e00240028c0d0046010402580548047263c4b991950d1e01640718023007b00f47254059a7c23b6402b405581f20154007811101720694082810901c9015e04c80bd021d012e088811b1f750066080803500ba007c00e812d01f2040402582f905023d8400c404b80ba007c00e812d01f2040482980191ec211eca01800500ae022a00cc101003a028a007c00f003200fe03e80e3020203e400e8d81007e00746c24019803e00742c384bb0259003e00781091bbd003e08080f9001e11dc00e80190212005c023804a80330064080801d00b20174025405982020074071805d015d0066080801d003200f43a180e31c3a026c72040198202007472580e30032041c0568e40807b391c3a18e4c801f1a1c3428097001e02ac04887e107be035c06f401180fe0162007c00f01c60042007c00f01b6004602e8070801f0074080905300ce03fc07c800f1ed602440088427012e1a2400f807500e204b403083ed07c60fc401e859f0a9d01d67a3907305f60fc480a4067820200d443f807101c6019c034407180ce040401a80b680cf040404e405d803e04040334057820a0a0414382551e89011e00f810100b9010608e80f6803f0404020811b003e049c08e8057214e036402340578082036408d80568083010406d80dd003e049c0808071028e011a038c0db01ba015e00f8127020201dc03d8eb3015239fa020c1010082024c347812301c6008c00f8127020200c66ef803118f50106020810100e2038c02b40718202008c00e86e1003e049c0474041808218ac00f81270202) (ReplayFast.packedGroup 3 0x918007003a00040768109000600b40058429035e01fc01c8043000a002405a8cbb195e038c66140098852010c004927d0022242c1ca926e800b0014001400b80162ad40018045007201fc1d68023001a09ec13c8d7c8007002c0078003009a2ad2001c00f009a002c007840501ae06bc55e80150212048c099803b0006044c0d34003875a36940018018801f002c0d78013157a17740b38ab1001e348c0138d2a802707a400980d702120192009c1090016004c55a80170756013457540178016004c35e8ab5035e013403581670069004e06b8013002e0052009c00b157a0eb40d7804d2062008407a902b1e72))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30131 : (runProg 6 (evenMask 217) (s30131,get4 s30131 0) p30131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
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
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h40 h56 h60 h64 h78 h80 h84 h103 h120 h124 h126 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s30131 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z772 u80 80),(R (R Z4755 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6229 u64 64),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2293 u124 124),(R Z7607 u40 40),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R Z164 u20 20),Z3639,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1038 84),Z4979,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1765,(R Z6819 u24 24),Z1765,Z1765⟩,⟨(R u49 Z2490 49),Z7754,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨Z1198,(R (R Z5131 u14 14) u78 78),Z1198,Z1198⟩,⟨Z1951,(R (R Z7075 u16 16) u80 80),Z1951,Z1951⟩,(R u49 Z2682 49)⟩,⟨⟨Z531,(R (R Z4168 u14 14) u78 78),Z531,Z531⟩,⟨Z1400,Z5509,Z1400,Z1400⟩,⟨Z2185,(R (R (R Z7425 u16 16) u24 24) u80 80),Z2185,Z2185⟩,(R u60 Z3003 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3424,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z908,Z4802,Z908,Z908⟩,⟨(R u93 Z1591 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2317 109),(R Z7650 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z185,Z3683,Z185,Z185⟩,⟨Z1102,(R Z5029 u103 103),Z1102,Z1102⟩,⟨Z1827,Z6843,Z1827,Z1827⟩,⟨(R u113 Z2521 113),(R Z7799 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z382,Z4028,Z382,Z382⟩,⟨(R u93 Z1281 93),(R (R Z5159 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1996,(R (R Z7191 u16 16) u80 80),Z1996,Z1996⟩,(R u126 Z2769 126)⟩,⟨⟨Z557,Z4314,Z557,Z557⟩,⟨Z1419,Z5552,Z1419,Z1419⟩,⟨Z2219,(R (R Z7441 u16 16) u80 80),Z2219,Z2219⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z962,(R Z4876 u103 103),Z962,Z962⟩,⟨Z1654,(R Z6538 u40 40),Z1654,Z1654⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7668 u24 24),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z260,Z3739,Z260,Z260⟩,⟨Z1140,(R (R Z5068 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1853,Z6869,Z1853,Z1853⟩,(R u113 Z2555 113)⟩,⟨⟨Z455,(R (R Z4130 u14 14) u78 78),Z455,Z455⟩,⟨Z1329,(R Z5239 u103 103),Z1329,Z1329⟩,⟨(R u45 Z2084 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z585,(R Z4438 u103 103),Z585,Z585⟩,⟨(R u84 Z1456 84),Z5653,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2242,(R (R (R Z7462 u16 16) u40 40) u80 80),Z2242,Z2242⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1021 84),Z4925,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1730,(R Z6771 u40 40),Z1730,Z1730⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7711 u40 40) u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R Z299 u78 78),Z3823,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1173 u24 24),(R (R (R Z5107 u14 14) u78 78) u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1870,(R (R Z6944 u16 16) u80 80),Z1870,Z1870⟩,(R u113 Z2604 113)⟩,⟨⟨Z505,(R (R Z4148 u14 14) u78 78),Z505,Z505⟩,⟨Z1358,Z5298,Z1358,Z1358⟩,⟨Z2159,(R (R Z7402 u16 16) u80 80),Z2159,Z2159⟩,Z2946⟩,⟨⟨Z615,Z4564,Z615,Z615⟩,⟨(R u93 Z1485 93),Z5796,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2261 60),(R (R Z7481 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4759 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,(R (R Z6294 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u45 Z2299 45),(R (R Z7635 u24 24) u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u84 Z173 84),Z3645,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1042,Z4985,Z1042,Z1042⟩,⟨Z1799,(R Z6823 u24 24),Z1799,Z1799⟩,⟨(R u113 Z2508 113),(R Z7770 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3868,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1229,(R (R Z5139 u14 14) u78 78),Z1229,Z1229⟩,⟨Z1960,(R (R Z7079 u16 16) u80 80),Z1960,Z1960⟩,(R u113 Z2714 113)⟩,⟨⟨Z541,(R (R Z4172 u14 14) u78 78),Z541,Z541⟩,⟨Z1404,Z5514,Z1404,Z1404⟩,⟨Z2189,(R (R (R Z7429 u16 16) u24 24) u80 80),Z2189,Z2189⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z923 84),Z4815,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z6341 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2322 109),(R Z7654 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3708,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1117 u24 24),Z5037,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1834,Z6850,Z1834,Z1834⟩,⟨(R u49 Z2526 49),(R Z7809 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z395,Z4062,Z395,Z395⟩,⟨(R u93 Z1293 93),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2002 u40 40),(R (R Z7200 u16 16) u80 80),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z2779⟩,⟨⟨Z562,(R Z4338 u103 103),Z562,Z562⟩,⟨(R u60 Z1426 60),Z5567,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2224,(R (R (R Z7445 u16 16) u40 40) u80 80),Z2224,Z2224⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨Z87,Z3531,Z87,Z87⟩,⟨(R u84 Z970 84),(R (R Z4908 u14 14) u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1658 u80 80),Z6574,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u45 Z2384 45),(R Z7678 u24 24),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z276,Z3759,Z276,Z276⟩,⟨Z1145,(R (R Z5091 u14 14) u78 78),Z1145,Z1145⟩,⟨Z1857,Z6907,Z1857,Z1857⟩,Z2575⟩,⟨⟨Z469,(R (R Z4135 u14 14) u78 78),Z469,Z469⟩,⟨Z1337,Z5249,Z1337,Z1337⟩,⟨(R u109 Z2116 109),(R (R Z7304 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩,⟨⟨Z593,Z4470,Z593,Z593⟩,⟨(R u29 Z1470 29),Z5675,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2246,(R (R (R Z7466 u16 16) u40 40) u80 80),Z2246,Z2246⟩,(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1026 84),(R Z4929 u103 103),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1737,(R (R Z6783 u16 16) u80 80),Z1737,Z1737⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z7736,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z309,Z3829,Z309,Z309⟩,⟨Z1179,(R (R Z5115 u14 14) u78 78),Z1179,Z1179⟩,⟨(R u45 Z1885 45),(R (R Z6981 u24 24) u64 64),(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R u113 Z2614 113)⟩,⟨⟨Z509,(R (R Z4154 u14 14) u78 78),Z509,Z509⟩,⟨Z1368,Z5432,Z1368,Z1368⟩,⟨Z2170,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2170,Z2170⟩,(R u60 Z2962 60)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4652,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1490 93),Z5838,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2272,(R (R Z7486 u16 16) u80 80),Z2272,Z2272⟩,(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4763 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2304 45),(R (R Z7642 u24 24) u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3654,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1070 93),Z5003,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1814 u103 103),(R Z6827 u24 24),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2512 113),(R Z7774 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3978 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1235,(R (R Z5143 u14 14) u78 78),Z1235,Z1235⟩,⟨Z1967,(R Z7120 u40 40),Z1967,Z1967⟩,(R Z2731 u125 125)⟩,⟨⟨Z545,Z4202,Z545,Z545⟩,⟨Z1409,Z5523,Z1409,Z1409⟩,⟨Z2204,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z2204,Z2204⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,(R Z4841 u103 103),Z927,Z927⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2329,(R Z7658 u24 24),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1124,(R (R Z5060 u14 14) u78 78),Z1124,Z1124⟩,⟨(R Z1844 u40 40),(R Z6858 u40 40),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2531 49),Z7818,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z404 u80 80),Z4079,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1309,Z5210,Z1309,Z1309⟩,⟨Z2074,(R Z7247 u64 64),Z2074,Z2074⟩,(R u56 Z2790 56)⟩,⟨⟨Z567,Z4374,Z567,Z567⟩,⟨(R u84 Z1441 84),Z5593,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2232,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2232,Z2232⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z980,(R (R Z4912 u14 14) u78 78),Z980,Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6651 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2397 45),(R Z7696 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z286,Z3763,Z286,Z286⟩,⟨Z1160,(R (R Z5095 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1861,(R (R (R Z6934 u16 16) u24 24) u80 80),Z1861,Z1861⟩,(R u49 Z2579 49)⟩,⟨⟨Z479,(R (R Z4140 u14 14) u78 78),Z479,Z479⟩,⟨Z1348,(R Z5260 u103 103),Z1348,Z1348⟩,⟨Z2136,(R Z7345 u40 40),Z2136,Z2136⟩,Z2916⟩,⟨⟨Z600,(R Z4522 u103 103),Z600,Z600⟩,⟨(R u29 Z1474 29),Z5718,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2251,(R (R Z7470 u16 16) u80 80),Z2251,Z2251⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1030 84),Z4953,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1753,(R (R Z6787 u16 16) u80 80),Z1753,Z1753⟩,⟨Z2469,(R Z7743 u40 40),Z2469,Z2469⟩⟩,⟨⟨Z318,Z3841,Z318,Z318⟩,⟨Z1186,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1186,Z1186⟩,⟨Z1924,(R (R Z7053 u16 16) u80 80),Z1924,Z1924⟩,Z2628⟩,⟨⟨Z513,(R (R (R Z4159 u14 14) u78 78) u103 103),Z513,Z513⟩,⟨Z1382,Z5437,Z1382,Z1382⟩,⟨Z2175,(R (R Z7414 u16 16) u80 80),Z2175,Z2175⟩,Z2982⟩,⟨⟨(R Z745 u16 16),Z4738,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5983 u24 24),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2279,(R Z7568 u24 24),Z2279,Z2279⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3397,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z904 u20 20),(R Z4776 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1581 93),(R (R (R Z6317 u16 16) u40 40) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2312 45),(R Z7646 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3674,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1083 93),Z5014,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1820,Z6839,Z1820,Z1820⟩,⟨(R u113 Z2516 113),(R Z7781 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3992,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u84 Z1244 84),(R (R Z5151 u14 14) u78 78),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1973,(R (R Z7151 u40 40) u64 64),Z1973,Z1973⟩,(R u56 Z2746 56)⟩,⟨⟨Z550,Z4216,Z550,Z550⟩,⟨Z1413,(R Z5534 u103 103),Z1413,Z1413⟩,⟨Z2212,(R (R Z7437 u16 16) u80 80),Z2212,Z2212⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z957 u20 20),(R Z4851 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1641,(R Z6466 u24 24),Z1641,Z1641⟩,⟨(R u109 Z2356 109),(R (R Z7664 u24 24) u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z250,Z3733,Z250,Z250⟩,⟨Z1133,(R (R Z5064 u14 14) u78 78),Z1133,Z1133⟩,⟨Z1849,(R (R Z6862 u40 40) u64 64),Z1849,Z1849⟩,(R u113 Z2551 113)⟩,⟨⟨(R u65 Z441 65),Z4104,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1322,Z5229,Z1322,Z1322⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z7294 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u56 Z2797 56)⟩,⟨⟨Z574,(R Z4392 u103 103),Z574,Z574⟩,⟨(R u84 Z1447 84),Z5620,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2238,(R (R Z7458 u16 16) u80 80),Z2238,Z2238⟩,(R u126 Z3197 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3564,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1017 84),(R (R Z4916 u14 14) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6733 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7707 u40 40),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R Z295 u78 78),Z3774,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1169 u24 24),(R (R Z5103 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1865,(R (R (R Z6938 u16 16) u40 40) u80 80),Z1865,Z1865⟩,(R u49 Z2590 49)⟩,⟨⟨Z495,(R (R Z4144 u14 14) u78 78),Z495,Z495⟩,⟨Z1354,Z5280,Z1354,Z1354⟩,⟨Z2154,(R Z7382 u64 64),Z2154,Z2154⟩,(R u113 Z2933 113)⟩,⟨⟨Z611,Z4531,Z611,Z611⟩,⟨(R u29 Z1478 29),(R Z5727 u103 103),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2255,(R (R Z7475 u16 16) u80 80),Z2255,Z2255⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨Z146,Z3619,Z146,Z146⟩,⟨(R u84 Z1034 84),Z4967,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1760,(R (R Z6791 u16 16) u80 80),Z1760,Z1760⟩,⟨Z2478,(R (R Z7747 u40 40) u64 64),Z2478,Z2478⟩⟩,⟨⟨Z328,Z3856,Z328,Z328⟩,⟨Z1193,(R (R Z5127 u14 14) u78 78),Z1193,Z1193⟩,⟨(R Z1945 u40 40),(R (R Z7071 u16 16) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u84 Z2664 84)⟩,⟨⟨Z524,(R (R Z4164 u14 14) u78 78),Z524,Z524⟩,⟨Z1389,(R Z5456 u103 103),Z1389,Z1389⟩,⟨Z2180,(R (R Z7421 u16 16) u80 80),Z2180,Z2180⟩,Z2992⟩,⟨⟨Z750,Z4745,Z750,Z750⟩,⟨(R u29 Z1502 29),Z6006,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2289 u124 124),(R Z7580 u40 40),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3339,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z773 u80 80),(R (R Z4756 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1531 93),(R Z6231 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2294 u124 124),(R Z7609 u40 40),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R Z165 u20 20),Z3641,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1039 84),Z4980,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1770,(R Z6820 u24 24),Z1770,Z1770⟩,⟨(R u49 Z2505 49),(R Z7758 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z340,Z3863,Z340,Z340⟩,⟨Z1199,(R (R Z5132 u14 14) u78 78),Z1199,Z1199⟩,⟨Z1953,(R (R Z7076 u16 16) u80 80),Z1953,Z1953⟩,(R u49 Z2688 49)⟩,⟨⟨Z533,(R (R Z4169 u14 14) u78 78),Z533,Z533⟩,⟨Z1401,Z5510,Z1401,Z1401⟩,⟨Z2186,(R (R (R (R Z7426 u16 16) u24 24) u40 40) u80 80),Z2186,Z2186⟩,(R u60 Z3007 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z920 84),(R Z4805 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z6330 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2318 109),(R (R Z7651 u24 24) u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3684,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1105,(R Z5030 u103 103),Z1105,Z1105⟩,⟨Z1828,(R Z6847 u64 64),Z1828,Z1828⟩,⟨Z2522,(R (R Z7802 u40 40) u64 64),Z2522,Z2522⟩⟩,⟨⟨Z386,(R (R Z4050 u14 14) u78 78),Z386,Z386⟩,⟨(R u93 Z1286 93),(R (R Z5160 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1998 u40 40),(R (R (R Z7194 u16 16) u40 40) u80 80),(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z2770⟩,⟨⟨Z559,Z4318,Z559,Z559⟩,⟨(R u60 Z1420 60),Z5554,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2220,(R (R Z7442 u16 16) u80 80),Z2220,Z2220⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z967 84),(R (R Z4904 u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1655 u80 80),Z6542,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7669 u24 24),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z263,Z3741,Z263,Z263⟩,⟨Z1142,(R (R Z5088 u14 14) u78 78),Z1142,Z1142⟩,⟨Z1854,(R Z6873 u64 64),Z1854,Z1854⟩,(R u113 Z2556 113)⟩,⟨⟨Z459,(R (R Z4131 u14 14) u78 78),Z459,Z459⟩,⟨Z1330,Z5240,Z1330,Z1330⟩,⟨(R u45 Z2090 45),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u56 Z2841 56)⟩,⟨⟨(R Z588 u16 16),Z4442,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1462 u124 124),(R Z5655 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2243,(R (R (R Z7463 u16 16) u40 40) u80 80),Z2243,Z2243⟩,(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1022 84),Z4926,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1734,(R (R Z6779 u16 16) u80 80),Z1734,Z1734⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7733 u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z300,Z3826,Z300,Z300⟩,⟨Z1175,(R (R Z5108 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1871,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1871,Z1871⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z506 u78 78),(R (R Z4150 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1359,Z5419,Z1359,Z1359⟩,⟨Z2164,(R (R (R Z7403 u16 16) u40 40) u80 80),Z2164,Z2164⟩,(R u60 Z2949 60)⟩,⟨⟨(R Z616 u80 80),Z4568,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1486 93),Z5802,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2262 60),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2300 45),(R Z7637 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z174,Z3649,Z174,Z174⟩,⟨(R u29 Z1044 29),Z4986,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1800,(R Z6824 u24 24),Z1800,Z1800⟩,⟨(R u113 Z2509 113),(R Z7771 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3875,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1230,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1230,Z1230⟩,⟨Z1961,(R (R Z7080 u16 16) u80 80),Z1961,Z1961⟩,(R u113 Z2719 113)⟩,⟨⟨Z542,Z4194,Z542,Z542⟩,⟨Z1406,Z5515,Z1406,Z1406⟩,⟨Z2197,(R (R (R Z7430 u16 16) u24 24) u80 80),Z2197,Z2197⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z924 84),Z4816,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1606,(R (R Z6342 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u109 Z2324 109),(R Z7655 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1118 u24 24),Z5042,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1838,(R Z6855 u64 64),Z1838,Z1838⟩,⟨(R u49 Z2528 49),(R Z7813 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z398,Z4070,Z398,Z398⟩,⟨(R u93 Z1299 93),(R (R Z5172 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2067,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2067,Z2067⟩,(R u126 Z2780 126)⟩,⟨⟨Z563,(R Z4340 u103 103),Z563,Z563⟩,⟨(R u60 Z1429 60),Z5572,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2225,(R (R Z7446 u16 16) u80 80),Z2225,Z2225⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨Z88,Z3533,Z88,Z88⟩,⟨(R u84 Z971 84),(R (R Z4909 u14 14) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1659,Z6578,Z1659,Z1659⟩,⟨(R u45 Z2386 45),(R (R Z7681 u24 24) u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z277,Z3760,Z277,Z277⟩,⟨Z1146,(R (R Z5092 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1858,(R Z6916 u64 64),Z1858,Z1858⟩,(R u49 Z2576 49)⟩,⟨⟨Z473,(R (R Z4136 u14 14) u78 78),Z473,Z473⟩,⟨Z1341,Z5253,Z1341,Z1341⟩,⟨(R u109 Z2121 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩,⟨⟨Z594,Z4471,Z594,Z594⟩,⟨(R u29 Z1471 29),(R Z5682 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2248 60),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1027 84),Z4930,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1749,(R (R Z6784 u16 16) u80 80),Z1749,Z1749⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z7740 u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z310,Z3830,Z310,Z310⟩,⟨Z1180,(R (R Z5116 u14 14) u78 78),Z1180,Z1180⟩,⟨(R u109 Z1905 109),(R Z7000 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2615 113)⟩,⟨⟨(R Z510 u78 78),(R (R Z4155 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1369,Z5433,Z1369,Z1369⟩,⟨Z2171,(R (R (R Z7411 u16 16) u24 24) u80 80),Z2171,Z2171⟩,(R Z2971 u62 62)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4733 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2273,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2273,Z2273⟩,(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3392,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4772,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),(R (R Z6307 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2306 45),(R Z7643 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z178,Z3656,Z178,Z178⟩,⟨(R u93 Z1076 93),(R Z5004 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,(R (R Z6828 u24 24) u64 64),Z1815,Z1815⟩,⟨(R u113 Z2513 113),(R (R Z7775 u40 40) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z353,(R (R Z3979 u14 14) u78 78),Z353,Z353⟩,⟨(R u84 Z1238 84),(R (R Z5148 u14 14) u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1969,(R Z7129 u40 40),Z1969,Z1969⟩,Z2734⟩,⟨⟨Z546,Z4208,Z546,Z546⟩,⟨Z1410,(R Z5524 u103 103),Z1410,Z1410⟩,⟨Z2209,(R (R Z7434 u16 16) u80 80),Z2209,Z2209⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z928,Z4842,Z928,Z928⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z6347 u16 16) u64 64) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2330 45),(R (R Z7659 u24 24) u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3721,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1125,(R (R Z5061 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1845,(R Z6859 u40 40),Z1845,Z1845⟩,⟨(R u49 Z2532 49),(R Z7822 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4092 u103 103),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1315,Z5211,Z1315,Z1315⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7277 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u56 Z2791 56)⟩,⟨⟨Z568,Z4377,Z568,Z568⟩,⟨Z1442,Z5598,Z1442,Z1442⟩,⟨Z2235,(R (R (R Z7453 u16 16) u40 40) u80 80),Z2235,Z2235⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3542,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z982,(R (R (R Z4913 u14 14) u78 78) u103 103),Z982,Z982⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6671 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2409 109),(R Z7697 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z289,Z3764,Z289,Z289⟩,⟨Z1161,(R (R Z5096 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1862,(R (R Z6935 u16 16) u80 80),Z1862,Z1862⟩,(R u49 Z2587 49)⟩,⟨⟨Z483,(R (R Z4141 u14 14) u78 78),Z483,Z483⟩,⟨Z1349,Z5261,Z1349,Z1349⟩,⟨Z2145,(R Z7354 u40 40),Z2145,Z2145⟩,(R u113 Z2921 113)⟩,⟨⟨Z601,(R Z4523 u103 103),Z601,Z601⟩,⟨(R u29 Z1475 29),Z5720,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 Z2252 60),(R (R Z7471 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R u127 Z3245 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1031 84),Z4954,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1755,(R (R Z6788 u16 16) u80 80),Z1755,Z1755⟩,⟨Z2472,(R Z7744 u40 40),Z2472,Z2472⟩⟩,⟨⟨Z319,Z3847,Z319,Z319⟩,⟨Z1187,(R (R Z5120 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1931,(R Z7060 u40 40),Z1931,Z1931⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨Z518,(R (R (R Z4160 u14 14) u78 78) u103 103),Z518,Z518⟩,⟨Z1383,Z5438,Z1383,Z1383⟩,⟨Z2176,(R (R (R Z7415 u16 16) u40 40) u80 80),Z2176,Z2176⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z746 u16 16),Z4740,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5990,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2281,(R Z7569 u24 24),Z2281,Z2281⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3399,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z905 u20 20),Z4799,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1582 93),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2313 109),(R Z7647 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z182,Z3677,Z182,Z182⟩,⟨Z1091,Z5015,Z1091,Z1091⟩,⟨Z1821,(R Z6840 u40 40),Z1821,Z1821⟩,⟨(R u113 Z2517 113),Z7782,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3996,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1251 u120 120),(R (R Z5152 u14 14) u78 78),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1974,(R (R Z7173 u16 16) u80 80),Z1974,Z1974⟩,(R u56 Z2750 56)⟩,⟨⟨Z551,(R Z4224 u103 103),Z551,Z551⟩,⟨Z1414,Z5535,Z1414,Z1414⟩,⟨Z2214,(R (R Z7438 u16 16) u80 80),Z2214,Z2214⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z958 u20 20),Z4852,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1647,(R Z6470 u24 24),Z1647,Z1647⟩,⟨(R u109 Z2357 109),(R (R Z7665 u24 24) u40 40),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z251,Z3735,Z251,Z251⟩,⟨Z1134,(R (R (R Z5065 u14 14) u78 78) u103 103),Z1134,Z1134⟩,⟨Z1850,Z6863,Z1850,Z1850⟩,(R u113 Z2552 113)⟩,⟨⟨(R u65 Z446 65),(R (R Z4122 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,Z5230,Z1323,Z1323⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z7295 u16 16) u24 24) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R Z2813 u63 63)⟩,⟨⟨Z579,Z4402,Z579,Z579⟩,⟨(R u84 Z1450 84),(R Z5626 u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2239,(R (R Z7459 u16 16) u80 80),Z2239,Z2239⟩,(R u126 Z3198 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1018 84),Z4922,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6736 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2421 109),(R Z7708 u40 40),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z296,Z3811,Z296,Z296⟩,⟨(R Z1170 u24 24),(R (R Z5104 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1866,(R (R Z6939 u16 16) u80 80),Z1866,Z1866⟩,(R u49 Z2591 49)⟩,⟨⟨Z499,(R (R Z4145 u14 14) u78 78),Z499,Z499⟩,⟨Z1355,(R Z5286 u103 103),Z1355,Z1355⟩,⟨Z2156,(R (R Z7398 u16 16) u80 80),Z2156,Z2156⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z612 u80 80),Z4536,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1481 29),Z5769,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u60 Z2256 60),(R (R Z7476 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨Z152,Z3620,Z152,Z152⟩,⟨(R u84 Z1035 84),Z4970,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1761,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1761,Z1761⟩,⟨(R Z2483 u80 80),Z7748,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z329,Z3858,Z329,Z329⟩,⟨Z1195,(R (R Z5128 u14 14) u78 78),Z1195,Z1195⟩,⟨(R Z1947 u40 40),(R (R Z7072 u16 16) u80 80),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u84 Z2670 84)⟩,⟨⟨Z525,(R (R Z4165 u14 14) u78 78),Z525,Z525⟩,⟨Z1394,Z5458,Z1394,Z1394⟩,⟨Z2182,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2182,Z2182⟩,(R Z2996 u124 124)⟩,⟨⟨Z767,(R (R Z4751 u14 14) u78 78),Z767,Z767⟩,⟨(R u29 Z1505 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2290,(R Z7589 u40 40),Z2290,Z2290⟩,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3341,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z774 u80 80),(R (R Z4757 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z6234 u16 16) u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2297 45),(R Z7610 u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3642,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1040 84),Z4982,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1788,(R (R Z6821 u24 24) u40 40),Z1788,Z1788⟩,⟨(R u113 Z2506 113),(R Z7767 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z343,Z3864,Z343,Z343⟩,⟨Z1200,(R (R Z5133 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1954,(R (R Z7077 u16 16) u80 80),Z1954,Z1954⟩,(R u113 Z2708 113)⟩,⟨⟨Z536,(R (R Z4170 u14 14) u78 78),Z536,Z536⟩,⟨Z1402,Z5512,Z1402,Z1402⟩,⟨Z2187,(R (R (R Z7427 u16 16) u24 24) u80 80),Z2187,Z2187⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z921 84),Z4813,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1593 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2319 109),(R (R Z7652 u24 24) u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3686,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1114,(R Z5031 u103 103),Z1114,Z1114⟩,⟨Z1832,(R Z6848 u40 40),Z1832,Z1832⟩,⟨(R u49 Z2524 49),(R Z7803 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z389,(R (R Z4051 u14 14) u78 78),Z389,Z389⟩,⟨(R u93 Z1287 93),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1999 u40 40),(R (R Z7195 u16 16) u80 80),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u126 Z2777 126)⟩,⟨⟨Z560,Z4326,Z560,Z560⟩,⟨(R u60 Z1423 60),(R Z5560 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2222,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2222,Z2222⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z968 84),(R (R Z4906 u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1656 u80 80),Z6546,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2382,(R (R Z7672 u24 24) u64 64),Z2382,Z2382⟩⟩,⟨⟨Z266,Z3756,Z266,Z266⟩,⟨Z1143,(R (R Z5089 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1855,(R (R Z6886 u16 16) u80 80),Z1855,Z1855⟩,(R u113 Z2557 113)⟩,⟨⟨Z462,(R (R Z4132 u14 14) u78 78),Z462,Z462⟩,⟨Z1335,Z5241,Z1335,Z1335⟩,⟨(R u109 Z2110 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,⟨⟨(R Z590 u16 16),Z4446,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1468 29),Z5657,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2244,(R (R (R Z7464 u16 16) u40 40) u80 80),Z2244,Z2244⟩,(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1024 84),Z4927,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1735,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1735,Z1735⟩,⟨(R (R Z2458 u16 16) u64 64),Z7734,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z302,Z3827,Z302,Z302⟩,⟨Z1177,(R (R Z5109 u14 14) u78 78),Z1177,Z1177⟩,⟨(R u45 Z1873 45),(R Z6972 u24 24),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2612 113)⟩,⟨⟨(R Z507 u78 78),(R (R Z4151 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1360,Z5420,Z1360,Z1360⟩,⟨Z2165,(R (R Z7404 u16 16) u80 80),Z2165,Z2165⟩,(R u60 Z2950 60)⟩,⟨⟨(R Z617 u80 80),(R Z4628 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5818 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2269,(R (R Z7484 u16 16) u80 80),Z2269,Z2269⟩,(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4761 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2301 45),(R Z7638 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3651,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u29 Z1051 29),Z4991,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1812 u103 103),(R Z6825 u24 24),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2510 113),(R Z7772 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3881,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u84 Z1232 84),(R (R Z5141 u14 14) u78 78),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1962,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1962,Z1962⟩,(R u113 Z2720 113)⟩,⟨⟨Z543,Z4196,Z543,Z543⟩,⟨Z1407,Z5516,Z1407,Z1407⟩,⟨Z2198,(R (R (R Z7431 u16 16) u24 24) u80 80),Z2198,Z2198⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z925 84),Z4831,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6343 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2326 109),(R Z7656 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3716,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1119 u24 24),(R (R Z5058 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1839 u40 40),(R Z6856 u40 40),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2529 49),(R (R Z7814 u40 40) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z400 u80 80),Z4074,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1304,(R (R Z5173 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2069,(R Z7214 u64 64),Z2069,Z2069⟩,(R Z2783 u120 120)⟩,⟨⟨Z564,Z4346,Z564,Z564⟩,⟨(R u60 Z1432 60),Z5587,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2229,(R (R Z7447 u16 16) u80 80),Z2229,Z2229⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3534,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z972 84),(R (R Z4910 u14 14) u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6599 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2393 45),(R (R Z7684 u24 24) u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z283,Z3761,Z283,Z283⟩,⟨Z1147,(R (R Z5093 u14 14) u78 78),Z1147,Z1147⟩,⟨Z1859,(R (R Z6932 u16 16) u80 80),Z1859,Z1859⟩,(R u49 Z2577 49)⟩,⟨⟨Z474,(R (R Z4138 u14 14) u78 78),Z474,Z474⟩,⟨Z1342,Z5258,Z1342,Z1342⟩,⟨(R u109 Z2122 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩,⟨⟨Z595,Z4515,Z595,Z595⟩,⟨(R u29 Z1472 29),Z5693,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2249,(R (R Z7468 u16 16) u80 80),Z2249,Z2249⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1028 84),Z4932,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1750,(R (R (R Z6785 u16 16) u40 40) u80 80),Z1750,Z1750⟩,⟨Z2466,(R Z7741 u40 40),Z2466,Z2466⟩⟩,⟨⟨Z315,Z3832,Z315,Z315⟩,⟨Z1181,(R (R Z5117 u14 14) u78 78),Z1181,Z1181⟩,⟨(R u109 Z1906 109),(R Z7008 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z511 u78 78),(R (R Z4156 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1380,Z5434,Z1380,Z1380⟩,⟨Z2173,(R (R Z7412 u16 16) u80 80),Z2173,Z2173⟩,(R u126 Z2978 126)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4734,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5981 u24 24),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2275,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2275,Z2275⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3393,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,Z4773,Z883,Z883⟩,⟨(R u29 Z1567 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2307 45),(R (R Z7644 u24 24) u40 40),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3660,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u93 Z1077 93),Z5005,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1817 u103 103),(R Z6831 u40 40),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2514 113),Z7776,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z354,(R (R Z3980 u14 14) u78 78),Z354,Z354⟩,⟨(R u84 Z1239 84),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1971,(R Z7147 u40 40),Z1971,Z1971⟩,(R u56 Z2738 56)⟩,⟨⟨Z547,Z4210,Z547,Z547⟩,⟨Z1411,Z5527,Z1411,Z1411⟩,⟨Z2210,(R (R Z7435 u16 16) u80 80),Z2210,Z2210⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,Z4849,Z934,Z934⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z6450 u24 24),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2331 45),(R (R Z7660 u24 24) u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z244,Z3722,Z244,Z244⟩,⟨Z1128,(R (R Z5062 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1846,(R Z6860 u40 40),Z1846,Z1846⟩,(R u113 Z2549 113)⟩,⟨⟨(R u1 Z408 1),Z4100,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1318,Z5222,Z1318,Z1318⟩,⟨(R Z2078 u103 103),(R Z7286 u64 64),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u56 Z2793 56)⟩,⟨⟨Z569,Z4378,Z569,Z569⟩,⟨(R u84 Z1444 84),(R Z5600 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2236,(R (R Z7454 u16 16) u80 80),Z2236,Z2236⟩,(R u126 Z3195 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3543,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z988,(R (R Z4914 u14 14) u78 78),Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6716 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7704 u64 64),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z292,Z3765,Z292,Z292⟩,⟨Z1165,(R (R Z5097 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1863,(R (R Z6936 u16 16) u80 80),Z1863,Z1863⟩,(R u49 Z2588 49)⟩,⟨⟨Z488,(R (R Z4142 u14 14) u78 78),Z488,Z488⟩,⟨Z1352,Z5262,Z1352,Z1352⟩,⟨Z2150,(R Z7362 u40 40),Z2150,Z2150⟩,(R u113 Z2927 113)⟩,⟨⟨Z606,Z4527,Z606,Z606⟩,⟨(R u29 Z1476 29),(R Z5725 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2253,(R (R Z7472 u16 16) u80 80),Z2253,Z2253⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨Z139,Z3617,Z139,Z139⟩,⟨(R u84 Z1032 84),Z4957,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1756,(R (R Z6789 u16 16) u80 80),Z1756,Z1756⟩,⟨Z2473,(R Z7745 u40 40),Z2473,Z2473⟩⟩,⟨⟨Z320,Z3854,Z320,Z320⟩,⟨Z1190,(R (R Z5121 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1934,(R (R Z7068 u16 16) u80 80),Z1934,Z1934⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z519,(R (R Z4162 u14 14) u78 78),Z519,Z519⟩,⟨Z1384,Z5443,Z1384,Z1384⟩,⟨Z2177,(R (R Z7416 u16 16) u80 80),Z2177,Z2177⟩,(R u126 Z2990 126)⟩,⟨⟨(R Z747 u16 16),(R Z4743 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1500,Z5994,Z1500,Z1500⟩,⟨Z2283,(R (R Z7570 u24 24) u40 40),Z2283,Z2283⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z906 u20 20),Z4800,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R Z6319 u16 16) u40 40) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2314 109),(R Z7648 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3679,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1095,Z5016,Z1095,Z1095⟩,⟨Z1822,Z6841,Z1822,Z1822⟩,⟨(R u113 Z2518 113),(R Z7786 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4012,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1254,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1254,Z1254⟩,⟨Z1975,(R (R Z7188 u16 16) u80 80),Z1975,Z1975⟩,(R Z2759 u62 62)⟩,⟨⟨Z555,Z4228,Z555,Z555⟩,⟨Z1416,Z5536,Z1416,Z1416⟩,⟨Z2217,(R (R Z7439 u16 16) u80 80),Z2217,Z2217⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z959 u20 20),(R Z4860 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1650,(R (R Z6490 u24 24) u64 64),Z1650,Z1650⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R (R Z7666 u24 24) u40 40) u64 64),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z257,Z3737,Z257,Z257⟩,⟨Z1135,(R (R Z5066 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1851,Z6864,Z1851,Z1851⟩,(R u113 Z2553 113)⟩,⟨⟨(R u65 Z447 65),(R (R Z4123 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1327,Z5235,Z1327,Z1327⟩,⟨(R Z2082 u120 120),(R (R Z7296 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u127 Z2828 127)⟩,⟨⟨Z580,Z4422,Z580,Z580⟩,⟨Z1451,(R Z5627 u103 103),Z1451,Z1451⟩,⟨Z2240,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2240,Z2240⟩,(R u126 Z3199 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1019 84),Z4923,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1712,(R (R Z6749 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z7709 u40 40),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R Z297 u78 78),Z3813,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1171 u24 24),(R (R Z5105 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1867,(R (R Z6940 u16 16) u80 80),Z1867,Z1867⟩,(R u113 Z2602 113)⟩,⟨⟨Z500,(R (R Z4146 u14 14) u78 78),Z500,Z500⟩,⟨Z1356,(R Z5287 u103 103),Z1356,Z1356⟩,⟨Z2157,(R (R (R Z7399 u16 16) u24 24) u80 80),Z2157,Z2157⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z613 u80 80),(R Z4558 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1483 29),Z5774,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2258 60),(R (R Z7477 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨Z159,Z3632,Z159,Z159⟩,⟨(R u84 Z1036 84),(R Z4971 u103 103),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1762,(R Z6806 u24 24),Z1762,Z1762⟩,⟨(R Z2484 u80 80),Z7749,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z331,Z3859,Z331,Z331⟩,⟨Z1196,(R (R Z5129 u14 14) u78 78),Z1196,Z1196⟩,⟨(R Z1948 u40 40),(R (R Z7073 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z528,(R (R Z4166 u14 14) u78 78),Z528,Z528⟩,⟨Z1395,(R Z5483 u103 103),Z1395,Z1395⟩,⟨Z2183,(R (R (R Z7423 u16 16) u24 24) u80 80),Z2183,Z2183⟩,Z2999⟩,⟨⟨Z768,(R (R Z4753 u14 14) u78 78),Z768,Z768⟩,⟨(R u93 Z1527 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2291 u124 124),(R Z7597 u40 40),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3351,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z776,(R (R Z4758 u14 14) u78 78),Z776,Z776⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6291 u64 64),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2298 45),(R (R Z7611 u40 40) u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3644,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1041 84),(R Z4983 u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1789,(R Z6822 u24 24),Z1789,Z1789⟩,⟨(R u113 Z2507 113),(R Z7769 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z347,Z3866,Z347,Z347⟩,⟨(R u84 Z1228 84),(R (R Z5138 u14 14) u78 78),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1956,(R (R Z7078 u16 16) u80 80),Z1956,Z1956⟩,(R u113 Z2713 113)⟩,⟨⟨Z539,(R (R Z4171 u14 14) u78 78),Z539,Z539⟩,⟨Z1403,(R Z5513 u103 103),Z1403,Z1403⟩,⟨Z2188,(R (R (R Z7428 u16 16) u24 24) u80 80),Z2188,Z2188⟩,(R Z3025 u63 63)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z922 84),Z4814,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z6338 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2321 109),(R Z7653 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z189,Z3688,Z189,Z189⟩,⟨(R Z1116 u24 24),Z5036,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1833,Z6849,Z1833,Z1833⟩,⟨(R u49 Z2525 49),(R (R Z7807 u40 40) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z392,(R (R Z4052 u14 14) u78 78),Z392,Z392⟩,⟨(R u93 Z1292 93),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2001 u40 40),(R (R Z7196 u16 16) u80 80),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u126 Z2778 126)⟩,⟨⟨Z561,Z4328,Z561,Z561⟩,⟨Z1425,(R Z5561 u103 103),Z1425,Z1425⟩,⟨Z2223,(R (R Z7444 u16 16) u80 80),Z2223,Z2223⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3528,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z969 84),(R (R Z4907 u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1657 u80 80),(R Z6567 u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u45 Z2383 45),(R (R Z7677 u24 24) u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z269 u14 14),Z3758,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1144,(R (R Z5090 u14 14) u78 78),Z1144,Z1144⟩,⟨Z1856,(R (R Z6902 u16 16) u80 80),Z1856,Z1856⟩,(R u113 Z2558 113)⟩,⟨⟨Z463,(R (R Z4134 u14 14) u78 78),Z463,Z463⟩,⟨Z1336,Z5247,Z1336,Z1336⟩,⟨(R u109 Z2115 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨(R Z591 u16 16),Z4450,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1469 29),Z5658,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2245 60),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1025 84),Z4928,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1736,(R (R Z6782 u16 16) u80 80),Z1736,Z1736⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z7735,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z308,Z3828,Z308,Z308⟩,⟨Z1178,(R (R Z5110 u14 14) u78 78),Z1178,Z1178⟩,⟨(R u45 Z1880 45),(R Z6973 u24 24),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u113 Z2613 113)⟩,⟨⟨(R Z508 u78 78),(R (R Z4152 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1365,Z5426,Z1365,Z1365⟩,⟨Z2166,(R (R Z7409 u16 16) u80 80),Z2166,Z2166⟩,(R u60 Z2961 60)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4632 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5823 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2270,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2270,Z2270⟩,(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4762 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),(R (R Z6305 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2303 45),(R Z7639 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z176,Z3652,Z176,Z176⟩,⟨(R u29 Z1057 29),Z4997,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1813 u103 103),(R Z6826 u24 24),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2511 113),(R Z7773 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z3902 u14 14) u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u84 Z1233 84),(R (R Z5142 u14 14) u78 78),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1963,(R Z7108 u24 24),Z1963,Z1963⟩,(R u113 Z2726 113)⟩,⟨⟨Z544,Z4198,Z544,Z544⟩,⟨Z1408,Z5521,Z1408,Z1408⟩,⟨Z2199,(R (R (R Z7432 u16 16) u24 24) u80 80),Z2199,Z2199⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,Z4838,Z926,Z926⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z6345 u16 16) u64 64) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7657 u24 24),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u65 Z232 65),Z3718,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1121 u24 24),(R (R Z5059 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1843 u40 40),(R Z6857 u40 40),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2530 49),(R (R Z7816 u40 40) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z403 u80 80),Z4078,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1307,(R (R Z5178 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2071,(R (R Z7237 u24 24) u64 64),Z2071,Z2071⟩,Z2787⟩,⟨⟨Z565,Z4350,Z565,Z565⟩,⟨Z1440,Z5588,Z1440,Z1440⟩,⟨Z2231,(R (R Z7451 u16 16) u80 80),Z2231,Z2231⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z979,(R (R Z4911 u14 14) u78 78),Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6630,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2395 45),(R Z7689 u40 40),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z285,Z3762,Z285,Z285⟩,⟨Z1148,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1148,Z1148⟩,⟨Z1860,(R (R Z6933 u16 16) u80 80),Z1860,Z1860⟩,(R u49 Z2578 49)⟩,⟨⟨Z475,(R (R Z4139 u14 14) u78 78),Z475,Z475⟩,⟨Z1347,Z5259,Z1347,Z1347⟩,⟨Z2133,(R (R Z7335 u24 24) u40 40),Z2133,Z2133⟩,(R u49 Z2895 49)⟩,⟨⟨Z599,Z4520,Z599,Z599⟩,⟨(R u29 Z1473 29),(R Z5717 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2250 60),(R (R Z7469 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u127 Z3243 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1029 84),Z4952,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1751,(R (R Z6786 u16 16) u80 80),Z1751,Z1751⟩,⟨Z2467,(R Z7742 u40 40),Z2467,Z2467⟩⟩,⟨⟨Z316,Z3835,Z316,Z316⟩,⟨Z1184,(R (R Z5118 u14 14) u78 78),Z1184,Z1184⟩,⟨(R Z1920 u103 103),(R Z7021 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u113 Z2617 113)⟩,⟨⟨Z512,(R (R (R Z4158 u14 14) u78 78) u103 103),Z512,Z512⟩,⟨Z1381,Z5436,Z1381,Z1381⟩,⟨Z2174,(R (R Z7413 u16 16) u80 80),Z2174,Z2174⟩,(R u126 Z2979 126)⟩,⟨⟨Z724,Z4737,Z724,Z724⟩,⟨(R u93 Z1494 93),(R Z5982 u24 24),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2277,(R Z7503 u24 24),Z2277,Z2277⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3395,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z901,Z4774,Z901,Z901⟩,⟨(R u93 Z1580 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2308 45),(R Z7645 u24 24),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z180,Z3672,Z180,Z180⟩,⟨(R u93 Z1082 93),Z5007,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,(R Z6838 u64 64),Z1818,Z1818⟩,⟨(R u113 Z2515 113),Z7777,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3984,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1241,(R (R Z5150 u14 14) u78 78),Z1241,Z1241⟩,⟨Z1972,(R Z7148 u40 40),Z1972,Z1972⟩,Z2744⟩,⟨⟨Z548,Z4211,Z548,Z548⟩,⟨Z1412,Z5533,Z1412,Z1412⟩,⟨Z2211,(R (R (R Z7436 u16 16) u40 40) u80 80),Z2211,Z2211⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z4850,Z936,Z936⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z6454 u24 24),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2334 45),(R (R Z7662 u24 24) u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z247,Z3724,Z247,Z247⟩,⟨Z1131,(R (R Z5063 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1847,(R Z6861 u40 40),Z1847,Z1847⟩,(R u113 Z2550 113)⟩,⟨⟨(R u65 Z434 65),Z4102,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,Z5224,Z1321,Z1321⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z7293 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u56 Z2794 56)⟩,⟨⟨Z573,Z4379,Z573,Z573⟩,⟨Z1445,Z5603,Z1445,Z1445⟩,⟨Z2237,(R (R Z7455 u16 16) u80 80),Z2237,Z2237⟩,(R u126 Z3196 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3563,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1016 84),(R (R Z4915 u14 14) u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6719 u24 24),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2412 109),(R Z7705 u40 40),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3773,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1167,(R (R Z5102 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1864,(R (R Z6937 u16 16) u80 80),Z1864,Z1864⟩,(R u49 Z2589 49)⟩,⟨⟨Z489,(R (R Z4143 u14 14) u78 78),Z489,Z489⟩,⟨Z1353,Z5279,Z1353,Z1353⟩,⟨Z2151,(R Z7375 u40 40),Z2151,Z2151⟩,(R u113 Z2928 113)⟩,⟨⟨Z607,Z4530,Z607,Z607⟩,⟨(R u29 Z1477 29),(R Z5726 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2254 60),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u127 Z3247 127)⟩⟩,⟨⟨⟨Z141,Z3618,Z141,Z141⟩,⟨(R u84 Z1033 84),Z4966,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1759,(R (R Z6790 u16 16) u80 80),Z1759,Z1759⟩,⟨Z2475,(R Z7746 u40 40),Z2475,Z2475⟩⟩,⟨⟨Z323,Z3855,Z323,Z323⟩,⟨Z1192,(R (R Z5122 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1943,(R (R (R Z7070 u16 16) u24 24) u80 80),Z1943,Z1943⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z522,(R (R Z4163 u14 14) u78 78),Z522,Z522⟩,⟨Z1385,Z5449,Z1385,Z1385⟩,⟨Z2178,(R (R Z7417 u16 16) u80 80),Z2178,Z2178⟩,(R u126 Z2991 126)⟩,⟨⟨(R Z748 u16 16),Z4744,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5998 u40 40),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2286,(R (R Z7577 u24 24) u64 64),Z2286,Z2286⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z907 u20 20),Z4801,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1590 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2315 109),(R Z7649 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3680,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1101,(R Z5021 u103 103),Z1101,Z1101⟩,⟨Z1826,Z6842,Z1826,Z1826⟩,⟨(R u113 Z2519 113),(R Z7797 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z4020 u103 103),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1255 29),(R (R Z5158 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,(R (R (R Z7190 u16 16) u24 24) u80 80),Z1976,Z1976⟩,(R u126 Z2768 126)⟩,⟨⟨Z556,Z4232,Z556,Z556⟩,⟨(R u60 Z1417 60),Z5537,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2218,(R (R Z7440 u16 16) u80 80),Z2218,Z2218⟩,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z960 u20 20),Z4861,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1653 u80 80),Z6534,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2360 109),(R Z7667 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z259,Z3738,Z259,Z259⟩,⟨Z1139,(R (R Z5067 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1852,(R Z6868 u64 64),Z1852,Z1852⟩,(R u113 Z2554 113)⟩,⟨⟨(R u65 Z452 65),(R (R Z4124 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1328,Z5236,Z1328,Z1328⟩,⟨Z2083,(R (R Z7297 u16 16) u80 80),Z2083,Z2083⟩,(R u127 Z2831 127)⟩,⟨⟨Z581,Z4426,Z581,Z581⟩,⟨(R u84 Z1453 84),Z5638,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2241,(R (R (R Z7461 u16 16) u40 40) u80 80),Z2241,Z2241⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1020 84),Z4924,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1723,(R (R Z6764 u16 16) u80 80),Z1723,Z1723⟩,⟨Z2435,(R Z7710 u40 40),Z2435,Z2435⟩⟩,⟨⟨(R Z298 u78 78),Z3821,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1172 u24 24),(R (R Z5106 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1868,(R (R Z6943 u16 16) u80 80),Z1868,Z1868⟩,(R u113 Z2603 113)⟩,⟨⟨Z501,(R (R Z4147 u14 14) u78 78),Z501,Z501⟩,⟨Z1357,Z5292,Z1357,Z1357⟩,⟨Z2158,(R (R Z7400 u16 16) u80 80),Z2158,Z2158⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z614 u80 80),(R Z4560 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5791 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2259 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3633,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1037 84),Z4974,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1763,(R Z6810 u40 40),Z1763,Z1763⟩,⟨(R Z2485 u80 80),(R Z7753 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z332,Z3860,Z332,Z332⟩,⟨Z1197,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1197,Z1197⟩,⟨(R Z1950 u40 40),(R (R (R Z7074 u16 16) u40 40) u80 80),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2681⟩,⟨⟨Z529,(R (R Z4167 u14 14) u78 78),Z529,Z529⟩,⟨Z1396,Z5494,Z1396,Z1396⟩,⟨Z2184,(R (R (R Z7424 u16 16) u24 24) u80 80),Z2184,Z2184⟩,(R u60 Z3002 60)⟩,⟨⟨(R Z771 u80 80),(R (R Z4754 u14 14) u78 78),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z6111 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2292 u124 124),(R Z7605 u40 40),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3335⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30131 ok30131)
