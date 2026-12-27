import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s34145 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 9002902903167637831702) (lf 57349)) (node (lf 8412526040113556504708) (lf 918813493921644560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 100067638165556) (lf 7047028807) (lf 7047028807)) (node (lf 16040943819) (lf 138001863180344) (lf 16040943819) (lf 16040943819))) (node (node (lf 13356032135) (lf 79169669324816) (lf 8560226090190170095654) (lf 13356032135)) (node (lf 1351139264859291660) (lf 105563719991326) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1080987069898653840) (lf 1144014369366933558) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1153054011731804368) (lf 91268592222216) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 783705509597364358) (lf 864790095440904244) (lf 140753058463800) (lf 783705509597364358)) (node (lf 1499191) (lf 9371810772940340330536) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 131955757547606) (lf 1827037) (lf 1827037)) (node (lf 2089211) (lf 107761535320076) (lf 2089211) (lf 2089211))) (node (node (lf 100615985488019) (lf 1080987068958376032) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341879) (lf 112161729380396) (lf 8523341879) (lf 8523341879)) (node (lf 7047258149) (lf 936833944174329870) (lf 7047258149) (lf 7047258149)) (node (lf 3277079) (lf 1153055654555844622) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3195235) (lf 107763145932836) (lf 1597575)) (node (lf 127005338427527) (lf 131951059927056) (lf 127005338427527) (lf 127005338427527)) (node (lf 15772246155) (lf 112162266251316) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 1130537660042870852) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 92918464454789) (lf 864780749256523806) (lf 114362363281476) (lf 92918464454789)) (node (lf 11142112669538808283150) (lf 116558836432926) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135043605) (lf 139650862661696) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131093) (lf 936823494652919816) (lf 8121131093) (lf 8121131093))) (node (node (lf 9731956873) (lf 1008906383028650038) (lf 9003056050843736145988) (lf 9731956873)) (node (lf 855784546461073558) (lf 131952670539816) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305037) (lf 9372026969911710318676) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099734106334) (lf 1153030365653811212) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 19059081228) (lf 7822131135164449013776) (lf 19059081228) (lf 19059081228)) (node (lf 175926223028280) (lf 8265105209906579554348) (lf 175926223028280) (lf 175926223028280)) (node (lf 15369543845) (lf 16845553686) (lf 15369543845) (lf 15369543845)) (node (lf 3260709) (lf 9932570644) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 8707745998485074772004) (lf 4630814725)) (node (lf 57728185999369) (lf 756691606870229022) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323589) (lf 864791188845625398) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192090799) (lf 1130533264412213352) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3020005387) (lf 11275624488) (lf 17181573200) (lf 3020005387)) (node (lf 1466419) (lf 9371954882630858309662) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 14227767368) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511255) (lf 8707800026287440527368) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7748434236364146507923) (lf 589859) (lf 9003074066341757288518) (lf 7748434236364146507923)) (node (lf 11511308765289750364200) (lf 783720897994670124) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1843297) (lf 85221278416904) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 7231862345302922264590) (lf 3187075) (lf 3187075))) (node (node (lf 15100797073) (lf 6641602564839673528336) (lf 15100797073) (lf 15100797073)) (node (lf 46734412161093) (lf 9371765740242601426990) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 1130537657895387172) (lf 16577847527) (lf 16577847527)) (node (lf 3457327) (lf 1153049057888632852) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3506557) (lf 130853024677926) (lf 4764803079)) (node (lf 3020251147) (lf 7527082316872943042590) (lf 3020251147) (lf 3020251147)) (node (lf 44535388905489) (lf 918834387595395126) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722695761) (lf 78074452492296) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918813498284261508) (lf 1080958479508570156) (lf 1062957271447273528) (lf 918813498284261508)) (node (lf 64325255864357) (lf 98967321215016) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120885333) (lf 139646433427528) (lf 8120885333) (lf 8120885333)) (node (lf 1144050111280365750) (lf 639588116658765836) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 30238650327059) (lf 14362001475) (lf 1153055660595642472) (lf 30238650327059)) (node (lf 2056371) (lf 100067101294636) (lf 2056371) (lf 2056371)) (node (lf 1876163) (lf 738675560435449868) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 17181032462) (lf 3178761) (lf 3178761))) (node (node (lf 88253503491431971867082756) (lf 7822230214356251344912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027664485213765386246) (lf 123156980039726) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108807751488355205487591464) (lf 16845946950) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3440961) (lf 108861718052886) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286727) (lf 3211609) (lf 9003056025554968707094) (lf 286727)) (node (lf 56628540203047) (lf 1008885487811231760) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 819754096281436212) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584194667) (lf 138004279394360) (lf 7584194667) (lf 7584194667))) (node (node (lf 40133315338247) (lf 954842291477176336) (lf 9003056034351061729318) (lf 40133315338247)) (node (lf 103915460010125) (lf 864777997927317534) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 963875879145504832) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 9002758780282980319240) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 12080144436) (lf 8560181070686570725444) (lf 1187857)) (node (lf 65424767508503) (lf 963862685005971496) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810587) (lf 15033368672) (lf 1810587) (lf 1810587)) (node (lf 3113076) (lf 17181016076) (lf 3113076) (lf 3113076))) (node (node (lf 118208171532423) (lf 1144037463741677664) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575607) (lf 918828890037256236) (lf 12953575607) (lf 12953575607)) (node (lf 7852564549) (lf 1130494775867523092) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 7305586274501646270484) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3178857) (lf 129753378816036) (lf 1597587)) (node (lf 8486322021408760414342) (lf 9371900831738748370960) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162629) (lf 116560312827956) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218401956012) (lf 936857584546742342) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1138699) (lf 954852741804097566) (lf 114362497499206) (lf 1138699)) (node (lf 11142328850567594819598) (lf 10604183582) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510330671253) (lf 8265105220901695832128) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852564533) (lf 7674728314962298044424) (lf 7852564533) (lf 7852564533))) (node (node (lf 114908697043081) (lf 100066497855542) (lf 1153052359644790852) (lf 114908697043081)) (node (lf 1107989974220062870) (lf 8265096200508301541416) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510338135) (lf 1080987063925211232) (lf 6510338135) (lf 6510338135)) (node (lf 9408965512754617893054) (lf 9076842996352382992396) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302559) (lf 6420223621556246741008) (lf 1302559) (lf 1302559)) (node (lf 17248559295) (lf 1080958476622889004) (lf 17248559295) (lf 17248559295)) (node (lf 7047274567) (lf 891797948437413910) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 17181081620) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3277173) (lf 8707755005684329529380) (lf 13221568645)) (node (lf 92919941079177) (lf 7527046288075924013086) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629957) (lf 8265006136212335362102) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773485231) (lf 1130537662727225452) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3020005381) (lf 783720904101576748) (lf 135255500439656) (lf 3020005381)) (node (lf 92487031301390908245950482) (lf 6641602578033813061672) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804653068487) (lf 983112) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975260727) (lf 8707908112678497615880) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 3556941829) (lf 117660831105096) (lf 1153056757825585222) (lf 3556941829)) (node (lf 172627486720042) (lf 783720901215895596) (lf 172627486720042) (lf 172627486720042)) (node (lf 17248821471) (lf 1130512367248523272) (lf 17248821471) (lf 17248821471)) (node (lf 3260675) (lf 91268994875406) (lf 3260675) (lf 3260675))) (node (node (lf 123158188507280) (lf 7822194185559232315408) (lf 123158188507280) (lf 123158188507280)) (node (lf 97926681079912863791333380) (lf 864786794020339758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 137999849816102) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 738672806019235862) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617434119) (lf 3408255) (lf 882796790993584166) (lf 2617434119)) (node (lf 11611234443) (lf 8264952079822667284510) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192777) (lf 131953610063926) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363565) (lf 8707529810309797806088) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 918828891648401540) (lf 1144008874291871788) (lf 140750642249784) (lf 918828891648401540)) (node (lf 11363716797751741530132) (lf 7084369471799921393704) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6510256201) (lf 131955086458956) (lf 6510256201) (lf 6510256201)) (node (lf 9372058511608756486326) (lf 7305586270103599759372) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47832447049751) (lf 1335416) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150015983770) (lf 864785691287486508) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892547) (lf 85221546852364) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 140747018272782) (lf 3178765) (lf 3178765))) (node (node (lf 99517413531813) (lf 100065222246416) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044231) (lf 7896161322331974303790) (lf 127008023044231) (lf 127008023044231)) (node (lf 131957033582820) (lf 16846225512) (lf 131957033582820) (lf 131957033582820)) (node (lf 3547567) (lf 17181098006) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 747687701855387684) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 112159850332176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 8265006135112823734324) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 891820488761327684) (lf 7315497005) (lf 7315497005))) (node (node (lf 9740205138888510980100) (lf 1080953530431176720) (lf 13288128568) (lf 9740205138888510980100)) (node (lf 1062952877763674276) (lf 1008893184392626206) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309215443) (lf 7822338327135587500096) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 108860778528776) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 1008913530995081268) (lf 1153030369411907652) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 1144006672785145896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826971) (lf 17046683768) (lf 1826971) (lf 1826971)) (node (lf 1720444884563640414) (lf 1107962482066391052) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1237141) (lf 6346391609265000529936) (lf 1237141) (lf 1237141)) (node (lf 12819292335) (lf 123156845821996) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 137998641856532) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 738671706507608084) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 17181212708) (lf 1409359877)) (node (lf 22542605918217) (lf 1143993478646005776) (lf 22542605918217) (lf 22542605918217)) (node (lf 12248998395249496195084) (lf 12080578612) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 69826572574827) (lf 1130533262130511942) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11476770955) (lf 89620801847326) (lf 134153707094086) (lf 11476770955)) (node (lf 105015105872015) (lf 8855392005370522796062) (lf 105015105872015) (lf 105015105872015)) (node (lf 1098999269653364884) (lf 9372026958916594040896) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 134705544077493) (lf 9076680864566774104072) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1204243) (lf 12885450816) (lf 8707800060372300988486) (lf 1204243)) (node (lf 66524279136309) (lf 963862687287787560) (lf 66524279136309) (lf 66524279136309)) (node (lf 6376054815) (lf 1130480481410842632) (lf 6376054815) (lf 6376054815)) (node (lf 141303419248833) (lf 81373390077966) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1288081174635470862) (lf 7527028265980833103888) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 565315) (lf 7084369475098456277038) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 1130537656955863062) (lf 7449927719) (lf 7449927719)) (node (lf 3326247) (lf 7674728321559367811092) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 9003056033251550101540) (lf 11074183301)) (node (lf 92919873962120) (lf 774706005379743774) (lf 92919873962120) (lf 92919873962120)) (node (lf 8117504253868195217548) (lf 12214403126) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080995317913796782) (lf 76974940848136) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95117487743115) (lf 94562832187427) (lf 17181802604) (lf 95117487743115)) (node (lf 12282388627) (lf 6641611585233067819048) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 1144030862041055304) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310421719) (lf 8781713103371979554824) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14295408787) (lf 13690830883) (lf 9076843033735778336848) (lf 14295408787)) (node (lf 1548443) (lf 98967589650476) (lf 1548443) (lf 1548443)) (node (lf 1153045214564942032) (lf 1130531058946473992) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326211) (lf 8781397854696597929998) (lf 3326211) (lf 3326211))) (node (node (lf 352291) (lf 95667175669776) (lf 352291) (lf 352291)) (node (lf 117111747289221) (lf 1008901980485648430) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642313) (lf 1130533259983028262) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277113) (lf 8707601875600417259542) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10134560903) (lf 1597475) (lf 1098969576328593446) (lf 10134560903)) (node (lf 15771984011) (lf 7527091324072197799966) (lf 15771984011) (lf 15771984011)) (node (lf 12396716465226405969936) (lf 954863184614424630) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419363537) (lf 8559964864919107715080) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 25840603750407) (lf 918829986595848227) (lf 1107994367903711288) (lf 25840603750407)) (node (lf 134702859460773) (lf 8264961092519480180776) (lf 134702859460773) (lf 134702859460773)) (node (lf 12691900407449786155080) (lf 954875279242330188) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 8121147497) (lf 738667308461096972) (lf 8121147497) (lf 8121147497))) (node (node (lf 12282159251) (lf 1008922877850550356) (lf 12282159251) (lf 12282159251)) (node (lf 105565801316524) (lf 7896071249239915102252) (lf 105565801316524) (lf 105565801316524)) (node (lf 1925283) (lf 1130537656284774412) (lf 1925283) (lf 1925283)) (node (lf 3408145) (lf 1153029266276384782) (lf 3408145) (lf 3408145))) (node (node (lf 125906229469349) (lf 819734305072136208) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575395639430) (lf 9371900848231422787630) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957033582760) (lf 16846274670) (lf 131957033582760) (lf 131957033582760)) (node (lf 3293509) (lf 1044917583901818902) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 8707610890496253411364) (lf 1597573)) (node (lf 100616656707719) (lf 9371864802941729341456) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047028745) (lf 954862082686779444) (lf 7047028745) (lf 7047028745)) (node (lf 130307900154029) (lf 1044942876092203076) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9740205152083120300036) (lf 774708756708950046) (lf 16375513144) (lf 9740205152083120300036)) (node (lf 1062952877763625100) (lf 112160789856286) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1744981) (lf 117660629778496) (lf 1744981) (lf 1744981)) (node (lf 8121131123) (lf 134149546344456) (lf 8121131123) (lf 8121131123))) (node (node (lf 1225023080250851336) (lf 864791194952532022) (lf 9002947964452679057476) (lf 1225023080250851336)) (node (lf 135801968418967) (lf 918826691014000680) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056395) (lf 9371909876321398472788) (lf 2056395) (lf 2056395)) (node (lf 141304358953199) (lf 8560172032700990390284) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10067542152) (lf 7084261372214724771856) (lf 10067542152) (lf 10067542152)) (node (lf 17114325167) (lf 7896161321232462676012) (lf 17114325167) (lf 17114325167)) (node (lf 15906676933) (lf 1130537656821645332) (lf 15906676933) (lf 15906676933)) (node (lf 3473695) (lf 91269397528596) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 1107975676205924388) (lf 2483134469)) (node (lf 57727112241161) (lf 756691603649003550) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082829) (lf 1008905280631341108) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438291503) (lf 1044949473161969744) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13624500363) (lf 810740302842593320) (lf 129756331606096) (lf 13624500363)) (node (lf 1071952929991475342) (lf 963857189729648670) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 963882476215304264) (lf 1761367) (lf 1761367)) (node (lf 1103514964915290292) (lf 8707754990291166740488) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14161191059) (lf 105564055994432) (lf 8781695123058330501190) (lf 14161191059)) (node (lf 35737953542185) (lf 9371954888128416448552) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101321375) (lf 747682759421771784) (lf 15101321375) (lf 15101321375)) (node (lf 1157564758318907584) (lf 7674521152677973508110) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1302673) (lf 8855193839290336739344) (lf 1302673) (lf 1302673)) (node (lf 1630403) (lf 7822239238048180518958) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 11007123492) (lf 16040927463) (lf 16040927463)) (node (lf 3326251) (lf 1153030366190682132) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3391869) (lf 107763280150566) (lf 1105927)) (node (lf 127554691580040) (lf 8264925058224903012382) (lf 127554691580040) (lf 127554691580040)) (node (lf 8707854109071898083468) (lf 1144014369366540342) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974385) (lf 7674476113383164837896) (lf 1974385) (lf 1974385))) (node (node (lf 112709673787525) (lf 954857689941966892) (lf 17181868148) (lf 112709673787525)) (node (lf 1482805) (lf 8264925063722461151272) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 123153356161096) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310323383) (lf 1153055654153191432) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14295670933) (lf 112161125761100) (lf 1153056758496673872) (lf 14295670933)) (node (lf 1564827) (lf 810742498980167724) (lf 1564827) (lf 1564827)) (node (lf 106994141370981130044981282) (lf 1130538755527983112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 114358739402766) (lf 3482023) (lf 3482023))) (node (node (lf 1400995) (lf 7084360451406527102992) (lf 1400995) (lf 1400995)) (node (lf 1026932878448541828) (lf 7822338317239982850094) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807751488355205487820872) (lf 2056248) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522875) (lf 7231871356900223533078) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 774708755769425936) (lf 1153029267886997542) (lf 11208351879)) (node (lf 59926403964965) (lf 819742001653530654) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353681) (lf 8855446061760190873654) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314385) (lf 7305649318299359805448) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 96217938911371) (lf 1008913530592428078) (lf 1107999865461932088) (lf 96217938911371)) (node (lf 1098981675319574676) (lf 105564391079976) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1549304248956272712) (lf 131955623329876) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 66528306077753) (lf 91268860657676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429708439) (lf 1080981569252753494) (lf 14429708439) (lf 14429708439)) (node (lf 4362592287) (lf 11543314476) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 747682759824424974) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 8560226076996030562318) (lf 3277077) (lf 3277077))) (node (node (lf 6641602578041397330052) (lf 105562780467216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259987013) (lf 9371954891426951331886) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742763) (lf 16846340214) (lf 7315742763) (lf 7315742763)) (node (lf 3260743) (lf 7674728322658879438870) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3391821) (lf 1153030366324899862) (lf 90117)) (node (lf 1368103) (lf 9664266256) (lf 1368103) (lf 1368103)) (node (lf 4899528713) (lf 7822239241346715402292) (lf 4899528713) (lf 4899528713)) (node (lf 16040943787) (lf 108862053597240) (lf 16040943787) (lf 16040943787))) (node (node (lf 7305658333200028598407) (lf 89619861930000) (lf 8707800042780114944038) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 7822284265248361283614) (lf 95119232770189) (lf 95119232770189)) (node (lf 131956429430928) (lf 918839882200711232) (lf 131956429430928) (lf 131956429430928)) (node (lf 1153054011597586640) (lf 7305658325498614562824) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 783713206245908618) (lf 98966985834548) (lf 1108019656671526968) (lf 783713206245908618)) (node (lf 31339772796967) (lf 918826688061177896) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810643) (lf 14362280022) (lf 1810643) (lf 1810643)) (node (lf 2056435) (lf 108861046964236) (lf 2056435) (lf 2056435))) (node (node (lf 118208171532435) (lf 123156242038880) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243487) (lf 7822338316140471222316) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 1130531059349127182) (lf 7852630117) (lf 7852630117)) (node (lf 3293463) (lf 6051207677487115059220) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3228003) (lf 108862657576996) (lf 1204363)) (node (lf 6715398561535624495238) (lf 9664659472) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053954476615417994) (lf 7822338320538517733428) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080994218402152652) (lf 1130538759554515012) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11342520453) (lf 10940039198) (lf 127556503011396) (lf 11342520453)) (node (lf 11142328850567594852390) (lf 117658348077086) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134704470319301) (lf 7896161332227578953792) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121131061) (lf 1062924286098341896) (lf 8121131061) (lf 8121131061))) (node (node (lf 114908697059465) (lf 1008913531129298998) (lf 1153049061109858372) (lf 114908697059465)) (node (lf 1107989974220161190) (lf 11275272232) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832804045) (lf 1144030862041350228) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106302) (lf 8560226075896518934540) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2326548) (lf 711647914015047696) (lf 2326548) (lf 2326548)) (node (lf 175926223028280) (lf 8855446056262632734764) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892455) (lf 85222217941014) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 108861583835156) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 8781532974780047196196) (lf 9463472261)) (node (lf 10920724715757726105608) (lf 9371702681051725103134) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 114912724033677) (lf 7527136373262611120182) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735783) (lf 1130534363923857512) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5167489035) (lf 1008898686447255592) (lf 129757942218856) (lf 5167489035)) (node (lf 3691421747) (lf 1080950780041494558) (lf 3691421747) (lf 3691421747)) (node (lf 135804116164807) (lf 14362001480) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827109511223) (lf 9002947931467330224136) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1220629) (lf 589891) (lf 1153051260267364422) (lf 1220629)) (node (lf 516147) (lf 95669054717996) (lf 516147) (lf 516147)) (node (lf 193520556818512) (lf 137997836550152) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195139) (lf 7305649321597894688782) (lf 3195139) (lf 3195139))) (node (node (lf 1581201) (lf 6715389541134645952528) (lf 1581201) (lf 1581201)) (node (lf 42336097181701) (lf 864786790799114286) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040911047) (lf 11141341222) (lf 16040911047) (lf 16040911047)) (node (lf 3277107) (lf 1153055654958497812) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1543626759) (lf 3539325) (lf 134151559610406) (lf 1543626759)) (node (lf 7181017131) (lf 98966650126366) (lf 7181017131) (lf 7181017131)) (node (lf 62128917192781) (lf 116560447045686) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662171728) (lf 639585917635510280) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7527046280383705464964) (lf 94566053412899) (lf 1071964470836232248) (lf 7527046280383705464964)) (node (lf 64325255864341) (lf 7822230227550390878248) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510272585) (lf 116561923440716) (lf 6510272585) (lf 6510272585)) (node (lf 1144050111280234678) (lf 6051207673089068548108) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 47830836371475) (lf 15033172003) (lf 1153056760107286632) (lf 47830836371475)) (node (lf 1400987) (lf 8264961094718503436332) (lf 1400987) (lf 1400987)) (node (lf 1876131) (lf 1130494775330652172) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 882783596854050830) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 810727105817378832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736542807803314182) (lf 131953073193006) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108807751488355205353373736) (lf 13959913552) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473729) (lf 114359276273686) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548871) (lf 3277145) (lf 9076843001849941131286) (lf 548871)) (node (lf 56628003266567) (lf 1080943082922901520) (lf 56628003266567) (lf 56628003266567)) (node (lf 44535120437257) (lf 864790089333997620) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 138004547862584) (lf 7315742765) (lf 7315742765))) (node (node (lf 40133315338245) (lf 963859940119330832) (lf 9076843010646034153510) (lf 40133315338245)) (node (lf 130304812884133) (lf 918821190503039006) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430150867) (lf 105561169920064) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 1153012773199069192) (lf 16443662547) (lf 16443662547))) (node (node (lf 9346855575561) (lf 954862087988478004) (lf 8707755023276515573828) (lf 9346855575561)) (node (lf 30239992635415) (lf 1008898681950765096) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827027) (lf 139653010145376) (lf 1827027) (lf 1827027)) (node (lf 3113068) (lf 882782497342423052) (lf 3113068) (lf 3113068))) (node (node (lf 118209782210711) (lf 131952335061104) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575599) (lf 9371864818334892130348) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 10403086356) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 8559964871516177481748) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 130852890460196) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 963849493148254224) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 117659824472116) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 1130517868967493702) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1006739467) (lf 1008895937332641822) (lf 127556637229126) (lf 1006739467)) (node (lf 96218744414351) (lf 139648580960286) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 963875881427320896) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 8560172030501967134728) (lf 7852433461) (lf 7852433461))) (node (node (lf 14026940557) (lf 1144014371850010678) (lf 1153055658179723332) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 8855392010868080934952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523620447) (lf 9372026976508780085344) (lf 8523620447) (lf 8523620447)) (node (lf 141304358904033) (lf 1153049057351761932) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1288063580368977934) (lf 6641584550441164013584) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 17248559293) (lf 6715425586424339398702) (lf 17248559293) (lf 17248559293)) (node (lf 7047274535) (lf 1130512368188047382) (lf 7047274535) (lf 7047274535)) (node (lf 3227943) (lf 882786895388934164) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 9076689887159191650340) (lf 10000375941)) (node (lf 128104447402149) (lf 94568603549726) (lf 128104447402149) (lf 128104447402149)) (node (lf 121509793800333) (lf 8855301946572114755638) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773452463) (lf 140754334613612) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5167489029) (lf 810742501865848876) (lf 17181769832) (lf 5167489029)) (node (lf 12282405043) (lf 7527046293573482151976) (lf 12282405043) (lf 12282405043)) (node (lf 122609976533143) (lf 17046683720) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975162455) (lf 9003056017858387312648) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5704687637) (lf 131948912115747) (lf 8707908152260916215888) (lf 5704687637)) (node (lf 1564861) (lf 9371729710346070769708) (lf 1564861) (lf 1564861)) (node (lf 15101305041) (lf 936833943771676680) (lf 15101305041) (lf 15101305041)) (node (lf 3285391) (lf 747675607227482126) (lf 3285391) (lf 3285391))) (node (node (lf 1335331) (lf 774698308798349328) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 9371810776238875213870) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 1130511269750145062) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 7231862349700968775702) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764917767) (lf 3506559) (lf 891803990382542886) (lf 4764917767)) (node (lf 15772000427) (lf 810734802398773278) (lf 15772000427) (lf 15772000427)) (node (lf 53331750363153) (lf 12214796342) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107217) (lf 6124994647185017716744) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1171471) (lf 810743601377476654) (lf 936857579513495608) (lf 1171471)) (node (lf 99517816152213) (lf 819747495990444072) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120967253) (lf 13691191372) (lf 8120967253) (lf 8120967253)) (node (lf 66528440393833) (lf 7674521151578461880332) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10256777044238822162438) (lf 983107) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559221) (lf 7527136367765052981292) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 891797947766325260) (lf 1892515) (lf 1892515)) (node (lf 3162383) (lf 7305793436785970806798) (lf 3162383) (lf 3162383))) (node (node (lf 95119098552453) (lf 7822239221555506102288) (lf 95119098552453) (lf 95119098552453)) (node (lf 126458200121538) (lf 8265096203806836424750) (lf 126458200121538) (lf 126458200121538)) (node (lf 1080992019110461608) (lf 15838961772) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3178821) (lf 882787994900561942) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 7231871364596804927524) (lf 1138821)) (node (lf 100617059377319) (lf 7822338300747308433424) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047094345) (lf 864790092555223092) (lf 7047094345) (lf 7047094345)) (node (lf 110016382146554406048989228) (lf 1130512371275055172) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 79791760605864921497911300) (lf 89619862323216) (lf 13959299128) (lf 79791760605864921497911300)) (node (lf 1062944631225090188) (lf 1080950779504295966) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 8855355995265201438784) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 114358336749576) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224988445433233416) (lf 1080962877555081268) (lf 8560226106682844512324) (lf 1224988445433233416)) (node (lf 93696104730989123407855638) (lf 112161460944936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 8265105231896812109908) (lf 1728715) (lf 1728715)) (node (lf 1720444884563640382) (lf 140746884055052) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10134659209) (lf 6420178585559972954128) (lf 10134659209) (lf 10134659209)) (node (lf 12819292319) (lf 131952938975276) (lf 12819292319) (lf 12819292319)) (node (lf 15638241477) (lf 1130511268542185492) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 7231862348601457147924) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3178861) (lf 882795691481956388) (lf 2483101701)) (node (lf 57727112241189) (lf 6641584558137745408030) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124497688531386380) (lf 139650057355316) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129856897071) (lf 1130538759688732742) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 13624254603) (lf 1144003926154002462) (lf 135253218738246) (lf 13624254603)) (node (lf 131403384938639) (lf 954849990474891294) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098995421161226388) (lf 1144019866925072448) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 134706416615636) (lf 1153029265873731592) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1543675923) (lf 13087801408) (lf 8781587036667273412678) (lf 1543675923)) (node (lf 35737953558569) (lf 9371909852132142661672) (lf 35737953558569) (lf 35737953558569)) (node (lf 8523603999) (lf 1130484879457419272) (lf 8523603999) (lf 8523603999)) (node (lf 141304291786976) (lf 7305577264003856629774) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 10671546511) (lf 92368640737296) (lf 10671546511) (lf 10671546511)) (node (lf 581699) (lf 819750794525327406) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 1107970730551590934) (lf 7986798663) (lf 7986798663)) (node (lf 3457321) (lf 9002893894868871446548) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 9076843009546522525732) (lf 13221666949)) (node (lf 127554691580068) (lf 9371720695450234617886) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707800064226900869260) (lf 963870381587365942) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144046262788374702) (lf 630578718380752904) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 112709673787531) (lf 918828892922937388) (lf 134156391448686) (lf 112709673787531)) (node (lf 16308953267) (lf 783718698971414568) (lf 16308953267) (lf 16308953267)) (node (lf 999917328870719638) (lf 1008923970718318664) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310421687) (lf 9003074032256896827400) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117110136283283) (lf 1008918477656555596) (lf 1153049061915164752) (lf 117110136283283)) (node (lf 2056381) (lf 7822230229749414133804) (lf 2056381) (lf 2056381)) (node (lf 843877) (lf 1130533257969762312) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 9529917454) (lf 3350935) (lf 3350935))) (node (node (lf 417827) (lf 7822203192758487072784) (lf 417827) (lf 417827)) (node (lf 125907840311429) (lf 95665565270062) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642281) (lf 1130534359494672422) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 9076536757075279380502) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 10939727939) (lf 7674728331454972461094) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 100066161770526) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353741) (lf 8855401025763917086774) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347177) (lf 8707538817509052563464) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9961448974183116652550) (lf 11678277678) (lf 140750776483896) (lf 9961448974183116652550)) (node (lf 134702322458773) (lf 819747499211669544) (lf 134702322458773) (lf 134702322458773)) (node (lf 1549291054145634376) (lf 963882478497087564) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 66528440295481) (lf 7231862344203410636812) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429642899) (lf 116559172272212) (lf 14429642899) (lf 14429642899)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 140747891376140) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 7674737325460087685134) (lf 3457297) (lf 3457297))) (node (node (lf 99517413499013) (lf 9371765723749927010320) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 9371909855430677545006) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957033566376) (lf 16375832692) (lf 131957033566376) (lf 131957033566376)) (node (lf 3342661) (lf 1107967979624529942) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 9002758795676143108132) (lf 1138823)) (node (lf 127005875314855) (lf 116557896908816) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328511995280900106) (lf 1080962874132201524) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057823949) (lf 1130531062973005892) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731907719) (lf 783715955963707422) (lf 16509747256) (lf 9731907719)) (node (lf 1433647) (lf 8265060166213724373022) (lf 1433647) (lf 1433647)) (node (lf 7852433477) (lf 123158187999296) (lf 7852433477) (lf 7852433477)) (node (lf 66528306159669) (lf 17180983304) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1225023080250834952) (lf 107214598111286) (lf 9076734940747651481668) (lf 1225023080250834952)) (node (lf 105015642742935) (lf 116559507521576) (lf 105015642742935) (lf 105015642742935)) (node (lf 1663131) (lf 8855446078252865290324) (lf 1663131) (lf 1663131)) (node (lf 141304358953151) (lf 7674737324360576057356) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1302683) (lf 711647910793822224) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 8265096202707324796972) (lf 17114325151) (lf 17114325151)) (node (lf 15906676901) (lf 747682760361295894) (lf 15906676901) (lf 15906676901)) (node (lf 3490079) (lf 7231871355800711905300) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3211631) (lf 140748494667812) (lf 4630618117)) (node (lf 31338833158153) (lf 92369580261406) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871749) (lf 9371954894725486215220) (lf 130305886871749) (lf 130305886871749)) (node (lf 110621361578709332567834670) (lf 1130531063778312272) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7453250302387237781643) (lf 819747502097350696) (lf 130855843250256) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 9371909846634584522782) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7986667591) (lf 1080976068271767624) (lf 7986667591) (lf 7986667591)) (node (lf 1103514964915290292) (lf 9002902895471056437256) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12013723795) (lf 1144019869408149568) (lf 9003056051943247773766) (lf 12013723795)) (node (lf 66524816023605) (lf 1080956277599633448) (lf 66524816023605) (lf 66524816023605)) (node (lf 17114587351) (lf 1130494775062216712) (lf 17114587351) (lf 17114587351)) (node (lf 1157564758318907584) (lf 6125057700878335901710) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1581215) (lf 756683910288834576) (lf 1581215) (lf 1581215)) (node (lf 1663171) (lf 7896026214343152943150) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 16845668388) (lf 16577798375) (lf 16577798375)) (node (lf 3457325) (lf 8560226080294565445652) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006706695) (lf 3416479) (lf 108862791794726) (lf 1006706695)) (node (lf 127554691563656) (lf 8855220868584682405918) (lf 127554691563656) (lf 127554691563656)) (node (lf 1712209) (lf 112162400469046) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 8559919828922833928200) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112711552868493) (lf 963864889196724268) (lf 17181884534) (lf 112711552868493)) (node (lf 31339638579237) (lf 783718702192640040) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 1144037459110920264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 1153056753664835592) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117110136283269) (lf 14227767331) (lf 1153051262549065832) (lf 117110136283269)) (node (lf 2056383) (lf 7084369473998944649260) (lf 2056383) (lf 2056383)) (node (lf 1892581) (lf 140747891343368) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 127552879132686) (lf 3514795) (lf 3514795))) (node (node (lf 1466531) (lf 810727102596153360) (lf 1466531) (lf 1466531)) (node (lf 1026937276495052932) (lf 8265060175009817395246) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205487820840) (lf 13154607172) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3350935) (lf 7305658333195195957270) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 810737552788455440) (lf 8560181054193896308774) (lf 13355835527)) (node (lf 59926403964941) (lf 9371765731446508404766) (lf 59926403964941) (lf 59926403964941)) (node (lf 131956429430988) (lf 1008906380142968886) (lf 131956429430988) (lf 131956429430988)) (node (lf 1153054011731837160) (lf 8707601867903835865096) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 96217938911367) (lf 95668451344430) (lf 140751447654456) (lf 96217938911367)) (node (lf 1098977826827436180) (lf 7822284270745919422504) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1549304248956256328) (lf 14228062292) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 8121131065) (lf 7231871351402665394188) (lf 8121131065) (lf 8121131065))) (node (node (lf 12282159239) (lf 117658683899990) (lf 12282159239) (lf 12282159239)) (node (lf 8523358271) (lf 954857684640268332) (lf 8523358271) (lf 8523358271)) (node (lf 7315726437) (lf 10403037198) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 9076734911060837531662) (lf 3293461) (lf 3293461))) (node (node (lf 8412526040113757855906) (lf 7822284257551779889168) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 1144009971320422446) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 2097307) (lf 16040960235) (lf 16040960235)) (node (lf 3293511) (lf 9076680872263355498518) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3457357) (lf 8560226081394077073430) (lf 155653)) (node (lf 30239724216359) (lf 954842291477479440) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 7896026217641687826484) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 138001997414456) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1122313) (lf 918823943845543952) (lf 1153035864956862502) (lf 1122313)) (node (lf 130303739125925) (lf 8265006123018195828766) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080987069898653840) (lf 12885491776) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7986913395) (lf 7674593206973476683784) (lf 7986913395) (lf 7986913395))) (node (node (lf 783713206245908614) (lf 918833290969448500) (lf 140753863868472) (lf 783713206245908614)) (node (lf 31339772698647) (lf 11274879016) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810635) (lf 139652339056726) (lf 1810635) (lf 1810635)) (node (lf 2056427) (lf 114358605185036) (lf 2056427) (lf 2056427))) (node (node (lf 118209782145171) (lf 123158389522528) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341871) (lf 8265060173910305767468) (lf 8523341871) (lf 8523341871)) (node (lf 7315693637) (lf 1098963530759962638) (lf 7315693637) (lf 7315693637)) (node (lf 3326231) (lf 82473304375316) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3309923) (lf 114360215797796) (lf 1335435)) (node (lf 8486322024707362447522) (lf 139647641436176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1679437) (lf 8265060178308352278580) (lf 1679437) (lf 1679437)) (node (lf 1080994218402152620) (lf 140750642962500) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11342585993) (lf 10603749406) (lf 134153572876356) (lf 11342585993)) (node (lf 11142328842320922066958) (lf 123155906297886) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 117112149942421) (lf 8265096213702441074752) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528306044981) (lf 140746615619592) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14026940559) (lf 1080963977066709046) (lf 9003074065242245660740) (lf 14026940559)) (node (lf 1107989974220161174) (lf 139649252048936) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123160135106764) (lf 1080981566367072342) (lf 123160135106764) (lf 123160135106764)) (node (lf 9445881521099733975230) (lf 9076734909961325903884) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2326540) (lf 9371657637358869921808) (lf 2326540) (lf 2326540)) (node (lf 21475369022) (lf 1008900882584829996) (lf 21475369022) (lf 21475369022)) (node (lf 7449944167) (lf 137998776074262) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 127553281785876) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 1153029267752779812) (lf 10000343173)) (node (lf 10920940896786378440712) (lf 6715389548831227346974) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 121510062301325) (lf 105565330604086) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192058031) (lf 1130537662458789992) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3020038157) (lf 1008913530189774888) (lf 130857453863016) (lf 3020038157)) (node (lf 3557187603) (lf 9372026940224896368670) (lf 3557187603) (lf 3557187603)) (node (lf 118211661586583) (lf 15033172040) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440148023) (lf 9076734907762302648328) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3556941843) (lf 1597512) (lf 9076897071433748742214) (lf 3556941843)) (node (lf 516139) (lf 7822203208151649861676) (lf 516139) (lf 516139)) (node (lf 141302345490641) (lf 882790748243132424) (lf 141302345490641) (lf 141302345490641)) (node (lf 3219847) (lf 8560027918612425900046) (lf 3219847) (lf 3219847))) (node (node (lf 1843345) (lf 7084324422609508073488) (lf 1843345) (lf 1843345)) (node (lf 97926681115943860034904130) (lf 105564793733166) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911015) (lf 16845684774) (lf 16040911015) (lf 16040911015)) (node (lf 3309875) (lf 6125057705276382412822) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617368583) (lf 3359103) (lf 135251071254566) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 7822230222052832739358) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395921) (lf 117659958689846) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657386792662138960) (lf 8707502788712033533960) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 918828891648401546) (lf 94568939716652) (lf 1098986069003108408) (lf 918828891648401546)) (node (lf 64324987297813) (lf 8264952085320225423400) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120967255) (lf 117661435084876) (lf 8120967255) (lf 8120967255)) (node (lf 1112522164304265398) (lf 82472767504396) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 30238650327047) (lf 15033172035) (lf 1153056760912593012) (lf 30238650327047)) (node (lf 2056363) (lf 819749698234925100) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 10403020812) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 891790796243009550) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414891845003001860) (lf 819734301850910736) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 11677925422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404841) (lf 16846028880) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506497) (lf 127553416003606) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 9076897045045469675542) (lf 155659)) (node (lf 88859811084653856798556166) (lf 79172890853392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 105565196386356) (lf 7047028805) (lf 7047028805)) (node (lf 7584194637) (lf 138005084799032) (lf 7584194637) (lf 7584194637))) (node (node (lf 40134926016521) (lf 1008895936393117712) (lf 1153049059096592422) (lf 40134926016521)) (node (lf 130303739076749) (lf 10603790366) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309199059) (lf 1144019866924679232) (lf 16309199059) (lf 16309199059)) (node (lf 16443662515) (lf 9127264264) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898509) (lf 963869287243235380) (lf 9002902928456405270596) (lf 44531361898509)) (node (lf 65424633258007) (lf 1080956277062434856) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827019) (lf 16107110512) (lf 1827019) (lf 1827019)) (node (lf 25502318700) (lf 936825693676175372) (lf 25502318700) (lf 25502318700))) (node (node (lf 118209782145159) (lf 139648916504696) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575583) (lf 116559775957036) (lf 12953575583) (lf 12953575583)) (node (lf 6778560549) (lf 16845537300) (lf 6778560549) (lf 6778560549)) (node (lf 3473693) (lf 6125057704176870785044) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3260777) (lf 134151425392676) (lf 1089541)) (node (lf 1384489) (lf 1008885489422041104) (lf 1384489) (lf 1384489)) (node (lf 59928820162573) (lf 123157382692916) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080994217999302828) (lf 1044943975603830854) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 2885787659) (lf 1008913529518686238) (lf 129755660517446) (lf 2885787659)) (node (lf 131403384971431) (lf 7896161313535881281566) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269653364932) (lf 1008911877701107776) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434528969722038816768052) (lf 8707745983091911983112) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14026940553) (lf 105557948629027) (lf 1153056757691367492) (lf 14026940553)) (node (lf 35737953558581) (lf 954855488033030184) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338079) (lf 1144037459111116896) (lf 6510338079) (lf 6510338079)) (node (lf 141304358904001) (lf 6051198666989325418510) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1288081172555022350) (lf 6715371526736136437776) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 140750441922748) (lf 98967723868206) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986864231) (lf 1130531059885998102) (lf 7986864231) (lf 7986864231)) (node (lf 3260711) (lf 936830091722686484) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3342711) (lf 1153030367264423972) (lf 11074117765)) (node (lf 128104447402121) (lf 7822194193255813709854) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886822541) (lf 864791192066850870) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144046262788374758) (lf 1130538762775740532) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5167751181) (lf 819749701120606252) (lf 130857722298476) (lf 5167751181)) (node (lf 12148170899) (lf 8264916056523206393896) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068439) (lf 963886874261880904) (lf 135804653068439) (lf 135804653068439)) (node (lf 69826975031351) (lf 9076842994153359736840) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10182981059645083369476) (lf 10939727944) (lf 8781695128555888640080) (lf 10182981059645083369476)) (node (lf 1548467) (lf 810742495758942252) (lf 1548467) (lf 1548467)) (node (lf 17248821469) (lf 1130517864806744072) (lf 17248821469) (lf 17248821469)) (node (lf 3293443) (lf 7305658328797149446158) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 9371720687753653223440) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 11677532206) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 1130512369261789222) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178809) (lf 7305649325995941199894) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4765048839) (lf 3539327) (lf 936839987327336486) (lf 4765048839)) (node (lf 11745452171) (lf 9371756724247253647390) (lf 11745452171) (lf 11745452171)) (node (lf 62127843385361) (lf 8265096208204882935862) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363561) (lf 7231799291609604079624) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 25840603766799) (lf 819750800632234030) (lf 1044943972181000248) (lf 25840603766799)) (node (lf 134702322573477) (lf 100066832859176) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120868937) (lf 139651667968076) (lf 8120868937) (lf 8120868937)) (node (lf 8121147509) (lf 6125057699778824273932) (lf 8121147509) (lf 8121147509))) (node (node (lf 84023517546408279781031942) (lf 963886879429279828) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559213) (lf 105564659515436) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 1044920335097200652) (lf 1990891) (lf 1990891)) (node (lf 3244303) (lf 7674728318260832927758) (lf 3244303) (lf 3244303))) (node (node (lf 125905692598437) (lf 7896026197850478526480) (lf 125905692598437) (lf 125905692598437)) (node (lf 117661100425350) (lf 8855392014166615818286) (lf 117661100425350) (lf 117661100425350)) (node (lf 1080992019110461608) (lf 16846258284) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3195205) (lf 891795194289520662) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 7305658340891777351716) (lf 1204357)) (node (lf 96218610196615) (lf 8855355968876922372112) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436416009) (lf 918833285130944564) (lf 5436416009) (lf 5436416009)) (node (lf 132507057873101) (lf 936856485035114564) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9740205152082650513412) (lf 1144003925214478352) (lf 15570108472) (lf 9740205152082650513412)) (node (lf 1062952877763674252) (lf 86869472247838) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309182611) (lf 918839885153534016) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 127552476479496) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389073414974177288) (lf 98966986227764) (lf 8707800059272789360708) (lf 10035389073414974177288)) (node (lf 100617327796375) (lf 7822338313941447966760) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056403) (lf 8855401042256591503444) (lf 2056403) (lf 2056403)) (node (lf 1720444884563509310) (lf 7305793435686459179020) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1237129) (lf 6641539514444890226704) (lf 1237129) (lf 1237129)) (node (lf 17114325175) (lf 11543707692) (lf 17114325175) (lf 17114325175)) (node (lf 15638241445) (lf 1130531059751780372) (lf 15638241445) (lf 15638241445)) (node (lf 3408159) (lf 7305649324896429572116) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 891802890870915108) (lf 4630585349)) (node (lf 31338833174537) (lf 6715371534432717832222) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724082885) (lf 8265096207105371308084) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574767) (lf 140750777180230) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11476787339) (lf 774711505823563816) (lf 17181491270) (lf 11476787339)) (node (lf 855780147877691534) (lf 9371900839435329765406) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002017000365523092) (lf 13690830920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706416615604) (lf 7674737322161552801800) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 3422724115) (lf 1008911880586788928) (lf 9002947965552190685254) (lf 3422724115)) (node (lf 66524816023607) (lf 8855446054063609479208) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101321431) (lf 1130485978969063432) (lf 15101321431) (lf 15101321431)) (node (lf 141304291786944) (lf 6051207674188580175886) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 12819095695) (lf 7822176171160722800656) (lf 12819095695) (lf 12819095695)) (node (lf 614467) (lf 7527091332868290822190) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 1130538756467507222) (lf 7986798631) (lf 7986798631)) (node (lf 3162411) (lf 7674737328758622568468) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 1153049058962374692) (lf 13221798021)) (node (lf 1044928033423917192) (lf 95668115193886) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898132620) (lf 1008906378532159542) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144046262788341934) (lf 7231754255613330292744) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 112711552835723) (lf 918841537910636588) (lf 17181818990) (lf 112711552835723)) (node (lf 16308920467) (lf 95668786282536) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568553951382) (lf 117655797940296) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805995245751) (lf 1153051256106614792) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12147925125) (lf 1008918479804039244) (lf 9076897076931306881104) (lf 12147925125)) (node (lf 1564851) (lf 8264952087519248678956) (lf 1564851) (lf 1564851)) (node (lf 827427) (lf 1130534357481406472) (lf 827427) (lf 827427)) (node (lf 3416479) (lf 107761669537806) (lf 3416479) (lf 3416479))) (node (node (lf 1351843) (lf 783705508053106704) (lf 1351843) (lf 1351843)) (node (lf 1026937276964839618) (lf 1144009971320029230) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129453998121) (lf 1130538757541249062) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391803) (lf 91269531746326) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 734173610343907344) (lf 8560172046994641551398) (lf 13355786375)) (node (lf 1417261) (lf 7896026205547059920926) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 963870383869182006) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856721) (lf 1153003977105915912) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 96216999387275) (lf 954858784151683107) (lf 1044949469739221048) (lf 96216999387275)) (node (lf 846776247694688404) (lf 9371765736944066543656) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1549304248956272724) (lf 1008918474770874444) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121147449) (lf 7305649320498383061004) (lf 8121147449) (lf 8121147449))) (node (node (lf 10671546503) (lf 116561319755860) (lf 10671546503) (lf 10671546503)) (node (lf 4362592311) (lf 864785694508711980) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 140754333827084) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 8560181040999756775438) (lf 3178773) (lf 3178773))) (node (node (lf 125906229502117) (lf 864770298124697616) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 8855446057362144362542) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 16846323828) (lf 7449976939) (lf 7449976939)) (node (lf 3162439) (lf 140747555143702) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 9076545771971115532324) (lf 1204359)) (node (lf 100617059360903) (lf 117657408552976) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772262603) (lf 98964100153396) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823917) (lf 1130533261996294212) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11342520455) (lf 810737553727979550) (lf 2097208) (lf 11342520455)) (node (lf 61026049810471) (lf 918821193455861790) (lf 61026049810471) (lf 61026049810471)) (node (lf 5704818709) (lf 131954281152576) (lf 5704818709) (lf 5704818709)) (node (lf 7852679221) (lf 882780298319167496) (lf 7852679221) (lf 7852679221))) (node (node (lf 79724190736521) (lf 954863187500105782) (lf 1153035866970128452) (lf 79724190736521)) (node (lf 135802505322663) (lf 117659019165736) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956932425629850) (lf 1008922872817385556) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358887647) (lf 8560181039900245147660) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1269907) (lf 7526983229984559317008) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 8855392013067104190508) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 1130494776001740822) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 7305658332095684329492) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 7305793448880598712356) (lf 2483200005)) (node (lf 57728185999397) (lf 7895963155152276619294) (lf 57728185999397) (lf 57728185999397)) (node (lf 112713566560397) (lf 1080962874669400116) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143666995246) (lf 1130538760359821392) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1155085) (lf 92369916067880) (lf 134154378182736) (lf 1155085)) (node (lf 1071961176664227982) (lf 8855446048566051340318) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839052823) (lf 112158239719496) (lf 5839052823) (lf 5839052823)) (node (lf 134705476960436) (lf 1153030365385375752) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 14161207443) (lf 112155286896675) (lf 9076843028238220197958) (lf 14161207443)) (node (lf 66524279119913) (lf 1144006672785539112) (lf 66524279119913) (lf 66524279119913)) (node (lf 14967038111) (lf 10402988040) (lf 14967038111) (lf 14967038111)) (node (lf 141303352131776) (lf 90169483231246) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1843359) (lf 9371702673355143708688) (lf 1843359) (lf 1843359)) (node (lf 1728707) (lf 8264961095818015064110) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 137999715598372) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 9002947938064399990804) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543577607) (lf 3441021) (lf 114360350015526) (lf 1543577607)) (node (lf 1400875) (lf 783713204634501150) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 7822338321638029361206) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 8707493781512778776584) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112711552835717) (lf 1008900885470511148) (lf 891820483057057848) (lf 112711552835717)) (node (lf 64324987412501) (lf 6715425583125804515368) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510272597) (lf 131949449314376) (lf 6510272597) (lf 6510272597)) (node (lf 135805189939383) (lf 6051171644292049518604) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 954862087049461892) (lf 14227767363) (lf 1153052362060709992) (lf 954862087049461892)) (node (lf 1466539) (lf 819749695013699628) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 140754333794312) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 134149948997646) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 7527082309176361648144) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 116559910174766) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807456308923179341512744) (lf 16845930564) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375425) (lf 8560036930209727168534) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 819744752043212816) (lf 9002902911963730853926) (lf 11208417415)) (node (lf 59926403915789) (lf 864777994706092062) (lf 59926403915789) (lf 59926403915789)) (node (lf 123159329734800) (lf 9371954895824997842998) (lf 123159329734800) (lf 123159329734800)) (node (lf 1085498367919587536) (lf 9002749773083725561864) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6420178585566483398790) (lf 1144009973803499566) (lf 1099005860212703288) (lf 6420178585566483398790)) (node (lf 9002857884217955877012) (lf 8265006128515753967656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778315) (lf 139652204838996) (lf 778315) (lf 778315)) (node (lf 8121032761) (lf 7674593209172499939340) (lf 8121032761) (lf 8121032761))) (node (node (lf 14429642887) (lf 1144031964036055126) (lf 14429642887) (lf 14429642887)) (node (lf 4228309039) (lf 94566053642284) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 16845488142) (lf 7852597349) (lf 7852597349)) (node (lf 3162391) (lf 1153035863346249742) (lf 3162391) (lf 3162391))) (node (node (lf 8412490009117514285188) (lf 864770301345923088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416071) (lf 819754093060210740) (lf 5436416071) (lf 5436416071)) (node (lf 15906726091) (lf 2097403) (lf 15906726091) (lf 15906726091)) (node (lf 3162443) (lf 1153029266813255702) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155655) (lf 3178833) (lf 1153035863883120662) (lf 155655)) (node (lf 30239724199943) (lf 963849490866438160) (lf 30239724199943) (lf 30239724199943)) (node (lf 5436416069) (lf 8264961099116549947444) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 114359611818040) (lf 1941613) (lf 1941613))) (node (node (lf 22541129293831) (lf 10939924496) (lf 8707908129171172032550) (lf 22541129293831)) (node (lf 130303739125901) (lf 8855301933377975222302) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 954868679756546112) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 8707610875103090622472) (lf 7718199347) (lf 7718199347))) (node (node (lf 783713206178758790) (lf 12080930868) (lf 7674737355146901635140) (lf 783713206178758790)) (node (lf 65424767508519) (lf 954855485617012776) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056413) (lf 131956428636256) (lf 2056413) (lf 2056413)) (node (lf 25502318700) (lf 135249326424076) (lf 25502318700) (lf 25502318700))) (node (node (lf 100615985488007) (lf 1144037461594194016) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341855) (lf 8855355984270085161004) (lf 8523341855) (lf 8523341855)) (node (lf 7315693605) (lf 1130493676355878932) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 7231799298206673846292) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3342691) (lf 127554355527716) (lf 1597579)) (node (lf 8486285992611741450374) (lf 954842293893496848) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551710733) (lf 918833288083767348) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855504637150434525356) (lf 140754334285892) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 756683911430455428) (lf 13087522846) (lf 17181474884) (lf 756683911430455428)) (node (lf 11142328850567594852366) (lf 131951999451166) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134705007206597) (lf 954868682172563520) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528305913909) (lf 7305793433487435923464) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731940489) (lf 100063611633699) (lf 1153051260133146692) (lf 9731940489)) (node (lf 1107986125593821334) (lf 7896161319033439420456) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826911) (lf 1144031961552978006) (lf 1826911) (lf 1826911)) (node (lf 9445881521099197104318) (lf 1153035863212032012) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 19059081228) (lf 6346436645261274316816) (lf 19059081228) (lf 19059081228)) (node (lf 21475369016) (lf 9371954890327439704108) (lf 21475369016) (lf 21475369016)) (node (lf 7986815079) (lf 1130511268676403222) (lf 7986815079) (lf 7986815079)) (node (lf 3162407) (lf 134150351650836) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3195253) (lf 8560181053094384680996) (lf 11074084997)) (node (lf 10920940896786378424328) (lf 7084324430306089467934) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 130306155323533) (lf 7822284278442500816950) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203907735727) (lf 140753058881640) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5167521805) (lf 1080956280485314600) (lf 134155988795496) (lf 5167521805)) (node (lf 7717953587) (lf 1144001175227400222) (lf 7717953587) (lf 7717953587)) (node (lf 135804116164759) (lf 16107044936) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975260759) (lf 1153035862943596552) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5704425491) (lf 116553870278691) (lf 1153055658313941062) (lf 5704425491)) (node (lf 417835) (lf 8264925065921484406828) (lf 417835) (lf 417835)) (node (lf 15101321425) (lf 1130511267736879112) (lf 15101321425) (lf 15101321425)) (node (lf 3227907) (lf 9076536752677232869390) (lf 3227907) (lf 3227907))) (node (node (lf 1843393) (lf 94567664025616) (lf 1843393) (lf 1843393)) (node (lf 97926090784102505085681668) (lf 8265006131814288850990) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781959) (lf 91269867438118) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 90170020102166) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764852231) (lf 3383707) (lf 17181229094) (lf 4764852231)) (node (lf 11745468587) (lf 7896017198347805163550) (lf 11745468587) (lf 11745468587)) (node (lf 62127843418129) (lf 123157516910646) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107241) (lf 1152999579059339272) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 918828891447050372) (lf 1144008871808172067) (lf 1107993268392067128) (lf 918828891447050372)) (node (lf 11363716797751741530148) (lf 810740299956912168) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8120885321) (lf 123158993305676) (lf 8120885321) (lf 8120885321)) (node (lf 1144050110474928310) (lf 7231799293808627335180) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 47830836371463) (lf 15033983072) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056347) (lf 9371765739143089799212) (lf 2056347) (lf 2056347)) (node (lf 1990887) (lf 16845471756) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 936826793187803150) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414894044026257412) (lf 7527091316375616405520) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504384708614) (lf 139649654702126) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789388457) (lf 15570526312) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522881) (lf 135249997512726) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 91270471270436) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1143993478645612560) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899512329) (lf 7822284277342989189172) (lf 4899512329) (lf 4899512329)) (node (lf 7584194605) (lf 138005219033144) (lf 7584194605) (lf 7584194605))) (node (node (lf 9740061023700435124228) (lf 1008913528579162128) (lf 13153894456) (lf 9740061023700435124228)) (node (lf 846771849111306380) (lf 954849988058873886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916691) (lf 112163071557696) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 107761266884616) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361898505) (lf 1008905283517022260) (lf 9076689904751377694788) (lf 44531361898505)) (node (lf 65424633159703) (lf 92367030386728) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056415) (lf 139654083887216) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 1044912086343680012) (lf 2089087) (lf 2089087))) (node (node (lf 7896026205551422750854) (lf 6198817656675055681552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114341567) (lf 117659287601196) (lf 17114341567) (lf 17114341567)) (node (lf 15906709733) (lf 85222083723284) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 90169885884436) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3309929) (lf 135250937036836) (lf 872488965)) (node (lf 31338833174565) (lf 1080943083460100112) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 131953475846196) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1130531063107223622) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 1080953531370700830) (lf 130855172161606) (lf 9597722763)) (node (lf 131403384971407) (lf 8265096195010743402526) (lf 131403384971407) (lf 131403384971407)) (node (lf 990909030104334484) (lf 1080969471739166784) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 134706483601589) (lf 9002893888271801679880) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 936828446616682632) (lf 105564055601216) (lf 8560226107782356140102) (lf 936828446616682632)) (node (lf 31339772813353) (lf 8265105207707556298792) (lf 31339772813353) (lf 31339772813353)) (node (lf 8523604055) (lf 1144046255204139120) (lf 8523604055) (lf 8523604055)) (node (lf 141304358772929) (lf 6124985643284297842702) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1288081174635470870) (lf 7084306408210998558736) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1597507) (lf 8264952088618760306734) (lf 1597507) (lf 1597507)) (node (lf 7449927751) (lf 1071941933532561430) (lf 7449927751) (lf 7449927751)) (node (lf 3309863) (lf 140747420925972) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 8707908128071660404772) (lf 13221601413)) (node (lf 128104447385737) (lf 8264916051025648255006) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132676) (lf 9371810780636921724982) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9372026984762366017710) (lf 140754334695542) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 81000834017446539126980612) (lf 864785697394393132) (lf 135255768875116) (lf 81000834017446539126980612)) (node (lf 16308936883) (lf 774711502937882664) (lf 16308936883) (lf 16308936883)) (node (lf 135804116066455) (lf 116556286296136) (lf 135804116066455) (lf 135804116066455)) (node (lf 113038991888536552793096246) (lf 1153049057083326472) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12147925139) (lf 139651063988296) (lf 9003056057440805912656) (lf 12147925139)) (node (lf 1548459) (lf 7527082324569524437036) (lf 1548459) (lf 1548459)) (node (lf 17248821457) (lf 1044920334828765192) (lf 17248821457) (lf 17248821457)) (node (lf 3318163) (lf 8560036925811680657422) (lf 3318163) (lf 3318163))) (node (node (lf 319523) (lf 783705504831881232) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 963865983540854830) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 1130531060959739942) (lf 1908841) (lf 1908841)) (node (lf 3211577) (lf 8560027923010472411158) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9597689991) (lf 98966985793588) (lf 1044926379994841126) (lf 9597689991)) (node (lf 15772016811) (lf 7084369466302363254814) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192721) (lf 8855392018564662329398) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074449) (lf 7305586267904576503816) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 25840603750411) (lf 864786796906020910) (lf 1062958370958917688) (lf 25840603750411)) (node (lf 103915996881045) (lf 7822239234749645635624) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120967241) (lf 8265096220299510841420) (lf 8120967241) (lf 8120967241)) (node (lf 66528440393785) (lf 90169349013516) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10671546515) (lf 1008922875703066708) (lf 10671546515) (lf 10671546515)) (node (lf 12685058221) (lf 7822284272944942678060) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 1130531059214909452) (lf 1925315) (lf 1925315)) (node (lf 3326223) (lf 8560172033800502018062) (lf 3326223) (lf 3326223))) (node (node (lf 99517145063557) (lf 8855256889685120040976) (lf 99517145063557) (lf 99517145063557)) (node (lf 126457193447558) (lf 954858786567913518) (lf 126457193447558) (lf 126457193447558)) (node (lf 128108541542568) (lf 15973179502) (lf 128108541542568) (lf 128108541542568)) (node (lf 3260741) (lf 936831191234314262) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 8560036937906308562980) (lf 1335429)) (node (lf 127005338443943) (lf 918813496874467344) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874249) (lf 12080185396) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873069) (lf 1130517868833275972) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9740205152083120300038) (lf 756694358199435294) (lf 15972810808) (lf 9740205152083120300038)) (node (lf 8707709974640019669132) (lf 1144001175227007006) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8929188018558074372242) (lf 116561118134336) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 130851011411976) (lf 2007157) (lf 2007157))) (node (node (lf 1225023080250851340) (lf 1144013272338382900) (lf 8781587035567761784900) (lf 1225023080250851340)) (node (lf 135801968418983) (lf 8265060171711282511912) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728667) (lf 963886876543598676) (lf 1728667) (lf 1728667)) (node (lf 1720444884026638398) (lf 7674728317161321299980) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1220745) (lf 6715326490739862650896) (lf 1220745) (lf 1220745)) (node (lf 12819226783) (lf 139649520484396) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 1130533258775068692) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 8560027921910960783380) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3342701) (lf 1098968476816965668) (lf 1409392645)) (node (lf 57728185999399) (lf 7084306415907579953182) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306155323595) (lf 954862085102796852) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438324271) (lf 140754334302278) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13624270987) (lf 783718705078321192) (lf 127557308317776) (lf 13624270987)) (node (lf 1071961176664260774) (lf 8265105202209998159902) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653250196) (lf 954875276826345544) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 134706416484532) (lf 8560181037701221892104) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 12013707411) (lf 1008913531800387648) (lf 1153035867104346182) (lf 12013707411)) (node (lf 66524279136297) (lf 1008898683561574440) (lf 66524279136297) (lf 66524279136297)) (node (lf 17114603743) (lf 1130493675550572552) (lf 17114603743) (lf 17114603743)) (node (lf 141304291655872) (lf 82472901722126) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 8191210140077751713934) (lf 8264898028930557345808) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 100067235512366) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 747687708499165220) (lf 6912794663) (lf 6912794663)) (node (lf 3309867) (lf 8560181044298291658772) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 11140530214) (lf 7231862348606289805445)) (node (lf 1044928033423917192) (lf 7895990176750040891422) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854107422429315212) (lf 100063611781174) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144045712696983726) (lf 7305541231908302716936) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95117487743109) (lf 11544059948) (lf 135256305746036) (lf 95117487743109)) (node (lf 8929043885775664726162) (lf 7822203205952626606120) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108003719927611542) (lf 1080987063388209224) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310323415) (lf 1153052355618258952) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14295408773) (lf 112158239719459) (lf 1153055658985029712) (lf 14295408773)) (node (lf 1564843) (lf 8855247897879028072492) (lf 1564843) (lf 1564843)) (node (lf 942183) (lf 1130537656016338952) (lf 942183) (lf 942183)) (node (lf 3449251) (lf 108861181181966) (lf 3449251) (lf 3449251))) (node (node (lf 1368227) (lf 6715425569931664982032) (lf 1368227) (lf 1368227)) (node (lf 954875284410613892) (lf 112161863598126) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500509225) (lf 1269816) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506491) (lf 747680005273993238) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134610055) (lf 756694357259911184) (lf 9002893904764476096550) (lf 10134610055)) (node (lf 24741897609229) (lf 8264961087021922041886) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178579089) (lf 9371909859828724056118) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419347153) (lf 90169080578056) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 96216999387271) (lf 1008901984982138926) (lf 1098992666072973368) (lf 96216999387271)) (node (lf 1098981675319574692) (lf 864783492264230952) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1549304248285167688) (lf 123159530176596) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 8121131113) (lf 9076536751577721241612) (lf 8121131113) (lf 8121131113))) (node (node (lf 12282224791) (lf 1144030864524427348) (lf 12282224791) (lf 12282224791)) (node (lf 4362592303) (lf 9371810775139363586092) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 698140415144149006) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195157) (lf 8781541969884674048014) (lf 3195157) (lf 3195157))) (node (node (lf 125906229436549) (lf 7527136352371890192400) (lf 125906229436549) (lf 125906229436549)) (node (lf 4899528773) (lf 1008901982096457774) (lf 4899528773) (lf 4899528773)) (node (lf 7315742795) (lf 16510050422) (lf 7315742795) (lf 7315742795)) (node (lf 3211591) (lf 7305793441184017317910) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 11006312484) (lf 1335431)) (node (lf 127005875364007) (lf 123154966773776) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980235) (lf 1144013269854912564) (lf 13758980235) (lf 13758980235)) (node (lf 132507057627309) (lf 1130534361507938372) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731907717) (lf 819744752982736926) (lf 108864805060676) (lf 9731907717)) (node (lf 61026049777679) (lf 9371864810638310735902) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852433429) (lf 12885884992) (lf 7852433429) (lf 7852433429)) (node (lf 8121131109) (lf 891787497708126216) (lf 8121131109) (lf 8121131109))) (node (node (lf 9731956877) (lf 963870386754863158) (lf 8707908145663846449220) (lf 9731956877)) (node (lf 135801968320663) (lf 123156577386536) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 1080980466855444564) (lf 15101305045) (lf 15101305045)) (node (lf 141304358887615) (lf 9076689873965052117004) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1269899) (lf 86871082516496) (lf 1269899) (lf 1269899)) (node (lf 175926223028280) (lf 954857687056285740) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443547813) (lf 10403102742) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 8560036929110215540756) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3342703) (lf 8560172045895129923620) (lf 4630683653)) (node (lf 57727112224777) (lf 8264898036627138740254) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510062301381) (lf 1144013269855305780) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203907735787) (lf 140754334384208) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1140957195) (lf 107213658587176) (lf 135253889826896) (lf 1140957195)) (node (lf 8781505959233624260750) (lf 1008893186003435550) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7986667543) (lf 1144026463994478664) (lf 7986667543) (lf 7986667543)) (node (lf 2023543) (lf 8560226073697495678984) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 112163272884296) (lf 1153049061244076102) (lf 14161436819)) (node (lf 66524816023593) (lf 7084333445201925619756) (lf 66524816023593) (lf 66524816023593)) (node (lf 17114587295) (lf 16845438984) (lf 17114587295) (lf 17114587295)) (node (lf 3162371) (lf 738668407972724750) (lf 3162371) (lf 3162371))) (node (node (lf 12953313425) (lf 6420241635954756255760) (lf 12953313425) (lf 12953313425)) (node (lf 1613893) (lf 819750797746552878) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 1130511269615927332) (lf 15638257831) (lf 15638257831)) (node (lf 3408175) (lf 1153035863748902932) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617319431) (lf 3473789) (lf 127554489745446) (lf 2617319431)) (node (lf 3154485291) (lf 9371729702649489375262) (lf 3154485291) (lf 3154485291)) (node (lf 62127843418185) (lf 8265060179407863906358) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 1152998479547695112) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 774698310208405636) (lf 1008913530458210348) (lf 936856480001851448) (lf 774698310208405636)) (node (lf 31339638464533) (lf 810740296735686696) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167561) (lf 1144046255204073544) (lf 5839167561) (lf 5839167561)) (node (lf 1144050111280365782) (lf 78074720927756) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1237015) (lf 14362632278) (lf 9076897090125446414440) (lf 1237015)) (node (lf 1466523) (lf 7527091331768779194412) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 1130484879725854732) (lf 1990885) (lf 1990885)) (node (lf 3383707) (lf 135249460641806) (lf 3383707) (lf 3383707))) (node (node (lf 29140078370853) (lf 98965710602256) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 117659421818926) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 13288824902) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408193) (lf 10066788374) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355901063) (lf 864780748316999696) (lf 1153030367398641702) (lf 13355901063)) (node (lf 1351104630041640972) (lf 7527136360068471586846) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 131955422757008) (lf 1080963974181027894) (lf 131955422757008) (lf 131955422757008)) (node (lf 1153054011731837136) (lf 1153011673687425032) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 711647915559436422) (lf 819754099167117364) (lf 1108013059601662008) (lf 711647915559436422)) (node (lf 1098981675319459988) (lf 8855301938875533361192) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 190221820510282) (lf 123159664394326) (lf 190221820510282) (lf 190221820510282)) (node (lf 13872496543863466164280) (lf 9395699724) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429905047) (lf 1080987066810892384) (lf 14429905047) (lf 14429905047)) (node (lf 4228309023) (lf 1144008871808401452) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 85221681070094) (lf 7047258181) (lf 7047258181)) (node (lf 3211543) (lf 1153049057485979662) (lf 3211543) (lf 3211543))) (node (node (lf 8412526037914533249156) (lf 9371810759746200797200) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453641) (lf 7527091336166825705524) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726059) (lf 107762541953080) (lf 15906726059) (lf 15906726059)) (node (lf 3244363) (lf 8560181045397803286550) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p34145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc487c480b8dfa1bd48a8474b9e961f3a27bc74b101613da394c7010e511f461ce81c88f1720f43e8400980ba01840048fe100ba017c0058fd480130444030878b2152017c030878b0012416a266c3b703aa0154015443789161472178c2ed05e20da2004c78b0212018402d8009243a3d5a004c78b00c2016c7ab82b305560a6c030878b212206447d18437213e0edc8578de10366075c18080870112042405e805901fe02dc0098023031e00242c985bf103e0f641ed82290882122c258824b215a181481182930aee0b7c13e86af1699002625c806121220edc6f08ddf0602021402c90ab0b4a1bf479988390a8e13348598009215a1664220848107ba196424c85e1243613da41cc8390a393cce1db84c7091642cc00490ad0b3211041ee483989720edc0eb85030a9610fc26884810b92196411485e104b620b42d0874b07ba202c24c84f6903f152c21f847c8f17002c21b810900be016c02c83ed877241646e18f491b8a06cc07f80b70ebe0fb4009855b099613141ec83db0a461472003c00700021e2a3bbc8550eed1d061b581c88d933d2c415463b8b4201541ec400b80b24852004c5ad001600242bd865b0bea177c4148741103e20e42ac86c90c751fc640987f09e5f170c1f94437886e0c0402e80611e5e3f8418084371e5e017402f805924023f52797c10903223cbc90e8f329e9b12748f4478b829a1e2c27b4f4b90aa1e7a799c0870112017c030805b00b23d347998f6503ae08ac24e85c50b7e3ddc7d28f749e5f016490083b9010e0224084805f00b6016400580010f4a48747978f4b1e9e12742bf86fd1f4a0f2c7a887ed0b861d141f98809097213da90ec1b302051e962de875e826f04dc1b447538ea61e9205dc19f01753e9600580010afe169437e9220886f10dc90e8fa5021206f423e521d82224872910c5df23c20f2a8f4c0c723d1487602f806100b248827d2c437010e0224084805d00be018402d805908fa485c2a7854b0a8e064485a805907720fb43af85bd1f49486e41691e3907a202a7d2c1090972133c26280c700b248747d291e30a3a486c05bc0b701fd30de1718c369f4b3e9484a90c9093a1bd48f44437a44e10da914c3b907d9489e02e805f00c2016c02c9217036605e47ab92051e9110de06284368ebf0ee41f74437822202f43af80890212017c030805924420164030805f00ba016c90b921d0a42153c2a38b792452099c21b92272379485e7f083b9242d48a602f806100b242d41dc83ef07da172c2628dc50a39489e030805906960d4c8d390b507de48962e185cb056d1d7e3af91cd821207223afc1bb021202f408891cd018a031c3af51e3a3c637e290ed1df1af51e4e0f5802a8ebf016c030805d038e017c02c875f0f26488490e84808f27071c5248b850356488c8f8475f80c2071c02f80590ebe0db43c99221a152417490ac3b924291e4e8de861f09051d7e02e805b038e292c0d587930ebe205491092238a5a2e42907d20f0f2548862a18b90a43f18bc15d521d87160db48de8677075947c68f88792a4373d7c8f1c6f10b4e478a90cc701045617142e48728a42f3f847ea92158b960fba909c5c9045148460eb822aa39b02248e683751909483e4338814a40705440ab802aa39b021c062837f06fa06ec52a837f070202f4901870106fe0dcc5258a3b06da099c8de91a90c0e298c3858aa910ba1a8c19887571bae1f1c8e6520d8ada1ad2905c2670575482629184aea40f0ee41f951efa3de150a902c3b90b960fca901c1bb155548060eb85cb045547fe24584b48ef320f43bc4835909620d28fec6890d6547ee2908450a3f34794279478b8f161dda8fbc8550fd947d62e58228a3e746b440b51f18ebe20542a151ef90b2205a8f6c7f110261e8a8f5c36d237947a60058001078e479e27b91e58fda1e2e42a88088f131f1c428878a8eab1d543c481a28e471c0439151e3801600042bf83c90bbe47863f688551055477e0cd819f01fd47761bd83851785476e2fd8624a3b31f1c428885ca3af099c15b51d58b7617a28e9c2670c4207b414845f38ab61b822f8c5f10ab617ca8e8c5670ada19328e7c55b0aba19328e6c267051e0da40ee82c105cd472e3ad8860a39302f430391bc9087170437047598eb2210a8e3c86510ad471642c91b2a3870cac8e0c35d057d46fe0ec81db06d146f61338294a3770cec60f51b9883e14728dbc06f014e004c07f51b580ee03fa8d9c6a30e1146c63ac8773022d46be3ef91ad90b61e228d5d19907411ed63a087b504c946a60f4836f051d469e1dd83bd0a39469606e81f3052d468e0a18697096146863078280a33f183c385519d8596466e133836f06d1466642c87dea32f0ddc1ba8bb28f4f16741ed46558f3a194e42987a6820b194c2b286548207040c00d8104a32b1f741d0519390da1f9e1d0875d8eba1f9a8c8c741103e15623e0c8450f811ef643387bc9083122c25846638cc61c2c420885990b621628c7c06f01fd46361bc83a5231706c48c4c7dd230f219c3c951858362460e435879b90361e6a432c86710c946061b78290a2ff0e948bec86510ce1f728bdc52d155145e61bb9177874a45d6062878f8fca06943adc75b0f1d45ce0629171834a45be08b916d8f12216c3b8516ba2d62e2406389caa2d703140668a16a2d314b48b3c379035d) (ReplayFast.packedGroup 6 0x4c7e03a875ea63b00fc951531b80ea4c662e1875ea5674acc1f148098b3220228cec39123391ec63ed87b0a5ab08dc96a5317883e1152987c5c1261d21362fd85768f0b00fc91391e125451b3e367884d0f09484e11b86f3012e49242ef431f83ae0c7c90953158e861fda951c3b10afe4a8a983c3b3260d4a0e011815c827304e428e44a989524a0a989c4bd19854c460e7829f04190f2e1d883ca841f073c10752d5839e16ac96a530f8e321b7a986c10b012508ae03e81d7063e08aa985c59723f94c260188094a60f12f41f2530580f6481a981c5fb0e321932980c5fd0a394b4e040920490ab17ec311483b89924b4a410c5f50c7a156441d885510414bfe29184b0801b00340794f998a563e623b5c8530ed54bf601181068fa7219c3e98348a5f716f435e52f98266127401f814ca5ef1a2436f52f3897a4bca1f0c3b307c14bd62b68650a5e70ecc11a85b725e60c1495c51f583ae47d225bc6cf109a1ec2259c4b30a0612da3f6c06d0fd90f6e1db83daa5e74ac41f252f18aba1942977c5bb0bd54bb6289850d09a14bae1ae82b4a5d316442f752e7869e0ad2972c55f0dbd4b8e2df824d24b54b8601f849d02660f2c0b587eb0efb214c3be45558aaa154c96ac305041d20261db92d48fdb16cc9588097839e025a27dc7ed093a215440484faa5bf17d430952dd826605aa96dc5690ad600aa96cc3b3061e4a6c95c92b1a5621fea96bc3b90b1e4b56027844d07b1112e225843d0a394b4e261851ca5a316bc1f152cf80960382966c8550fda1362965c0610b654b2618b831d06d14b1e33392c2909b1f6c426422983ae08a2962c5bd24b7164c2f74099839e017c04bc5b524b5000604b800101314b0e2fd8650a5534aa431152c1a35a1e5295fc26f06d1492e92587eca57b00d426c52bb839e16d4187820ea573073c2db820ea56f0ecc0e785b7041e0f9418084b90dc916ce1d985b309760f9295ac053033120c641887b0a52f16ac18286fd252e492495752b3a3ee1fda958c8130f5d4abe2bd85dea55b15b432b52ab8c4a4aa62b686b289b30ec42c4849b0795135e26b850b09b148560409214a54f122c26a52a58d1216742bb52a3893a0f2a3d3c3b70f4d4a860259262a53f0c3c94b48318fb620c42ed529d8f021fe294dc5b309820f923b2d28700c220bc04a83f190261d92194c5c700ea0fc2193c32706aa0ca2915c1cd24554a6635982cf0c594a5e0e79290a52b073c1838237041e49242f047ab8f561db6425876ca527073c11a820d249e0252948c5ab00d2083a1f5c3b907d51eb63d68781907a1e021f7c07b07dd0bfe0f7815b05f70bfc1a682faa51f14ac1c3928d8e2a4a2e8c181aea3eb02048fa528982f214f426a46bd8b2617a235bc1d5009a07e2316c6bd0abe1ada314c62d0aba18a23ddc8450f754a1e2d485dea50b16841005283894a1472940c0af01bd49fe34486b4a4fb1a242ce86b4a4f70e4419052778aea00aa233d27708ce49dc87a52798b32113431644678df6453a0f1c46f08ce339a01cc1cd007209f40f152778dfa1bdc87b52758d1249a2939c0af01f9038e05780e28dcf1c0439b46e38dc6159c3735271a17242ec32d90b6a4df075c115c5c9045549b61c5920aa4d721b43ecc3490fd21f623e5c8510f9549a62e087190dc1499e148829904d20382932c6e10dbe0c7c2695263815e0382930c19f01c1497e2468694908f2154423523d815e03fa7b2d23d216d3d467a88f64a4bb0764134802aa48f0184923525b860e083a92cc01f0aed495e2db83e387660f8a881c6f70dfa440a92ac3b300da0f92424c7a1107a2122929c2cb06d149460eb85c50aed493e3298760a49b1a8c35089e08f3f024c3cf924b90aa1d8a924c6531051491e1d983e3248b024c3fac7f510a61d8241cc01d1071490e13382b4a48311bc4d9523f9c1a0b7c6cc523da17a1bac85f523b8aee1c0c347851ca47316e42f5484f86921f7443387d283cf07348f681e68eaf1d5c42743c987620f2291bc8530fe948d6284851b08a148ce1838aeaa46307340f1522f8b7217a2345c7030d1510261d8857f08120f22916c65104ce0da2345c68b0a3948ae16f8581007a0792913c57f081a177a910c267016a03f290ec1790a7a06da074c53f07361c9a072c0e5002603a290dc7010a761b6c392521786ee0e928f4c6110e15454629490f98a860e9440c881b0fc9432624f81a2a15f014c1eb4745892600a400e84d509a6171c1f74743801e1d143a150618c02108a7d2c0b30872038a1f9c07f07e53e662a187171eef219440a43f38772133c2e383f29ecb425437a90c89ea31bf4378909a9e9f0e643944f4d8b260f52799c595049617b23bdc58103c51d3e1ca872280171d3c3bd40098012017402f806100b2485a004c11100c2002c854800b00be0184004905a8563128c253851c811315040e440098016018402d8f5700c2002c0048de11bbe016408481b30112487407f82b10046063c18a836902123ccc0e4854f21693cce1d590b480130024005806121221bf437d90ab216a42c42df86791e5f16442f44089816a0aac07e4009801202240bf8c569073008c07f481f85a60da21f6c52308a9021e16583228017064400583b9010e0224084805f00b6016482b8f9907da12743d2905f0dfa3e947a6906109723cba405c80b21ea)) (q (ReplayFast.packedGroup 6 0x40f615985c52421219e1598866903312f440c4495892a1a440a05039a46e0f8a80ec06b260d3f2625e8fc8a0230e241d64fd3832a3f1a7e8c2cb05e93f162e482269f2b03b45ef4f9184de15da301c6031f1f02c4139485b90b63f327c6c7e91f0747842ec4f47a39e48e27a2c5b90b1e199c2f54f438b1e17aa79fc42908110f1e24e83c69e7715ec33085d89e6b01a496a44fb89f61fa2796c51f095d3bde344930e9deb14842274ef182a60502776c57d0df2177a771c03b252d27961d6834d06411dde2c483ca8edb12fc81745e38eda03ca27cc04907c3164c1ec4067a66e27942f18043032a13e40338f351e8612f40358197024e3cb449e8f3f1e760c142db92dd253a0f92033c4f9266e27942f18043032a065c093893d20463f1c03384bd07c21fe43c0901f201e3e3c18292dc89f34cdc4f285e300860654812877700e63b8c79a8f451e8616a425e806b07ca1fe491b91e3105213e409380a7140e3cfc116846f0dfa178227cc4f90dfa3cfa771c77700e64cdc4f285e3008606548128127014e08b48118fc700ce12f450383e10ff248dc813901f23c620a437e85e108de13e240cc4bb1fa51dde99b89e50bc606540cb87771e6a3cb479f8f451e764cfc7a147778eee3f2498990348eef1ddc6618819097a405240cc063060a206411b90471f2e495c25e87f90f024b7240cc305254a411c7ca86fd10324bcc99347779f9a3e0c7e78fc50dfa08dc2d592570eee48dc7e5882910124abc7e84edd8cda17a24f2d3372665251e5ef8169176d24f61268073014d212e2dd92f69047277c511833b13f11fae909901e8edb1db43a345e38bc60654812884b0fd63b747a08f3508563d1c7a184bd1972065c796849d1dc633323f5d0250bc6212c0ca8823266a065c4f28063204a4c4c81e8ef51f2a0ec401d80ab085604cc24e83c70fd61cfc49e89471dc7148c257851308a12796771810d1986280c9a281c51989208e81285e310960654411934090b712f425f904a904740942f1884b032a01d41949205032e0c9c41180631f1a27940868ef31de23bdc42d8eec9f1b414c80b830f268527964f290331f2240e480883b10afe0c3c81f49e593ca404c7c6901d076215fc184903f897e4b824f2c305046e2bac05289e490473f3c7e48fcb1fa63f142bf80651045216e2bf88229097216c03a884b207d3d1e79a8075065248147a38f3b061e12fc1938c52a68b13946645343897e314a428c24d0bd9178e99b8851032a4d022f0c5e30aa617829a0ccc3204612f47e3533f846e0c1425e87aca67b02ac3a1533b89561e9a99bc07524514cae66a816918ad209e379882690a34094428932b266a0ff47a1533580ea212a995d33500ea027404d8851032a409499b810d26564ce62dd925aa66f0ff477a532ba6560ff482584bf14394cd6428884b266740941fe9022a6631b9436f8393265f14fc0db532b87fa3f32428d025265601d4428532d883e02ea8e1c39123854cae812922910a14c9621583c8a63b0434777503f8826101c81f52f39012412296cd187035d4ade2e19206a54b495c95892b8a537163c2f452978856102294ac59907b14a4e8e7922ea4cb4744987521986021ba23d5c0f30f560832909d027046e403a433c5c5044d216e20383fd2079214e3bc800e90a3104c1fe9046909716f4903484580da4ada41ec5c924c9209e2d59294904b017c9494765880a1d92411c5ab2425206e03692f2903308dc94b481383ae4862408c3b7264915560348554901f0edc952480d80da4b62402c3b325351dee0e6877a83c307340f041e5839a07921e2c3b107890f1e1d883c6879b0ec41e64211839e08421f2c3b307c908360e7820c87cf0ecc1f347e9881a4c723c8c7e90f211f5e40d87d68fb7206c40c47498fb61d223a8c7db0ea11dbe3ed876e8ecf1f6c3b347c390261f0a3a6c8130e991fee40987fa8f07204c3c14803908a20123d9c8450f651dce42287728f8f21443e347d590b61f523dcc85b0f71200642d880289ff219c27f47c990ce1f223dbc83d0f6d106e425841a8f8b214c3e2473f90a61cfa2acc8270ab11ffe41285588ffb208c2ac44ff901a13fa3ebc81109fd1f5640784fe88371ffc20d47c58ffa106a3e1c80108350d263eb83488f731f541a442c98f8a0b223dbc7c3059109963db82648e931ee4132400f8e92003a3a3c747001d1cfe39f800e8e9b1d3400747518ea2003a955c59725554ca62e183eaa5a3019c96852b980da4ae2194c3b906514b2e20192ca87df0ee41f7528583aa4a1292fc70324bd00e62c38038a4af01b492b521d83364872830c3bb20c148ae11e922aa15f0edc8574f4d876e3d32799c5bf1e6505060ce81408d2b1c0c34a427383b209ca390c7010e411c9638087248e4f1c04393422783ae089a112c1d70449108e1dd84228403075410041ff83aa07fa0fdc1d503f507f60ea81fc8447075c11143d7876e0f5a1eec3b707b91816382860485af076c16b4497877a125a0fcc1d503f106de0cd81b687b30edc1ec43d5876e0f5218fc07d063d486e1ca921a81d31c0407452018102480231dc3b70c754c9e80a903d0b561dda992c44307b14c8e1ae835706454a4624584d08f0b05bc0154777881a1e1214cc77702990a4e149834f05311eb603481cf25ba1eb494852a3881a4a8a990c5c70ebd) (q (ReplayFast.packedGroup 6 0xb400085bf0b7a16ec6e18ddf1bee12ec3fa4001809234f402a8db9000219d42208628800300b46f18111082a00043b18f4b1bf619cc7978df326be375a2c2c6731bf500e64698deb1aca161401c8dda8fe316fc2f74039809234f401c840308321fc201cc0491a7a01546dc802d15964a8c01c4acb8476375a2c2cd651bd6234c28d85090a2e0efc21784570b0a09f46dc804700a234f46c584af081e127465b47f1a88e379a2c2c5090a360efc22b8d651bd610bc469835106c60a542c280511b160efc284851728851616284851b077e115c6b28deb085e234c016835106c60a54a228d3d1b7210bc2c28dd7047600e456587a304b61fc41e483fb288f1e946ef54459b7201146c5944505be375aa22c35106be0bd45a75443895e12745c1408f811e1e8aa20c403082a38a2a1ec19f033650f249fc1071af5234e1a88363052a146c0ce8509033e37ac6b2893f1b7209f44698457076e235c01548d39b7209f40ce819f11a610bc6ed83b70056158c1ec493f9aca37ac1a88363052a146c0ce8509033e0754266943f0056115c6ed83b9085e377c49f83f907f6379c1278d3ca87f06740cf81fd03aa158401548d586f20e8a469c19d033e234c46a802aa87b048c07e543b8432096227bc4bb09ee16caa1cc0cd034950de1098258a86b05640cc543389d213ac506461b8c2a186c2bb5431877a0ee4269542f8b32165c256542d8e0a180428e418983b2075c15a418383060624015541d85e65072a15c26d05751ae62b3855b0d7150a6109927b04b20d7433682b6a72f0e049cb5427a84250968f98542a847144c28684d4a84303140d2541f84260ae2827c5fd0845406673d904f04724062a0ec59f0401506e10c8250857b14ec39242b9857a0d5c15c541984260c9aa0bc72b282b191ca0851bba3763382a01c6db28052ff6a0a8c1d066a2ff2a0ac33b065a315aa09c21326474c8c15b541187321c9aa07d17d0e2950363de82a0a8171724112540989260502a03c50309a9501603c8222a80705fc1925401870e14cc38b53ff8ba6432a9dac14327694ff63478496a43f03ac90f41fb8b3607ea0d3d1cb034d4fee1a7834b069a084c15b871906454e5e29593968f971aac3e553f98a6e1ca29fbc21d24f54fd63a687fea7e7187430b8576a7e30dec9e0c52f27814fbe34b8708a7db0dec38a53eb90c64e829f4c6ab0e114e4e29883870d824e4c9d053e181ae4f829f3c26707320aea9f2c1e905e94f8e31a8716a7c3034401553df83d209429eec2cb05f14f6e2868454a7b3466438453d78b320f6a9ead1ab0e114f4e35f815f064d4f462999398a79f0e849e6d1990e15476628984548f97476438447978f961e5a9e5c59d07b14f262e28224a78f191c1cc82b700f20aea9e2c48f02814f0e118905ea7831b0438a53bf851e4ef62cd81fea777181c38553b983d20bda9dbc48b09a54ed634b82f88623081418853b3866e42529d8c07900554ebe35086a318314eb630f80db052946161c391850e294eae2e383eaa3b3476417451c5a38a21a29d4c2fd274f0d7414853a5891612b29d1c357052110c61df863b086202f414953a18d421c229cfd1c70e114e761c582baa7371b3438a539987024e5e3618714a72b0b0c3e95393a38e1c529c8c5bf0449217e2e3931e9007108c28e443390be200c219538f896212b40299294a71b165c35a938b8ada188a9c4c15f0d7e0c92741c213056939be03f92289cd71dcc3cc405d80ba39bc036806b1cd539be02e8e8300d239ba02ec05d00be01847ed47f580be100c2db80950fea0f928f3c49d007e479c1e553878b2a4e1602381fca497164492553838b22164c892538180824d7c8f684d8a6ff16dc106503d80f240f2984c1b325fb01dc97e818ea5471e8c1f8800980120252925c5b90cda17aa3bbc07b263100c6018930924964a8a250c4a10eed0bc600980b505e207fa433c07910cd4df62d586fd244d4bd62b392f4a5e700c420792f2a6f701340fe53798fba0e920f0c2df03c14dae2d0936aa6ef1a3416b5375844e4674114537380a2167c17981fea6e3013c1eb536f8b4201541ee5061816641829b6c7df07454c36017805b261900260048000a6d701541ed504ba0960792071c58d079248c4212827501c54da62c98810a677014c99d4811809e2042970c24b25c14d9e08f9280a6bf0b849af408f87e2023a9b2c07f0f494d8e2c683c8a6c316f41f7524f8b6200bc085924ea6bf162c0f253258b1a4c929aec5af005e0444923535b82b20be29acc41d0c094d5e16583248e971d2c1a0504ba09605329aac5b100be043c927c29f0126493c106535380fa4b829a8c5cb044d4d3e2d78061005e04449a6c3e301231fd4048534b8e7e4d263b480cea68f00fc16f81e4a68701a4182820ea683167c0ff46c980820fe40f286c9250d4cfe165839106494cce28084d4a64f156c3af531586de46f2989c17302814c1e020858d25e60b7c3f9875303c94bce24e83ca9dbb16e476e52e18b7e1654114822703fe46740fe52d58b4207fa952c35705294a762d081fca52f407425e84f789ee1fe21d9c133015600dc1d993152039499602381f8a42701d43d252059e9607928f0c075014d412e3bc87a088b3153c241445388a6141422c4a2d8e3249921e3c03f078d28ae5158a2d09ba289a81fc61f0cf9) (ReplayFast.packedGroup 6 0x15fc1e44417882e00040408d7f06b201ec1b182b5076637ac3278dc31bde20940008059168a08343d783f10126363e20c8de6841b16c4106829f1af535fe1ac800100f60d8c04082b500b20ecc6f584170c9e2b2c6f78ddb1b8635ec6f38d650822493a327c5fb0b8619ac328441786b2000403d836301020ad403f801f076637ac6e18d7b1bce35946cf8de30b5600bc20b9355261a37bc3b1876107e217ec2e191f70ca620bc771929f1bb637dc4078df30afa177432c864f0e3237ea6b4d1ef0e152b2e220863a876737ac56583b31a792b2e5658d419bce09046eb4acb845a3d146f783b3045a2b2c4f68d3d000235040408ddf1ad23ccc33a94409ad316bc1d9822d159627b469e8d65005e000402c8b45269935066e182351bad27b602689ec95970ecc69e8acb1b710036006816a9a7348d46a78d39046e35026b0c6db065527b62cd828d03f90ece0ca81971b3608b46d483b3199a24f4053806f00ea370c6cf85110a2e134c1af835906420d8c18282b51bbe35ec25e8d6113d90ece1d9893d00e6049c00043b39b8e0ecc666c127013600021d9cda300d2073c6c785110a2e029c03780751afe134c70184bd0b6e333404888091c0e35a41fe83b2999b363c2848517095e37fc24e83f71999366e6cd8da98022010c0004d9b9bce08b46cd8dc3046e375a6cdc0730002049c0534d77888e49824a3c29f128e295215fc51106c60d6415f851709a635dc6cd8da91b5e36cc25d829f17bd512e288815f0a2e136c1ac8363056a35ec6ef8dc31bde37dc14f84c117bd51262e0865089ef1bd427b504b8b160b9482554478caa48c2a22c36306a2067c07080e5009a0a42a21c129287f010c053543d833a067c0eb808100551e7e2c680410f3e48c2a0ec51b0a12067c07280df009e113a3d5c29f0b621eaa9a8c53303614d1e0848102a64b0144a1f52f38af608e42ee52db80de477a951c1690d9a36ca93bc08126a149160cd81c8a46b370c11c8de6a41b1e44431870aa32b461c8ca4e2d87fe4d72429c8530299206e201881a968b00041b1851106b2145c6b28b451af6042c69e807100e601d46cf82b51bbe134c25e8d619b86367c1ac835f0336375c190830514ea03b45dd4b4580de01ec03c80771a7a377c6e18d9f0806206c6eb4ad789aa4cda4eecad7081a277256bce11080238624eec3f71c5902462cc8049012126fe0ce819f076e0124015493f82fe0662426d20d0c492096019802f1ac11d9e028941c8b67018492292ca87cb03344df403980c20f92004c5fb24a1000601c8d650002379c6eb86fd104a34f40178241083200243b183f123ee3d2c41785b3076e0ee46ed8ddf0b52489a2d9c6fd0b66376c2bf84d926fa489c3b38df31b86168c2d28df70b2e1a240eb884d1bdd16ce0ce819f099a16cc6dc802b0b02075c2ef85ab1b8520960008de71bae00e4412893f03aa075c6dc8253047a22f249fc0011bce375c01c8825127e1bf40ce819f00560edc1dc8ddb1bbe15fc0cb81951b16367c25e91e6927f012402380451bb636e46c5823d260d20962068825081a104c469cddb1bc621462cc8090904b01246ed47678b4e1bc42ef46278afe16046ed80551b7117b60f9828e8b6701540298db92456362a2c2c19d033e15cc93b409188820f62000c0390a360674284819f0002024401583b70b0a11442b7858f1bf619cc31145858002015c01c858f0cea17a21e3c06104760252083c2350129024601c81d506a20d8c14785710b1e16143124057833a067c96d4001807235941b18359005a00046ed8057045a0f1c69e840f020e16cc2dc85bf0b7a16ec6e182b71bbe37dc02f88d301224b2a2d9c6751e85041e02b822d0072041c2c785850bd5041e1e385bd020e4a8c6ef410786c60d640cf819b0b7216fc15b8106878f00e40008057045a0f1a2a9c5650c550f1e6ed80451b1635942848517093a12bc1e38de3246a10ac2038cb6878f163c28885170cea17b42de85bb1bbe37dc26883f70976333202bc0011bb600b401c858f06c60d4402b86670bf60f1c69e8047008a0a3c6dc8d8b0c4e163424e8425079a1fcc3a993471bad0f1e02b85b90072163c00b80190bf615dc0008ddb005a359420787a51bbe0024050c061081e1d8c3b091f7246e4af42d98df30d1237da02bc0011bb600b46b280a11a7a103c02b8de308561d9c6c58553078d1d9e207802d00a236e499285538fe61d9c00440578002376c0508d3d081e00b401c8d6506c60d4433a805700a20a3c6dc858d00121d8c8fb83c9084a18a202bc0390cea00046ed80a11a7a103c6f7802d0b1e35941b183590a12145c6c58057095e1274004876323ee4bcc1e38553084a2c1c12581eb1bae370c15b8627104a24fc2b2829f1bbe0fbc6bd40a18002376c01c858f1aca0d8c1a885090a2e011c022828f1b1612bc24e89dd0cea02842df8850814337bc1b183591b860adca1e8d7b053e2b5c5a280a1018a274a4eec0011bb601146c5849d0a2e142425780471aca378c91a842b13ba2c5249fc06d033e066c1fd924f127d27766dc8d8b06c60d441ac835f033e066c050824d056e375c17a80fd05be35ec08689dc800300e46b2836306a20154024828f1b7234f45658000a547378c69e83ff1aca04440978a0291a7067c0cd8109021603f46bd47f5860e2b72000c0491a7a)))) (q (q (ReplayFast.packedGroup 6 0x45d68ba83a6a70702f40d2537f8a6206c29bec37903614d8e1d187df26bb46b43bd53558c924d629a9c75d07494d3e0f4882505e94d361358604a65f05a4986c531035d4c0e289844ea5e7183438552d982b212ca96bc37522ed4b1e8d69420a57b50845d352b3859605dc19252a9a33e4a868e59420a53f2164385529d86ba0a5a942c143034549663de87dca49f07a412d524786de07d491ac267052148c632086450aed0bc60cf82f0812b0fe404a45af883216ba3d5c0650f5547be2d592f2820f017c08343c788060f1a364c58d0d914616125935289f7103427d5103870a4f8a81cc5931db93e0e1ca94029e670274a0d4e838a664612714c23726f938461b793b883c300f40f047b787fe4d3a164c1d305911ed60e987b684cb0744132474983a21d2220dc1d10f690ed61da841a8f870ed43e147c5876a1f126d4c5331b51363e1c08d8e9c0701d4a214dff80824d8a036c06d26fd37ee2c793828943103c95e403f807e1282402c06b100937ce37891028ea7166c3a94def80aa4a726f3c24f270d377e02a92849bb70e64325821723ad371e1d191af287136de31d8809051d36ce10c806f04a936be431875d242d36a61c387149b4746b442c81a3276a1c226cfc15f25b1366e109927a9b1f14bc9cd4d8b8a6e0e543924d7f8a4211cc2a84d798a66461c43281af06121c526bbc2cb02ee21143b182b31acb1cf40744ccd86ae0d2c1484a07836239ac08c4853815600dc42949dd9eee1c52469c3911d05214629f839b0e4921160bb8393064120961ae834d03d20a42406c2b7057602bc9d847f386de4e9c17b47a386ae0d2c3cfc61f05291dee06381a48ecb0e6432387228ec70e6c9974753809a0a3410044498876112428e4095806a15fc2d480950eca1d8c3b091f7246e0f2c27080388c4f047c95041b5836a0e6408145af8afe4af437b8f82882f0c0418283091e923d7c2e4822881cf06740cf80e687c7170c32643c98b2e4aa21d9c0110ebd016e2208622806300c402d8d3c857f0afc71484071c210afe1fb83fd1c29016e6668deb0a22145c15f8001168a01d403884d300b6379c6ef8d9f076612f450343b393ba02442098de280b70afc00083b31bd6016c1ac807306c601bc15a84171b850afe6d48deb10120f2402b807500e601bc03883e313ba16e42dd82be87c7189c6f543c99bd636a440485af07c61d4c05383c9077250f412943c99bd616bc1e447539b5237ac2d78075079327741e443e39bd636a41f19261033e037c31085e88c4f16bc1e442bfa8960afa2d9c19509a916be0cf828d01bd0f266dc8ddb00820f22226c0410b1a48c220bcdef00de35ec14f809d15a90f8e0cf80df041b187c07040e380f203f2050c02124b1016e2c78667245d00c620b8031076637ac1068ddf089a016c6f1875301c637bc1f18001014216ca1f1cdeb0062163c0718def0cce1d4c20b820d1bbe11341d988091bb60f24084862687930ecc6f5819f01c2037c2128275051a36e42c683c881c737ac3a9805b1bc6105c1068ddf089a01841d9819f0b5e4d7492383e31aca042408787f71012037c6bd91f71e96376c14680e31b711d4e01787f31ac90f261e491ed246116ce6fb85b3021e35ec03c80771b8620346cf45b38b6637da050c6670b724c0c6fd405b9bd6105c1068ddf089a0184018858f0766067c33a88511bb6016c01a8ddf00c2144428b8001168a024c2d98761014237dc32992370b7621142f58dc3043201f426986e48c4f00d42d991d51bed11361fd83ff11a5083620b8deb041a105420788d2841b113403d8d7b06b20ee420b943d06c60ad46e1805f006216f41d98deb041a35949278626841b11341ac83b9082e50f41b1807b056a370c02f80310b7a37ac1d987f3012a1d84329820d0c4f4b1c6f7444d8772105ca1e8dc300be00c41d98deb033a067c000802b0fe64b5c0ea8ddb1b72163420780950ec647dc7a59363246210946bf4417802200040278ddb081e0044000804b1b1601346dc804f1bb60ecc9838dd68813047c91e40319b1e00c46f340e783aa0134015405b888e35dc073810904ea0a343cf8db88063105c2048011009e012c1d98ddb1b1611346bd805b0061113608f819b24791026313844d0772105c1d98deb287a1d4c204877b104a1e8c0494825833a067c02c805f005607546db477b882e189c3a98409089a0ee4a1e80850766077412a8d790126016c3bd44099bd6067c08480df104a47b4204477b8ef6024a6bccdeb0f471d8c8fb84088ef706740cf805900be00ac6bc811f10ed1d4e22683b9287a189c20b83b3033e039c930827502121d4c3bd87a307e2024c02f805b023e35e23a9cdeb033e039c1468db88c4f105c3f98dea889b105c1d98deb033e377c03085a90ea61fcc049876307e247dc7a5882f104a102407386270bba19643144409884a111c2268de30812376a412c3b31bd609d4146877b1b711fce0cf88248ea701846f5819f02121d4c016803501c211346ed475382120ecc6f5819f1b3603846bb80df084a11346f18275051a376c2048db90fe61d4c3bd4d9b821216a41d9804d1b72366c0278ddb0c4e16a421292b30791366e07282750ef640e43ce4d7f84ea039a412c02d006a00cc6ed8db9089a0a340734417882e377c6f38825005e3592412c4050b522d141d992468c9f) (ReplayFast.packedGroup 6 0xdec1d287df235a53ac389c37b074a1f748c391790fbe46b4a76837b074a1f7443282cb072621140bb820303ae0c9435f85c90e2a1c4c293852f0c5e06dc0758079281a089c5d086d5170951765fc92170fbe46b495e429d8cb20464a2e8bf906f60a72a2ed45d0485518e382826b06d151761bb836f05470b2c151430ba30e1ef418587d2a83751449a85259974a4f4452751798a665172121c24329cd40f60768ac09747215c4318d790fcd090e12191cc8f0b05d43c245f98cb20a72121d4630cb2090c14ec3a506de09d43ef94e3235a21640d2877b0e121c2c05685830bf1090e90b87df235a4a1490b87e30f661f7c42c87dd10ca0dbc08c8109053a4fbca6c82f905f60d540ee8ba3207a319c6c78b2f040a090a81ed21d02f20664669c06f014d090e6698b2f0666090a5d1cc7d19b62ce4199820504870234121429d86de07a4a514119853a046481e82cb1f062e8ca5483a50fbe46b4a5f949b28352e8e165884502ee528410187630c5e03ac5d19259293540f608c94e68eb31cf48bc8665866a427208cc1190212533c16594a906de0a8ea7883a48233473429f839b023203ac0db819128c60dbc1d287df235a21649f7947506ba0be208cc39b0a7e0a746b2903d0c5e518c1518bf517a211b41d287e30ee61d6408c8665010a02342e7946515b10a9ea5881a285470a8c90b862f28c61f743ef87bd235a2164153825d28eb0dbca30d3bb29290a8e6b2829d853a18bc15191cd059621140bb82030ec603ac5f0925986ee0aa492c92168547518ca30829d0c5e319c1519177168d0c0e3ef83a4854752ac5c88787235a097c3de87d30fbe0a8c181839ea8c304241b7946105965342a30d1cd053a51d4a308be0a8eb0e6c380819b053a14fc0758967036e4874a3a947902de5314a5ec36f06d20bd40f9925ca8c30e6c380819b28c6190c31f862f29de48741d2836f237e04243ee87df0f7a46b4153825d06d20b3ca309383297953bea31937907360dbc380819b28c618bc3de82a704ba0da4a62c2cf0c861b94428866929890a7614e94f305963e0ca5094a9074a1f7ca5f91ad29d552fe3ee87df230e46b4a7754a185964f8c42281770db21b4c10181d70ec652840758be1170b0ddca0692170fba1f7c3de91ad10b2368c9ae82a103461c24385834f170a050c34b860726b20bec0f894bea9e70a7408494cf239953c66d187dea99f0dbc16594cea36346c43cc429d853a539aa77d4ed26fe50845d054eda842293aa75d421168d53a6a108b62a9cf518c1d287df235a52aaa72c16f278952aea108b90a9470bd417d88250d2e52aa41bc39f0f9346240d743118f921ef4102833306211d260f482528d3f28fc9bf8b2e853b473429f839b27c6528c14e4347817a0fb214ed463074a1f7c42c870b28c60e9432c869f18ce0e943ee94e51a120d1c19a829c8d3f1f7c42c91ad06de09d45fb8709034a1deca71869f017e17e62fc8749106e184aa72c3a506de538e3ef87dd1b46538616087d2a9bf0e0c0d854dd833a0b348cd54dba996068aa43c0fb290d53660f9815505f5535e8429007060a43eaa6acf53280a415aa69c195036d4b1e07683830a624b1c0d8537f81da0e0c9bf54a1908a05dca508226a9a30724a67c3950e02066c422817706d21d8c1348079020153363bd94cba3961c22a64c7bb0f1952d6a6494b5166d532619f833318f50c4618883470541317e3bd8c5ea98f1dec5ed54c5a8c60e943ef94c3a35a0dbca4c54c183e6498a14ed09720ae0a743e954bf91ba15dc12f88f8a97b0dbc30e81f5052d52ee6d18794a97301f4113540d86ee485c12f940d0fb945e65fb9179174952de35982f8a5af4b5c63d54b5866a2bc2a59c35d056d52c68d783a4a95f461c9bc54ad85f637bc25954ab8c0e1c1aa54c37706f22962a53c36f06ba0bac14754a586de368aa51c22b1026528603c8762a93f21648d6949da7765262978c55b25e140f681e881300fa06daa4dd2a9168d2e8e5d18bf506ee097c90b925905455266a4a949786ba368aa4ad3830529524e12e8368a92308141999056a7b34f6490b548f866a29daa46cd2925522e92a45c35d069e0d8c7c8548986ba0d3c17b548781f200aaa42c5630ac20d741a7826d05f20bdc0289483829e00aa963d2c70f29520616786949aef0b3c46fc2f705f201440fe48dd91ba237c2bb49819aee07224bfc97f130215daa3fc70b26a74d4c43141a1a35a0682a3ec2cd005551ee0fa8290a8f314fc0ba81b6a8eb14fca3a547786de466c8df82cf0aed51d60c881b686170a8418581aaa8e74834a1054718c221c2c430875b28714ee636c93b8a8df0adca3382baa8db107420f8272a8d70e6438086d90da63e468df8f9106d151a61bc837514ed518e1bb9462a35746ac9d0546780f208a2a18d4310aed51960f48254a8c70dd45de5461814215dc0138100a8bf0b3c1b4545d81da06c2a2dcbf701da2afaa2cc55f0ab61b9294ed29d05f9515e1b491bf04d615daa2ac07d10255146a288be0962f1dec58b545383ea0a4aa28c0ed15491e3e3c783a2a89f46b40d2544d8d1e15daa25c06f0ec5510e0398222a8830434784543d816a09caa0dd4211745500e428944901d14f8e29f839b0e514f363258576a7731b4c2bb53b584d64d629d8d3cd074d4e6e1ba91aaa70f1c240a186970965)) (q (ReplayFast.packedGroup 6 0x94202bd51f11f201640dd805681c7398476f81111eb1015e1b783ad02124bbc9a382cb00ae0c9458f85c9044e01e469e8d410bd619e47a4945101c639847a98f5906d208ec0888f3d05063b7a6a0c36f2a6d34f6a288e611d2e3d4a0d5cd411a79015e16592ef06de01f40c8817f02e2089c17a81ab0ad216fc0f9925d00ae52ac1b454bd8f2a06baa55cd3f28b737641208de8a68f080c11294050b7e2c7ca288ef6a5df510c03982cb2a4948867308e51021a3a4a84bc6b305ed3d2669f8d7d021e379277bce6129aa3a5e1208f5a80b30dbc1d6805911ef07a412888f704a523e60f4836f11f238446ebc2f51b871a5c0a194da91f30d7441291a90c0e260247bd50103d20dbc04e819705ea0bec0ed835d059a20942c891a90ce617a42b485652a1d0bc62f2857680b30164165832306421afc17881bb14b223e447b82cb06de05ec0c8817105ea368c0f98869005636a40cf8bf90e0252f2178c2f100b11a7e34f8dd885e306ec08482cb06420654191836f075a05ec0c8817f02e20bd417c8ef703560bc46ec9057212e0a7c6eb42f183ea042434f82f11d2e370c7a4951d01da22b274bc2351cc20a7c74b42f185e203f234fcdc5046a34fa0d5d4bb0d3d016602c81bb03562ef456c8bf7066e51449a38f52882f0dbc3c38857034606949f7870b028602f417c860706ba0a520d5c1bb06de0eb40d5841715e229dc0769347244149ce91c85eb1e6316ec3944417a8b6105c1028e8120ae3d24120823b066e01dc82f900f157e3f540fa83091d06419469685bb0e5a17aa20bc37d147e2cdc9a38f531e920c1479841ab83760dbc084841715e229dc07681ab1ebe48867a48e61046a3d4a7afd22124e60a520d5c38301da181c385885710c2461c3ad81ab1e6f068c0af9522882f06ec084945b082e08140818f48882f516c0848b37295628fc1be9347082e3cc60d5879510b20a6637d870880b306ec042836f075a0b640ca81971ebe0164037807505322f445de8ad917ee0cdc2eb9091212a0ff42f88679212531567a98f37060a3d2214cd45b1ea63cdc7a48f311eae0c1409984bd18f631540b5952f09da1dfc01b82989ebf06540dd8f5f177a4d1ca288f53082e3cda7afc19503760dbc1d6953d28b63d4c79b8f492a7e105c3968af118f608bc11b86f51e7a3d6c7af81f525dd516e58f80ed28b629dc102833720ad54fe7a98f372a7e105c37a8c7aaa7f3d4c79b841714ee3a0c63e553d821254ee0dd8102aa730d74147550183d20dbc02280432a0154de0fa859105ed3dfea288e671efe09047b454e3a9c63c4aa9ac5bb0dc154ce0d193eb8f224faaa98c06f014e004c07e550daa1a2ef2a97c1a522da044aa96c49f10a554ae29883871b1e05a4945550d98f229dc63e83832a1954a656c8b3515e228fc59c837d2a19549e1758368aa4b089c2e481950649548e0a18198aa431c546d18868aa3f046464d551b80860a3a6bdc109233a53740cf8031168a00ac30380dd2889038e0cf80e31af5375e6eb951b1ea554761b78369297a055492e551b86d201dc910550b84ce0ad48eb80eb0c5e542c9a85519a8de545e2df82b6a817419ca028f60a7934f24a058722aa2b0aec15a85c52a2301cc1144641a48e190432295112461544e0cb82f4aa231c0ca3b550f805603543114119873a0462a86c63522f2542e8c19400a98b0e64a625509893e1c22a83c49b21d1491e30e9246aa0b0e5c323947b28dd540e0c58324aa0346a41ae82f4a9ff10b438554fda8164804111807d09ad212642486aca9f71f7c90b54f98db61ca2a7bca4f22f22d1aa7ac6bf1b511d563aa87dea9e73c240858f60a9df4b048bc54e78c2a4d62a72c15905f5538e0858ea4a9a307a414954cf8c963d3aa62c64b0c9251daa5fc61f052552ae0818f52a94b03b418554a38722066c0bb884506d20aac3b154a186ee5276a58877aa93714c48c6469f8d3e2b62a4ac1ef05f551ee1cc864b056e17249f1516f818e45baa3cc357052d51d61098844a8cb055417a54618c5e1afc9f1545da35a4a129edc18f03314e269548abca5af0654a1b5259a4b22d8a95ed1f509ad49166d49389035d38fe9b582438a06144c22b41198232042471f82430596084c42281c8a43f056416694e48487090c90f94ab0f1a46b43c887bb0fbe218c1d293a1068a0dd46368b6302b21c24062869704fe077417d521fa5ae2e9271fc243163e52ac8d687df074e0cfc6844d65832a1d8c0e44d2b83b651f2121c24306f64af25d1c37b1745198ea00921f26a1090e08c82430cc634ac0848cdb08da1ce46b28c7d06ea0e943ac87de9acb49148ce84831c7d260605e89218e16472c0d246638486042408c92bd13020dd41cc870104ce0dbca348c791242248c62a819b1aca11b48cd862f0c96192416786630aee181ca3d52bd874a1f7c08c875990b246b40d2870b017a181c98a45f98a024f6a121c2431a150a7630f926284870464323839923ae075c38094dd04ce4f9c084836f053617e41bc8375048629dc491819b27c6521c8cd85c903e60b3c9f9829084871c04922919c8233090c14e81190e27526c5fa41198486046490b87df235a0a7495e87130eb253a25c2c859235a0dbca4e429d853a0dec1d287df294a0dec1d287df10b246b41b7835d28c10a7608c8d0a84870464121829d28ba) (q (ReplayFast.packedGroup 6 0x314787464187160dac1d686690ce24a0406f941d0312009ca1e864086930dac08c838b1e62496434b830b045a015c084945f01d64a045a2869702320314a1094731dfe359c3ad91730c0e2e9c22d82c106ba0b3c33e82b70bca092c3708eef1e0e09e4377946d0691045e1b58f3102320e2c1d691cd00ae31e408b862f0c8a19b4a259451059e4bba08bd42128e61e343038773022d514646f855f25df1b847a84117818a0464977835d056e0aeca3780eb0b7e045c22d867ca5df046402b92ef11be09742ad946e830f468415c4181830e06040155429a44201f415a4f29859651d2788c36b02320e2c1d682cb02320e2c1b592590d2e0be40c8819702b250a4a28430d870214cc6d4830d035d3c3e0dd862f168a0dac08c838b075a2c7ca259493287a49a47878f110df23ca2787c6ef0dd63c3aa49c35d055a0be40cb8258a89734b455f944b284151b6696838118f5517e1b5838b03120aec15c942b06ba0be40a18155029e0564a28821500562614a998970a8a32ca43508b36a8972fd4a0046418cda48c40f8864105f550f6381945ea837012c02682faa4430aec15a85c5045110de291843681c74884071810b021e3c12a05c6890be61acaa02c4930a39254e4a9895500554dee9fa937b05e949162998387230e219492253f585ea167c17c5389a71245e29e1c60d0e194e263cd8348a68f0bdc2cd88dea50b094c12d8073242145b6a3683689cd703b474141139cd6044a5d3d49325092b664328da8850353241404a7784060c8a185c1552929046608c830a84130dec1d242078412081c9fa47138a7a06da185cc9b00ae2b64389836b14ee06ec8e6825f25de0b2c185938895b30dac798836b15b206ec53b916d174e097c97782c104be1f4c3c39420a5df0314942c2f705f207749a39284974f015c97782cb174d2b6602b81bb15b129de53b951ea7670b2ca8153a38a7a062c0db52238b8e1b828e6c057172146862e486e094ef06ec53b4bf58eb621aa53bc69700ae29dc5fa91cd18f31a5c92c430b870603b412f80c528421e1c3c6830b0f76468463c51cd80ae293c1c180ed0d2e1c2442b9187244606c253bc36b0d2e4734798916d14ee0b2c9779259a996508253bd1cd0d2e015c8b68a77174e4964a6594eca4b3097ca52885727dd2e9e5d394f7230649629a3d4c904fd4bbe02b8ba7297653da8e6c69700ae473296dc23d20bd2fd65a38bf529d6183c946c7911a814a2e062952ea39b532ca75516d87060e145604f31871e3cc281ed43d06d13dfe42184d69e631cb41d64ef78c7e539a731c501095d2fe628a8507095d2b665fc8a59070e2b626bdc1111cc529dea748c7d14ee34e63c38385230e45e256ccbf914b22b64a754c5f8b723cc208dd16d023523de47b902727863a5247bc8f7047208fc8074bbd893e1bfa58bc06f00e60ad255ec17b27ed261e1ae82ed052123e69d183ac91ef39dc1198e80915716fc2f542258d7e057c946405780ae08941c583972399105e3179400844b015c112838f07364732112d51f00ae0d5c1aa836f082e22ac11281e91c220a4417a859703d2065c12d85bf0bd1089645580570712105c1c69529044a5014a2185bf07523dfa455c0570712105c1ab835506de042445581e923520a4417a861f259e006c90881970b7e096a455c0570712105c101836f044a5014a2185bf07120e341b98357157a514477b8a3f167253bc4c3441780ae0d541b788f911ee015c1c6838906e60d5c1b78417177a29dc63e91790f2a46b40d288ab18bd2af65fc8a59157a2b663c3918728352af60d288ab298d261e0d28b17115702f43cf441780ae0e341d4837306aa0dbc4c384171ec222ac81e8bf89157015c1d4906700ae0e341b9835506de081452c85332a42368c18794bc882f015c1d4838901d6105c4558bf8882f03ac02b83a9071a0e241b9940b01d6081420b498795b228fc59c94bb22f123de02b835511ee0dbc47cc1e92a26094247bc057071a0e24a94950d075242748338235060a3a6c0ca8fe891570814a05441794b2105c9a8470f870e14cc945940080af046464d88f900ad19060cb825a80af015c45581d70c82087410f88f7248e259c38748f780ae22ac320821d06de0eb40eb87330e02259c6bd470f9af61c0c38285768c830dbc1d686410e1e1cb4685470f80ae0dbc1d68b1f1156099c08487330e021c3c114946f004201cc96d94c5247206aa387c05706de0eb439981bb1156192c2e485bf24da3d3c07585270e1e261c0d8837f18cd1c3e55e8a77157e174c9d9464180ae06ec1b783ad163e22ac0eb82670e1e1ccc47b802100f201cc15d866d0356190247bc2290c8a172493680eb11ee0e1c9a889878eb21e5247bca3f14ee2afc19b86c32135105e8c3841691570dbc1d688f706de015c1d681bb04ce0ad48eb81091156261c010801f00de4bbc396866d0c8234e459c52ef8212015c8eb8267056a22ac4c387330e0219243258267056a01bc01091d702122c7c96d92391a7251da96dc01100360dbc0fa8291051e18840704987a5b6477c4c352db84ce0dbc38080ff23be48f4013828f03ea5312455c267056a475c3878f490e6622ac4568a3f0cda190496d8d389e930e1ca85498985960c824c3c7331312261c3204e9780e2512a6a0c8630e1934f6a798e9a841b08341474059832a) (ReplayFast.packedGroup 6 0xb2c1ca83209de30b3477855e38ac615c431555e18b364e12989c2cd2625154e2ad8552abbf0de41d255dd80920f62aedc6b105ed497e357925eabb337bc25782f30959575e009801101f957561b782f8a8af0dbca2b55d389221b4426a55d1992a50e45ba54838096520aae7c1d704a157368d69438a7530dbc9d455ab8b320f52022c045290529be53795ab14820cd451a55cb872a1b4cab655c980ea011c053520fa41e06baae3c379231557160238cd2ab8751648fe55c183660662adfc36f009e014c94e55bd83ea16443f9505fab7a415c82f82411d0156f6ade8e95046e3a32adec239046a4252ad4d5a9195613ac6514ee59dca3bfaaddc07700f22622a3ed1bf28fa0da2adcc7db0a8556de8cc83a6a86750cc51384ef140956d62b3855b0d65425e0ea81db212d56ce03b806f033156c634b9353a6a61c2284bc5750ac6425aad7c52d06f256b62a1920f0361321e6438ca709d2322aad5c33f066629e28cad195036129be51b8a89066e29ba643c4ef09d6321aad4c4e509ba329aad3c2f90d1252de9fa94b68cc721948c382670722198aad2d50325824cbaabac01d002205728c9d4b128712b061bd919327811ade1bd8379158107ee6f781fb0d6e114a353d1ad10b2069438580bd2ae90ba635382e8a38f471c385417b82f6087419355a3867e42727c0c59f0d691f6635187d89ed33da437d8f80ab43166c10043199bbe08042cd844e82770c6409d54e3a9c63da2a9fc0132a7d567e009801101fd51368d3944d0a39567619c833d1959566e16b8368ab3317a4129559785c20b7c7d355958a76504209dc13b2b21564e0f780a304a1564634882d686270dfc189558f85be40c2a94c1712a51091e0468246ab1b08e4833558b84663afa941d283259d45e61c29178aa3f0e44a8f47d98d4230d213bc27705c20b6c3ec5589853e419a942c429197548ee74a84011d2131f62e3923a94ef0dfc1c38c7c8f83156c2cd92848f33159c95642c190b24bca112c39104260e1c2998d9b044a0c8a150c7950f321ee43e082c114ee0a82ac3c1eb2ae10626012801f031146268c4944aaa1b0ceca86550baa16068aac2c1ed0525560e291848308a956060f6825285e3179c178557f851e17ecabec59b0c4555ee2ce86b285d30ba4a81557980460074080557786da0eb2abac60705254e561be93948d1b1a3435a55738db64a9aab8c0dd051d55be8e487deaa931a4c24982d685530e2c1b682a8aa8f551c6089549180d551eab795492a8d55be6568331189155b61698322aad7084cab4c39123ad559e74d8f09022243023b8c37b0fce363a08ac115289e1dc2a2fc1090906517c86055658e060b541b45563804600540705561a30e219433154b383461c240a194b2aabf1afc26b555daa06472c9f4552fa35a54baaadc1eb0146096a3f3c86910da1e5c3f3555983aa075c1295557820a4352aa9d5531a150ba60a582e8aaab07ac06e8292aaa72f8431a8d06aaa3010c070554f85a20c92aa6c37b2a970cec1d15549865a0cd461c5547867631eaaa2c37506f631f2aa1c27b0fa553e634486e08d4b0e54a7c469b8d361a942ac55418b7a15daa9fc01102014e8e1c993a2822f084c46982b906ba045aa9bc391042654dc3cd886b1b52500435f862f264554de1c3853326a206bc075815f2a6e234aa59c697108150660d6815f2832366c38c94b2aa7b0adca9bc35d1b354b5e96b8d9aaa5f1f7c104552985a2366aa92c48f091a0b5a6a0c0eb11a51d460a281490ea11f663ec8d40909b165c4265523843a0ad2a90c267237a0a44026859503fd547e8c38865248a0d7433142a984ce472443487950cc50a961548345054954762c885eb0ace1ad2a89c5950525543e2df9466aa1b0e7c8cc91b2aa170b9438455038296068a3e5c14b0f9554063ef944aa39346b442c91c88cc70e1c33154f78ef6472c979532f86fe4cbaa79c6a324b153be3509258a9db156c35a51c9834a472438554eba38a4f42a74c16f05ad539e09d82d6a9ab015496a54cb8f2a1e5e8d6885903460b8c384431382d214c41898797035d1e262c886b485d31e2417454c9817a4a3694681a4a98f0a54148804d268152f61de83b709595296026804b05e9525656c87dc9e1b3c34750810b1ecd4f3632493cca9270be402882f69dcb3be41828ee4a8cb07bca324d79870235e43c3548d8a660e1c0d75485870e35e2a28c19728a151ce1c583aca6a30e1c9a8546d87a2056c90444b58a46115c28984b4a8bf341c2368cc4a8a31bbc02382f4a8970dd41cf53258b2a164417d52ef9bde114a8c7c2b7057209b48c752bf8c5e03ac15c51cd8ada15943724f118b2e18920fbc1f705f5045e38c81169e1f07640eb82b69e0f09b407f4d1b8a761ca25d3c2bb056e01e491e4773847e3a320c4c0ff03111bbe17a93f503f91906037923c855b085c15c405780ae547a08cc705257d045e156832280af046408b82cb239a0dac02b948d0c821a5c35082f902b24aa468d4641a4b2473208cc1170596473408c838b06d6015c788822d18f20be417b88df0322065c2ca93f729564c94a428368822f06ec08b44178aca189208bc117239a4aa4683434990ca105c1bf918710ca4d4418680eb0fa6097415d411786d63cc408c838b075a04248e68057022e08b492c869706160d2433694930c82))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1438086590cb619346f8405b80b63782629c0351e7d2f062cd8dec929f1c1438183b92c41201637e8e0c8fdb19343388d5c80b71fb469f805d049637a402e822d0e0a1c0c2d48405129e0edc2d092511bb2201437e92af0bc219645dd87051bda016c6f24bbb8cbe37c2402c05d129e59cc2e4821b042e1c1438185a1076e494420285a9105248dc01c84b91bf237c440292d11b424c246be494f9bba08b404a49498e061c04911491b8826353240dc6f71c4102663b0923724aa12e4371405d8fda096440d8dd90a1e0d6c1b0851503aa1654374805d0bca16ec191809909a20d4c1ad870112360eb44a4894f18b2314c3608e4e929f1c0419a8c8d1956393a4a4c70118ae338466a86cd1c9d246e38087fb8e66071c39a45b797fa31046058331191502660ea85950dd2100c6f0405d83aa1654374881b1bb201743f687050e0659cc2bb85b71c2600d456b822d0e061c043fd8dcd1c6602643d783f1020d16de287835b0e020d8428a85b707f62eec1918df9129e246c36684d112912eee38187010ff71b7c0bf86e08b6f08b438187011b9616dc3fd8e230dbe1b8425c830115ae4ae495880388ff7372c11680990f5e1fec965481b8fda34fa374c7050e060ee4aa043e78b7a09621f1c7050e020f8a04bc57b0cb6176a02ec36106b60c843f6822d0a1e14540ea82590b2a1ba477685a30bca16e42de84db00ba35647078dd51b6a206c719405d80ba0d6c1b083211bb237841b2835b056e1c0404b8d9d1ba60c242608bbb18ee18d46394097812e1ebc3fd83e71b412eee5df8bbb0d822f02a18ce371c4e0fec6ae4eed83aa0d841ad83210fda09642ca86e90e0a1c0cb39857707722b5c28785150772136c1b0835b06421c0448d8949129e31d63668e0f1baa0c146da4ad795ae351c2018e1295af0fdc2078d488dd31c14381850f0e0216eca1886e88fdb1fb47768ad710be10046f04ad7832a3bb43f6824915ae143c28a84db06c20d6c19084011c0a37346d58e332cf20c1425f8c7495af0654287851515ad59e637886fd1c1d3bb61278de88fdb093c3f68de89c5306546d647ed8fda09246e286531bb23cd40ca8da08fdb0924127822d03aa20a46f48dc51bb21fb46fc85ab1dda37d43828e290dfa37742f092af101e37b42e080911be2197c6f247ed8b561bcc2f085df255e15fc6f68ddd2ce602446f287ed0cbe3784b3bc5c31be159d62e08656ace71c1438181d5076e16842bb56718b06126c21483c48afb15fc2be8e20acdf1954226566d80e6011c12480a6acd711e423980e50ce23c22b34c59d1081599e2dc85c504a90f9e03584c107cd599631a8f98acc711bc07695acacc311dc30f867eacbf0de429690f8acbb183c6b454c58e025312ad6c52d2b5943261b691c8908f1f7c3e7d1ad10b24324384458d866a512a0f3c58d03cd1f36259848b032612b428093b68aaf0b842aac30506821f342ab86530aa9155e3e787cd108e194c2ab565b86be0d64190565989924eaab2bd6570806105489b56579d8e0ff475e46ad8d5a44dc2039110acab0b84b29c49f15c51ab61ef83fd0d594d0e1808653257149562db92548d5b44741fb91368aaf1ab42ab934280db0a6c03650f7a04a43dcb28c2e51f59593e84c849b211d59363559352a81f0dec297940f0411592e0398320aa0f541c88256118a5658449f65649a84a068ab23ce8f07ee3a427bbc52d0a863ddc6d45285880e4a12b22c5130a0a12b2b21c5010959590629a93b6ac7f142c2a84a0bac7a282c22e8a14ac7b11ac2328cbaa87f588ca1f563ba84a06924eec52b13b90f3629184ac83cf079c1e64a0188d211bc50048f986da23e2b1cc0db052547b6020935f23da0f32a17c1a1102d210628f8840a53b0dbc0f4929ca60350bc311870526014b060d192c1035d4d6e165935aac6f183ca3f56358b7a0faab19c33b158158c61c393c0a4d7097c9359102ac3358642088405213d02560308094878f00cc1e3535584de4d52ab2c3630062181c1a88294901b3c3c4064bb187022ec26d7c19d2ac92ba66d791e8946f2c04574952b146d58be1bd837706ea2f02b16c2f726760bd2b15c52b0a5a290ab14c34b06494c4e0a79312ac4f3a4c118905cac07164cb0154df81da537ab12d5cf0bdd588e00d801101bd483e9078542ac43172c2bb561f863e1342b0ec23f04624202b0dc2710c09586685183fb2155585eb0b8b0709ba2c22b0bc4e909c62c9aadfd5bf07ad585674a8e8f07f23a42b09c5130a0a12c2b08d5b910d527764ee8542ac1f14ac9f6560d86aa0d2c17b560b8a560dec87c560183aa5802a60c36f0522530414a56098c7612cab03c35d059651bab02c015059a054c37753a781c207cc9d394a49de3123c778525f859e497ab01c04f07b5261e1b781f329b2261c17a560183b20a42affc59b0c5557f69b58452a627124c98955fb82fe262265bc46b08ca32dc2758cbcabf318ec1ea90af2bef167417d55f59d2608d482e55f38bca4842af8c5910b2a0bdaaf4d5e9141957be2c983da99571b0c3668caaabdb0dec9a955eb87120e2c90055bf80aa56fa556d5eb09ca13ac55655eb9566137455c498786de261a693cd2709ca13ac68c4d279a4e137469155cf83aa573aaf4c45d142d579e1ec80170aed322664484ef19554cae27184e52655036606c802aabcb) (ReplayFast.packedGroup 6 0x166c1d84005800a00e402e8de08073193c0838de91a7e00e46f683b90e0a1c0c0ea859b2cee15da01ccddd0b4a00d432f804500b615fc03585d9105647dc77187e9007e15f49b98038807f01142d280350cbe15fc03585d9105647dc01f849b078a065c0b6406b877200d422d89470e06075403586f70de23924726881b03f2171c9f94107877200d402287050e06075408383e30942386c72185c30aee167c72296710fde1de40ca81971b5a365470482e325f112866ee81d50942253c2cf8df503aa12844a7859f0a2a141c25680350852116c4a3849b0dee33c2250c03507720114382870303aa37c42e185770b3e37142d58df52ce21bdc8fb882b1e750f8e01a845b128e011402d8d47085252ac5814107806a1974317860708b6251c6ee867d250900d601a864e807738141ad83610b7616fc7198ad71b9900d602e8de91bca001408380351c26387c1f186711c4d00d60838de5006a00146f087050e0213c46aa85c30fd900d632783b9020e379401d80450e0a1c0c0ea84a10b4615dc2cf85cf010a52ac01a8c730bc112862e78085295600ec2bd8045094247dc41585dd255e31cc2e38f5089430ee4382870303aa37c42e184a10aee167c6fa41079bca00ec2bd85cf008a196c2d285df0c9e377469f8dd9295600d441685dd23ee20bc1f885af0fd2041c6fa805b03aa167c9b984f6905b169432d857b008a075441585dd0bb247bc1208dc9129e167c3fbc6f71c191e2e8f78dc48c9f00146f045df800a3784278c05b09e113de4a78d88807700146f0805d1bd20ee438287030e02075401d85c30aee19342cd86711c9500ee0ea803b09ee2f044a744f780b6371411c8d3f09e304b4ae4403b9bba00ec2bf83b9008a1c1428c83670a1e141c0ea8df11bda16942cd85df18fa59e201dc04500b620ac8fb8ded13da359c01d864f084a206c33b8dfc83f31c14aff400589e21c1438084f7000a16e4326866d1bf9001627b8ddd0fee10a4215800500b607e44f686691ae907e66ee87f7085237b2002c005128e206c72081f90e0a0d941ad87010c9a04142e282b483f3016c4338d671b8a01340fc805b047234fc037811d014d13de6f88005128e377427b878b1bda206e382957c89ef13dc6ee805b13da1fdc3fcc42b1acd1fde0028947008a32d227bc005128e377433e85950e0a13dc3118ded0f1710a432e8ce889ef011465a8429085637b402d89ed09ed07e60fc8ddc8ea32c943608b1c8b131c04720884b219d15f602d8e4913da35c20fcc00503f23792278c0051bc907e60fc8429085613c227bc6731ae913c602d83419ace27b46f641f980b600144a38045160505b602d8429085600e66cb89ed1abd0016035816d0b520014022805b0e06141c380851503aa12b42be84f1103638842ef8829105a48dc3c5901d1b4e07e424f8d930326351c56f92cb00720b6471184b91c0222fc1a0855b243107e628a8507095a07e2278c16d000a02542d4804509e2126c24e8e0d1aae366437e8193244e36c44149237203913c628a8507095a00140fcc04500b62c1a0b6c0051596011402d85070a2a386c0b684ad1c8a126c583416d9596386c002804500b64dcc5fc8d95093a2c1a002cacb29560014035c59f03f1001e25d800709ed00165658045000a386c7228e291c121bec2c484bd23ce065c6ca40059bea001403580450b521bdc0b684d9846e37620b6cdcb09364a5a035c005032a367411b8da4800b145428384ad000a1d446fc40058b52011402d831f000a40746d0400580b61724a8883010a2a0f7c287831f09a61afc37b845b008a1c043fb87f923ee1e048f184f100d6377424d84d9000a05b2278c05b063e36820b6c4bd1a3213c47bb816c917f48dc3828703117e15dc2e492571b952b7e58386ab15bd2b5e191823524651d4628a8507095a143c1ef86bf09a237743a88df495972b2c33c8dfc9597016c2f8475189361bb425d8d1683f3016c381937317f21aca022c04503f21d4431d8ad6928f016c28c850708a227b4227479f98ee352420a8e2a8ea3251c02d85f10f3e2b2c9b4875098ef100c1fe8d4c9597251c02d85f10f3e27b40fc80450a32141c227867928611e7e02d85190a0e1e7c6f784510cea115a3cfc36506a61e7a4a3c94703f201146a884031c5d251e0fc8045083210046a447518ea20ff46f24751808a37820fcc0451bc210040fc835b00de143c03881b700e601141b283610a2a0ad43a88de90b7616e419584db1be235f46e289471b411d460fc80210e0a1c0c0ea96730aee16541fb8e1a83f3016c02380a7025a016c02380a7008a0d941a981231bde18ec9d685f103f238ac2008e3a83f3104c1fe8e2e8247048c20383f71c55048e70983fd1c2d01163a8804500b6011c03a95c907720d9428c81d51596380c09180bb005607e4989933683f3016c1b2835303f207fc2cd8294959715642098de48ea310642acc05d1bd10ec64a78dc4808b01146a3805d1aa2104c6a6805b026337bc2d0836506a62b2c4088294808b103402241298ea21562022c05d081e354403a932700b601742078d5100ea011cae483b903aa253c0ff8dcf008a101c71d4045839e0b641d883650a32048c0948d831ade02ec032802b008a04c46ca849d10a501760ea85950dd1016e02e921500b517866ec8df50df21784966882a98e7)) (q (ReplayFast.packedGroup 6 0x1fb68c4932e85830b043ef47b785961bba3c5ca0b08c6280234fc3990d3d1de6ae6881680b30164190476f87264aca3b0c33b074d1a7e32382ba8bc3466446a45d983fa0bea189c2c306621b1418945af87120c822d1c1e905f516260af955e86730ce41d3457f88ca150a2bec15f22d109163f187b3048915ce12781fe8adf14d426845618a6a134a2a2d0ad204609f478144f7825a120a1dec38b24850eee41f876f01e50ee629a8550822f0e5408b43b78a7614721d7c3f708023aaa181c36b1e61079e02081e6857f14b41bf920e8033251400c830307720edc1dd83af057e153c1fb8e3487770c0c1dc83b70246153c1fb8e36875f0ee41dd83b7077a15f4356854b0a8e1472181c3b907760edc1de84f708b61ab42a6854902460afc28e40298caa4d7a00cc3b70772006401489450606101c84f4303877242a2014c945076e0ff41fb90a0804f0de49a94021880e0fdc75a4019876e17641d789710bc21584462856f003206e40e188ad126e0de42a283028033006401480270042254c4a283b9076e223c2c480e1018e023472b8e5f1caa0fe433c8e5a8adf0ebc2ec85a312e115a690681a28ac317641d789710ac2168c4aa45618b5e0ebc4c2856f0ad215842b9869f0e1647a48d9860711ba15fc488812b29a11a7e2ec83af12e215bc2b485610ae62184431875b0eba1deca1c888f11ba06e40e188ad126e23542c6833b124624441b7935a8b5f0ebc2b085730d2e1ad438482d910c615fc3ae85ae8c9f0b2c1b793e48bc317641d789710052008400c83b7004e04b444781970b4612cc4a986972999177e2989166875f17641d7894509de168c4ba43af88fa176422d81b903860eba2eec1d103a61ee21d7c3af10e2229c499852d2b5e0de42a18815102e20748c391ad0eba45a40d181a50746018c099879710a517664a284e912cd17361c196628b5f06e40e188ad2bbe24da2d1c3b7077a48246e18523297913de2d1854f0a9613da2d1c3b7223a385c70a857c8b3f0dec1d145898ade15a42b08573111e53dc4bf457f911e015c488457d8a9215348d34559a35a2164a7f81a48a8b46b442c9387034510ae2158429124113de1db8e251c4e151c8d344f18d2e181ca6444d98cea0a4a253c5a7081a15fc3788f8c894317ec2ff82ba87c7122c73193b687975864b0a43c58b2e49fa1d8c0490f4d0d0625793cb09610cae2318cb483f318ec06d8dee82db11742348ce8826342dc11e9092820f14dc24140998882165c1ea84a7094619dc980854508f501b60368b371a52175466c406d80da2cd42e88b0a80db174c2eb8cd680b701041e540078b8e203a002c0071bca016c098800480bb015c4db402f8df22012003c0052ce6001c2e485c700ba00ba022c6fd1bb1001e003805b008a01b4b3c8b0e80db01b400280072ce6143c28a9679006a172c2688d0280db12e40369337005d01b6017806d097a12ec0ca8db4812738c425d90ce80db38cc25f81951b5500e66f084bb1bf100d626c8dc4800f156401a80052ce6016ca6a8def008a18ec9b58de102b2126416c83530a1e0d8428a82f91bd216ec2f884d10c3e16247058d970dea001a017cd3f005e0014b3980390b96378201cc02f007215646f04039805e378400296730b420edc02287050a320d9c287850703aa31f42e18bbb1bb2371402f88271bf100be00296730b420edc3828703005e16fc92880392956016c0028def08b618ec81f804500da2eec586406d806a016c7208e4313da38b46b740398e0a00141db87030b4200bc92896730b7e00d402d8def008a354c6a88bbb198e187c31d402f9a7e041c03080390cb200d4002967300b601143808ded1b8a27b46b3802f013237a45dd945b01261d84329806d020902662dc8df10d3e38b2035c5410e6500e601a80052ce6016c01c8d3f1bda37a44f685b91ace1edc6f84039807234fc2e783df000a59cc2e6803500b60114380806128b601ac04c8107012600bc1a04107806a016c088834081331d849a1809880d700d402d8dd11ba627b47168d62807334fc6e2800500c259cc2e080451bf2209c6ec4035807234fc02d80051bde181c1b28353052a05b46f080052ce600d42e085c500b637bc303836506a60a540b681950a1e145426d835b06c20cac6e28df91b4212ec1878c64806b016c0028def0c0e0d941a9829500d6116c287835b006a19f408382bb17c6049c5108d7d01da534c553410780b60014a6a8055076e0d8428a81d5020d05b602d80051bde572406d863a820f01bc08e80af247a13343c29483028101ae02d80051bde181c1b28353052a00e4b398055008a143c1ad870106c216ec2df8d3f09f24dac06d80a72b8a01c495381b70656330c6658c512a562a3202ec50f06b61c041b08515032a0c8401fc4d30dc500e6303803908b60014b39803f00ba170c33e403f800a59cc022850f0e02145401f85bb09a233246618ccb0d8237e201fc05b008a516c5824039810a0014b3980390ab201ac01f850f0a2a16ec2688de11bf212ec680406b8cba37a42dc8df0807f011402d94ab161900e633085cf00b6516c59040358cc2197472140058c9e48546ee803500720114002864f00ba37a43308c5323ee20ac3c540399bda00e401a805b13da1fe46ee4039806a116c4a3804500b62c0c327805d000a07546f48ded0472) (q (ReplayFast.packedGroup 6 0x7d4025815907b5189e1c58267075e46041b58d1905d60da40cf81c3274d0ebe68c8607006246741c582671a66156c3108627056a21c411481c319ad0086b0c8021075e3a9a438cd330b1e065c927477390e234d411e87729a6b39dc120901e9a670e2c68c86070062099c1b5804b29ba16a41d68d318cd21fdc0914d2b8d2e536a68cc36106d6001468bcdd705ed336615d8f0f0ff5335e00d801101c1335616593f699a30924a884cbb82b22102655c379295e537a63ecf85097a3e8a63bc37922fd31d62c891fc98e71b5c368805a92e314b4a6f463d84ce0ad48de8971051d0eee1dd863c8eab1d542cf4c53a35a2164a594c05a30e45a25fcc53b0e41083e8d688590346468c384405f806608c402f9447041d2f06142828b06d12e762dd869100b50c26184830520c92e667f383071fa92d5e6f795e108a52d4e03d9228961b17ec2e1805a9613114c6ef9024959321a443591ad0f362b2256ec85710c2461c3ad8ac98362214e0d188530349252629a929092371a2437240198032579a46cc01928ad20be00c8d2a90570064a3e4181803206023c2c0190f09203600c93cc8ff70064a4347f780325312382c01928ed1b9e00c8f908d930064a4546bb80324ee230dc01928d516a600c880c81cf00640734009803200222c0c01927e515de00c9230830700640c145738032480a287c0190c350fc600c93e0878f006492e40998032494202dc0190aed00ae00c802a808b1d7c2b284228073011c2b9403580964d9a017c04907ad001e01c8705006a075c02d80452cf200bc0038098808b011466440939f8a0c94111405b808a00d401c80931616160404c805b1c02384c11e85a9250e20ac414882f1e9648dc1f8922b203a0f1c6c98da70326351a02dc05b1bb10266381850f0e02145441e967880b71bf411e93810132016c04a8de080b716043818d491aae1b2494382d9105647dc7a5805b1bfe113424c86bb0b2e18446a94099847a4c1c0cb8d8c8127485401a4045807200d42008b0c806b00e42e78dfd000a0d941b3835306c200d43738257008a246c3fb87fb0126106469b8d57081a351c2ce933b0132204417a8d331aa634c414b82df04fa2b223fdc4191a851fde20c8d3a812700141b083530d2e0bdc2e78257006a0d6c20c8d3705c210040498d4907e60c8469a830515b9011601c80350b9e00143738257161e011401c402f805e1fda373c1950ff600e43738dfc914f1d743fac32d28951b9e1ad8361064200142e78253006a143c38085150dce00fc2a7967909aa1fd459e8af316621b342098e3c8ff700e40ca81bb000a173c12980350a1e0d6c38083610a2a0c8401f967909aa2cc459e8a412a562bca01fc50f0e0214544a4803e8feb1c04588835b06c20c84575850f0a2a135463a8b088a0f1c0c28385150d6a18b42ce84ae8f3f18b493e84ae85e3334c03340939ab2001469b8d4306b60d8469d8323045e1fd201ccde9012600e201dc0192b9e0bc201ccdfd0e0200e401d85e70ff5048e0e3873280771454381803b0f12141c01c8593095a17c433c8df51bca048c6ee8d3f0936105460c4039803200143828703007100ee00c80050e0a1c0c1a983612be200e645386e90aee16fc01c82510be100e62dd86790f3e179401c803b1a91229e2b59624824700146ec8dbb05c237d2049cde9000a1c0c1a9835b06c206540cb82f50126010c093893d06422b5c45387890245229e28a850f09aa00141b0835305ea37641ad8361064236846fc8309097e3012049c00506c20d4c17a8dfd0e0a0d9428c85070e0214541478c6517822fe462984f9095e024c2c88123169a2d4c1e08e21093e364a091c005114d024e28a8507095e1c14632800506c20d4c17a87030d76024c33c8123114f23646de8dc105c6361a091cb4d11961ba409140938e0600141b0835305ea145428384af0d76024c45388d9169a2d5c1e0860d1c39236691f82e105ca3642049c0190e0a1c0c287851511b22e742bb86e90c1a16ec2698093173131962c78b3498a7141c28a851906ca0d4c002828f06c20bd46fe870117822fe427c8b4f095e55745c14bf988aa19e42a78732978300146dd8d6704fa37b25ddcc1f2aba334259ac6730c492c3690a8de0961700146dd484f909e0e8248dc4191235206e002836506a60a3c404881a807317c433c85150a1e134401c8de507fa330a581c5bb0dbd2b7e09580e495af1c0c38095349597156c36f4a0b86f22806a5881a48f27006414a8291015e1e4a03bc26711a60e441b48d9b006201dc303832b052126de00c839104ce0b2c8ce94dd033e5594a52802b2b76548a4c2c38f1a3525fe1ae834f05e925d602a8def262a4b5206cc01901a603624b8c0190b360022195c01901ce00020b6c16d065632ea4b3c0192b964f324aac42508ba0cac6634953867e0e9a2c4d18710ca45a42c493ec929f14dc3904947872a1c9a4a2c46f126f0e14b3249339ec2562486a49238716475a488c52b0afd21c68138e95047642523f5c7eb10e208bc96d48dd870a49aa462c387271122fe13e90b8915b031c78248a7800a36fc24d8dc090370d9440d488fac4e4092438d05704664252433c36b2021212e2a0847c907f3acc75e83f91d9d20b607580bd025d209ea278816903700141484805800a0d941a982908ff346c40d847ef865a) (ReplayFast.packedGroup 6 0x1641938d9b11420e5435f88ef01da3a0c49d4111a92a167a00cc11100320d2c2d74309871a0c245cc8fde86130c3c1849056871b426c1848fe6803304441c485630aea075400c838d0d6a1c3c46688ff1176077c816438d82220e241c5870f11da0e3c495838d00321c2442b918722f228d443e47f78c1e11a46b4470f803204441c4838f0ad6158c2ba86e10d6a435c0eb9063060e42621c6c01902220e241c7838d113e22cc2b585630aea1b8445886b50d86435a2b8c6c30662426a00cc1110fee0064303838f07120e345488b310ae21a8c48b8533238e4e622b8c70f122900662ba838f071215ac370838b071a00645938a911662183c86788c3122a263447d82c30a66237200cc38f07120e2c43880190ae225644c14b3192521a8c47f45718ae215ac39884730cae19fa548c8b10d4622724acc70f120b13bc48a470f8d4625a200cc9050a361a5c2b8856b0ac615d400c93a50aea15ac370870f0c22433c461898d12521b344bd49058a36148ca38870e91871a8c48b86c311fd1c3e38789048223001c08848bd85ea056484b45af83b6075468b41118222235a1d5c7170cba150a088c5af02220eaa387c6a312b10eae0ec801f03b60da400b800082230eac2d78111002e1c3a412c60f12491c3e78481d504fa40c200bc017004a049c06f45af82221c3c1b595cf0b5e22f40e38824917b0dacae785af002e009445e45af8ac615d435a81d703aa22d43fb85ae917b22f446181c301bd22f60eb81d504fa22f2461c1d703aa3be472882311ddd209646181c310ee50843c391870376225c29694df031222da387c1d903b60da40e18b308a371c3c48586a11229044601891bf0222146a2d7d02d20c608c474c451b86d6146c1d588251522070c0ea8879032a077c2d7887d065e40ea548c36b0a3620940ea81d7038621e40ef88bd9cee407c11a900e911f407c746823120ad20960e1887a8e1f1a8c35589728a371c3c28d836b0ac615d41d586b5014a2a4486c470f83ae0754128851b838621da088c031237e04242b8856b0ac6005c00f8b330c4a578c088867508821d7c28d9559014d146e0eb81d504aa23dc1e588bc82232ccc00b80250212037c1b581d703aa1c3cae781111dde3be477f822f11720b849464111ab9e075c0ea851b111e04447468e77045e3a02387c70f0212005c00f80a68e1f15c42b18625002e009408480df06d6007c2ba81d52ab21c3c59a86b50376065c07e8cb7104a336c81295972125336e98e810d2b2e3bfa65bc017004a042406f8edf1ed21422599c3ab21a12cc600b801f004a037c0004b2792261a8c4c5498393061a8c4874a9191261a8c43d4447888e0a3a106c36d002e07640ea8025041a580251ac0a52b9d28261bc82a6936f0cb44a6c6a72a01240e0de887491d706f445945af83ae076c2d7485b86f20dec45947cb85861f2a40cc81910b523262b581d70aea076c1908327072a1b7a438c94d0d46240a3a5c2df0e9648aa412c89d01da23aa3fbc8e50d46232a3a7c52d0a66342a397d5c7074d1c3e0eb81d92ab2199c15b47058d7e075c0ed884511323e0c0bf88e924f639ac46445a986960c8228dc0c51169142606288e489e31aec3a743af814607ac12842eb8c8e1ca20dfca03024711ac2348a2081cf11bc5c9405d8386048cab28d1907165374133836b06be52942d483ad05d60be417a81e92496039c58b83af03aa26dc93a8df703564fd40fc81bf0e5e203402e86af09e22cc42758b2689e313c42728af289e31b1459141bf86be066c1b581bf14862bd459994bb265d07e6288851709a106fe93a85110a2e066c0df8a350d9a134451e41bf8c5e144428b870f02be136c58e92a315d9048e68c838b29ba099c1b591bf287a048c05e81bf09e246040fa804d0b521fdc2bb81f901b614240dd851b0a5658ea28dca090a8614b455545098376142468782a9154d1426237899f055228920fcc1c304ce34648ce81230716466c2788825230201340fc40098576002415a41bf8a360e2c68c919b04ce13c48c0882503ea14240df41f9a4c6335c91041bf84ce13c48c081231a320e2c8cd8825037e07e40e38870837f048c0e38a910e0a06fc4384a91823e21c2382c38b04ce34648ce919b024613c4412918103ea537402685a90fee071c15a922100e602041e58cdb05522a42278c2eb02460a3427882fa8a37048c05e838b04ce0daca1e8d19237e5374923857724da16a408f80dd2836530434b86072519048e68c826706d64c54147851b0e0a048a504d0c9102d21c602b8a1e8e0b07cc2cd838b25c2248c2fd85b90e09048e1c5836b04ce0a3c8d481f31a32466c28d882f233a488407a80a702450bb61bf8c80824734641c5836b237e099c14781f329ba46a48ce851b24421fec8cd882f01ea0bb498a859b287a0bac1d688710012519c8fa85c91a6634c409187310c3e0f6401084b3141250cc65b84671991282602b8a089a6726149ed4d318cee1162438c38b06d6099c14793150b360eb469889228c4f55f4147451b86d6099c1c5943d05d6146cad9863c8a3749b403c89228a1322ac91c892285d7099c68c836b07160baca53956506d10bae1c5826706d6346431380db009653742d483ad05d6153c3388482875f01ec04082b485d7099c1d7918106d60e2c68c82eb06d21424313851b089e)))) (q (q (ReplayFast.packedGroup 6 0x22f68c38865291a4f4c6d448bb83da48d2028cdef00a212ca45cd1f52c3d22de34085fb0d0520be0f9882e863709640238252862b0c6c18a8368916b04cc031873e8bc7018c05585e2916709244f648b185a25022457c13320950a261448283259122a60ce83f12ac9228e1bc88a1a95e45a244ed4d508a504c609890248b4b14ec2d2489b917e3c12188c37d062122660028bc082db25540b645a582fe55ca04bc5a5012d225e00291848773147c1dc41db83b62e7244ac36d28e50bae1cc82ea91270e2404348918a3e4e92446c59124fd1b261ab86c88073165401c488b8c324ed213bc27d04ed081e0e78206910f12e4995487d8e02528a43dc155130d21dead595be90df0d54b0347c18b1e1f0242dc58f2b791b261b286c8908b14ec6398724904b0b4c34a472f88de2c82387c0db297d177e06389208ae30e641b4451b911a23520ecc3790a5a597c1d2810d2315072e0eb81d903950e4e0a5833b0ea90e36296918c868745bc3bd42fd86f2527216dc66b0571006600c890083970e6416d41c183b607541b782f483170ccc1d140198252243c1ce81d5122a062c17e88ff039616343ee8865272e245c00c894d06e1062e1c681c1093204a4487891503161bec0e5c129121e070424c891503162a44296837910de072c43e878f054e1cbc09980632a59062e43781cb29b61c2442b8863230e1d74272858d121a23fc0c5889d06f214b40d8916900c604cc56e418b83ae076c1c9818b0641070609481c1121e2454275890a838304a41a1851b038213ac19d85e127aa22a41bd837512ee2474272857112d916be1bc884707490e360eb81db10890d0eaae896e83131a5c0c44323a80e154214fc2e9235a0d0c9b641c1922a55744b94129838204a40ed81bd053e216c7c1838c85fb0cec19a88fe853f158c2ba86b5074a4d4c3ef851b235a0a7a0e0c1d7025216bc1a595fb037a0e340ea83a505fa4d4a094c129038206f444f8323038a52bc45188f3110e4dfc4af432386f20ddc0de889a83830c8c2ef81c10e1e0de49d8860f037a2262387d63711ad07062ef832312f223848ba8891038222bc1bc8531106e4f549e7815f02d22c9c43d870e8bbf0c8c4b481d903aa177c9ea878f279e1a8c05e8607052e0dbc48345df864625a41bc83a70fbe21649d0888b0e110c8e191897b131620944728879122a1e5c1968795125206f446488b102be177a412d63725520de444981c111610c8e19a833f0676209443b8323116e231c1bb963690ef15ac2b181d703aa566445c88791169209643b8825064622e443cc36f0b5d20960eb88db1196233445a95e51e52057c44c83790a62209243bc87910ee2254489892511223ca48bb8379115d2256b1b92a906f2240a43bc8c7255221da43cc1c10646225c463887386f258da191c56b0ac6075c0ea959885fb1a5c3ef945d05f504a62b585750dbe0bf443c837b112a25ec29783230a5e21cc1bd81cb037a22c446a8837279e4f543aa878f0fba057c0b38583230e219443d81b11b52500448a80ab0d961b1c2fa81288647075c0ed83270646057c1a583930b5e22c448a94cb035d225643c837b0aea15ac36f81d703b6225419d83270646057c1a583930b5e227448693c12306523244ac87906f6075456093d50eaa1a5c351814305f62432445c69703aa06f445494e5152121e62ba856b0dbe2634445898d03ae076c0ea833b064621e448b488b83b2075444a88e9114246b442c81a50e1646cc05e86071116245a450c7df11aa23aa44ad175112a22843ef88d5038222ca450c1d5235a21640d187092366050c34b82fb122d0bf60ed81d5114225f4495898d11760dd42c693d50fba1f7c34b86a3230e46b448b932f034622cc0a182fd06de23a4a1081c1112922861bd88bd0b3e1f7443288a12782257a45ec8bd12f624a4366940e917b0cd448f86c1281d22ee4958335131922864bd8d8f125121d629b8874913f14dca0b488d8fba461c432870491170dbc14b4885865a220e9cd870890ff1f7c2c6487d8a5a20da43dc1d703b607544c48879869622f22f0c33b0bc246ca43ac72b1afd2096a5781ae8e1f2094466401983360062382d351257e50022b8c39303ae076c0c58d608a1314b41d1878f0fba1f9405e91870fb606c42a180eb08b604ba1c6c37906ea227a16dc647056d0a7e0d181898286210202cc29f20b90066380839b237d005e2b5856303ae007c0ed81d5004a5564ae78197146a56640ca8019002e211402c83271b3623241a583950d7e03f417a81890e0a0e3445888fb131a245412f88c501da3cf416d8f52871b007c01280fd072a0dcc1d287dd10ca0e3444e833b22e90e366d488fd122e03b419d8f528313224c43a889510f636a48be954c802f06244498883002e13bc4464017912621f419a8375032a240c00b8fdf02d2222c284888508e60e32284cdc710f10e3629a856b0aea14846bf86730e56115437094228313235c0ca81891252075c00b85091dc9062600b80c51dfe1bec92c4019ab9e06542b581d5146a065c04280190aea076c49c88cf125e0e3448c870f10fe06241a5839905ea1b8449d8571120121fe00c81bd09de24d2387c91910fe15ac0eb857506121b84387876301d64a2a387c8ef10fe075c00f8025114203f40768c54871b28d443f95cf032a075c0ed81d5108a) (ReplayFast.packedGroup 6 0x12b2202c405107d32dea7185b708d632667638f7d02163c9a639c3cf079931561e3932c985711ac2328cb497e748543bb91d68d2b124434a4bdf993e4e5c6224bc182fe4cfa52bc17d14ad2e7667584eb19c52e66211856d0aca1b825c7c267051d2cd62328c8e95072a0c2758a8895bb11946754a678d561a845354a5782e6009251ec1d7043e0ae2089c97101da044a14fc33b053e508251ac21f0dcd1e063c0800e93170dec8bb4987a92a16324c1c33526c522d663b8da8906b1e5c46a47fd88fa19f22cfc7970b3d15fe4b89187102a14b42bf40778ffa071c03b47e399ae48f23d9d38d298d01de3fe8a1d130601dc64c81bd116a45dca3f83a50c0e1f743ef91ad10b234145c78d03034a46cc13380bd262a46f4533834b2ac1091e1e884b280ef287444f8d01037a326438092a9171e099c6818905048e0de441a8a6705960dbc6d180770fbe254c51e42479a0624149a9947f074a1a5c30387df0fc646b43d981a5034602f40a18c2b06de4a746618297130e2c740ee833f048d261e66185d51639260e3fe8a1d130632644c3898b0fba461c0de8add146a2a8a4c3ca1d10ea2cd45ef49838ffa326450e81bd14ae0e943ef885913062e144c3492b8bce24aca1b47fd99fe18e668184ef198518de34286390c6e1ff496f4b35a94233923ffc72d28291f0e3e187fe8ef31de42a148d791ae150a599d1ad29312cc62968aa2964f11aca134b0d92e203b4741879510b224ba56ecf9515452b2669c877a9583031c076917092fb14b48f88970903f1c0c40f48b586f60de455d483586f225f23fec8350ff9125e24b83da804f009c45a45e3804e178a548c0271591214e01388528d37009c34d4207804e081a3a3c0270e8d003e013800e8e7f009c39f47fd804e1ff23ffc0270ffd29d601391908e9b009c3a64743804e1d0a52bc37906ee295a51ad3511a0926fe355870c931b0e5c0cd861f06de099c9239315287a201406e81d729ba33624c5d21704122fca4c3cd0125522e3a4c1cd03236630aa4bec37514e907660ec8a0a822f084c08b80eb283125ee7c7836892f32194a7a4411841a104224bc015092d25de1b781e90596345a4b9c37b22fe440a1d5c3ab242d25be0eb82ba92db018c077896ba35a21644b542998fba215c14c83a292d7009c0d181a525e604cc01b934a861b0e1c8c38865061a1f4a112c2cb044925a69cc917d0b19259e1338391233a3d24a1e8805043e0832410c0270a660e1c1d287dd10ca1c5c38a85ad26a651fc1d5869d0d5220824b2d351118f231c0d2496187560822463c027118e068a4afc3870f1e35e40d24943804e1a8c03191b329b6218409981490eb605ac0d2933d0efd009e013896b09de250a49dc5c7127525763c3881510ae0694a7f854292b3029409749558a760d2c1a88727285a1e124a6c59d07a924ee90383f300f61d8a49cc49129010ba6161833105d124d6245853f09a924c636d82ea925f1bb4384492b814654a404e8024836f12fc88741838a7a060c0db480384d609a44014027804e2592494c39b0db64eca492c2eb0e79247e1cd921c923b191cab548ef80924f5a013c02711dd1eb618787ac92331074015491798be17a2013c0271285062642c91ad0346062438448a5ac4648a2013c8a512d613b4273802712b9245629a92a69227072c01283d1095d24461f592290ab600441ec490f87b22242321c72b07d64eac321490d8b8e0fba485c3d707aa004499346438c86253a484c55d0845241e00983d8920b46cc19d95b6920746b49c1490185963e0a452c1bd114923fe19a91aa91fb1b6c26b48fb8fbe577a479c75d2bbd009e01386970d46258465d890891df071c49848ed8a7a4eda475cbe301da2a9a02fc30f00bd23a60f685e704b523969d1933091c31abc01548dd8a1e06da427c37b04be213a208c267069a0b4414891bd009a0092202c40522460fec89f44058822101488848db9222235e8f9877a919f0e44a0948cdac1a26223ecc7d918721aac68e48cb845e4172460c4412b5522be8e2939691530dec1d186f50df64e7cb0748798a5614b455a48718a8614ac2968ac709d62ad213dc34504f62802424c61f23d508d674d823520cd211625f84bb1fd9203e16595d4901b0d548e043ab8fca1f6c3ee886506f614ac1d5947e8ff71834a3f47939fda12ec7f941e585ca21240f24017802e22a23c2c017108913c600b84f08dd3005c58646bb802e31ca2c0c0170f25036600b80d88aef005c4b34575802e1ba22b9c0172899060600b81808ad7005c3c24563802e2032287c0170ff50fc600b86ba841b005c2c041d7802e15da0eac017137d060e00b81828397005c2b941c1802e143a094c01707e1016e00b880e8057005c02d4025802e00aa00fc0692575005e0eb801703aa1fac116856b0ac617ba00cc49f007a22ba00bc8c1002e075c0ea8251032e070400f80190ac615d435a90d90252260c4828870803f083400c88c103ae007c0ea80250e7a1cdc0e58251146a04046b2420d9182005c2b5856303ae07540e1820d2b3104a60ea909d2b1e3ea200cc8c1002e21e40e381291182158c0eb857503aa1ad400c88cb205a094484c81972b2d232e49c86a31201232680c88c9210e08c476448c9847e08cc74348c7826600dc2f148c59cbe09f476a48c388de597245fd39f2c61)) (q (ReplayFast.packedGroup 6 0x2fba18ac293052a07a40f6835d078e2ac40a0428783d637d494d82928043384c0918007040a0ea41b680e326e20c5466b802102fe012c26b8607051a0a1c01892c904a1008600383a906da204c70a926f0b7e096c010880b051a49c466e4e158ace096412885bb03d20cac14184d729ce0da2409d2111b190c5600381051c1a14ec38c85c509ae07e4328807d04d60c544094e138246081490a8e0f10be01d43af87a50ab6094c40583d503d21ae40dd8aa91bfe25f45f74e0f87ce3632458c19711623152412c6d51049363612c8d8d04a1012e1b6817f0332012c9679267004607a40ae4e0d84b209442ca8edc8f3f1e7c2584d83a3d6360c1484115822a2f9e55580ed17cd382e2028f99199538262ae81fe9c0b008c00a957903053806afa90928e071c0c30c88049bff37fc24d849d032e3ef26ffd119032e127c7d84dfda04a37e66fc823d045e42026fcd0f5046641b26fbd36509a136ee30c8dba9beb07ac1294df184ce0db49df91ea9bdb06ec1024de98a2e2ad26f2c267162e029c023951a8f9f1f3c3ca4623a426135a250c38b04ce0db48f58dd50942188a6f0d42f0a8504de0ce81369bbb07a4a4491a89bb3480493784d69baf1a0445b86569bab0a542cd828e9ba7120c0714dd1903e18622fdc26701fe48f4009828f052a4ef42cd86230bf6504a55ac5152a920da2558c4912a92518c015487990f2150c40a918712e22ad449b8ab09b9f179cac04dcd81da2aa22dbc419081a3aa2102c541039216dc4b082049b9714f40bc88dc9b9311ac6424dc5820631526e0c7cf10d108161028c869b7f11bc64e4d519aa22a026dec53b282936ee1b791a4831b140c9814185831a061462a4a0f946213bc5074db584d600aa6d8c5410e6d36b682f89b29b5709ac77b4205840a15042db89610391369e1b7934e90ef0f542ce8876840b0814a1946358c6a28926d2c6bb17f1366638c8d989b3b1ac46394d238916134403f92a6931b0e5c2458d91243908162a081c9040a16dc4b0c48b02b205e494488ed10be0662102c541040a072231bc37b06ea29ea1d5caa127422aa2102c5b7075608141cb826706de066ca1e924703ae0adc4c682bb298208342e585c91a4508161d5865904ea081431b478599fa33ec9cb8c628c6f0c441d2831112c2109431b431186f60ddc5f34205875616dc48f890101d635341d287850fba1f7c8d68859034a068c05e94d12a121ef45ee8c63163608141889461054918de3ef91ad10b2068ca8487df10b21f74432895b19fa2f74384870b0a561c5cb0785830c6d25861d287df235a1dec4238ce287570eac4b084eb1a1a34445dfc46f2c150eae1d585b7123e367468b80eb06862e724b0ccfd12c233e21d5cbbf0756211c27583a506f634421d5ccfd17ba0eac67c4d4d86ea0ddc5db4bbf8b6e24045df85410b6e1f7c8d681a5017a0dbc39e885101d21b5c6a64da18b7a135a5dfc3a506ea0ddc5dc84eb177d36761cb826703360dbc380891f0ae2537407d80f90a1e20bcab84d9b8d424d4a6ccc88b0d75364e4ef955d143516de2db8d89944613bc50149318a7624c26a3caa909de2a32533ca670e1221843ed8a8f9a8e150a533ca67156613bc54745b78a8216dc0e44d5181da2f1264cd23d1833037462a4bbb89aa13440be93188b6f16dc2358c17190a1d164828cc88b6f16dc245853d0336001c2a081791b224a24476891f2746171c42f87370ebe53e400d80110e8a150423e80e101c51d1629183cd0a3a112c21a8c988b6f36646438d890a8216dc60c847d0e8a247c6c895792a7e057430f8d9301aa56cc01245b78b6e13a42778cfa8b6f05e46c485b7072e48746c88bf30a26135c35f8d512c222eea6a8c2670f0a354432395050c0a333c35d45b782f230642db8d518db635426ccc46b182e55746604d97a6d60a4a3a2c1790c3e14f41cb921d1b221d146c980dd11b93656aba81989b2738fc1494d9182f214f4944890d09a536362ca85e89b13048c2a084831b0f1cf48604123824611bc66346adacae01243564d238366135a4fed0c11ec2043c74d49f593fa13bc4fa4ccf8bce19f260ccd2317760dec6678c1909d63072667d55d2a1a333a6c1c04d24c534ce9268d329a4711ac69145b78b6e465c1d187df10b21c249d78ccf27d230726bec5431af3205c40e875d106934ce6998a269ac327845138d611341348e64384ef09d2582c6914d7586964a926b8c19d280935be27784e918e20afc5594d67952e0afc62c47cb865a1f2a62acc5501aa00926b1d36b27ae0a5a6a6d449258635322b8c70104ce15c26b0c3792a95357e19a88829abb19e482f4d598ab6157c2ae82d72459355e0768bdc9aab3c94762810b1ef535466a484d69a9b09ac14a4d49a7c61ddc3b148eba4e223ac7ac4d478a5a45ec2758aa09a87299c5594d3f83d24602607cc0f18261aac6534c0f8d461a8460747858736185c30e86bb0f0a19a49f14d3b8c7e181231aca210c6a274269cc9f109d627aa514ca3109d628a269bc503266534d651893a1145134ce35589e28c43181401546198c4218640154c5598aa0092698ca0f1d06266a050c6dd0daa028268cd4412181236616586dd11b1345e237963c99cb01ec26b4cdb800a549a5d8c67705290e161bd8385176133662358cca9987119467648dd872e237241fd4d52682) (q (ReplayFast.packedGroup 6 0x86102953b004102862af85f28043008410281bb08b602845e6811389de2f92050c97d1a8d024e2358a8d02262f32010c2050042024c0ca83a9014206ec1b685410e660a24413822a851319cc90984d70b7617bc2af85950dc20a44149804306ba24f4190422b8a82028439982050042024c0dd8825032a0ea400381312b92011c26b8de3045640fc2e086570ada157437088d903fd08ae0108093040a06ec05088250262011c053801b032a572426b85410e66065c1b695510c760f8c438881710b24eec0d5c2950cfa09acb3a40a1840a1cb409180210be214ec04981bb032a08ac09895c909ae4edc38c8a8f102e21649dd88ea8127001c010820506da15041d4848508b611f4241861f0e5a19e4338888b0376189c6ae87730356024c06e80d514ae49dca7e828909ad024e14a835d29fa05fc1928093033202849b981f50b4255d412183cc8c4f58ac31385431666205a242c2050042121439681bb104a1c44413c46b19b233245e68b0d15191c463889092904b08ac3e0c46b160908ae11584ef03b51c467008241216e16fc2f78595204a08ec74944858246081484980210be242dc12081bb090a2c8235cce032b920a4a313d62b03b6150c40b885923662b444be8a3284830904749448583b61744582422b95a625f451c41db95b625f45204021840a54ec01041a18dba0c9a0c2c4910dc1008e0f4897f235100860c280230042122c051809d032a065c62a920925fe4c4ca0483cf0d1906160118021030a065424580a3032e06842808340834321e49db41858046008410281850e5a122c051809d032a065c6ec8dcf07b212bc25983e31a6e171ca7c4185804600842a087330a760654953885f276d060e0388075276d008e010820507520db42a080230306209c30f88e92aaa061431386d50dba209401582951116035433681992876072a0c1c0230a8200840ed81830cf2493c12c845b11d24804245822b276e135c293927f050e4bfa0c1c2050a82008401181db03421cb41d480e301aa060c52b819902b2050c16a84850a5a351a242c0e3017a378216ac46b19b233245468c1729d631420edcdd301ba035452b82d50f824eda011c021040a0ea41b685410046076c24242839ea22b720edc1db08fa038a0edc17f000e23a40ed821b242a4edc26b85110daa36d496441db91d22624193825904a23834190927f0ce618ec14181db2c8a1812242c5a50e650a1e0a1964884574804245822b00fa134490885010ace064435a84b0826f122c0c8813b09664bec26840238a8211f409b88e9040a06841ec80070042122c1d4836d01c649841438cd701c219cc01182691a7e0da4ac887a526ee590c26841a1802207ac12d95f304a104de1028541090a068407140218e2204dc010817f01461ae2413c7330a761a9436d8827030a189a413c1eb2aaa599c9614021826e1c440108205075215040bf84830c3e19e433888e92aaa096444586270436204a09bc1370e22008422d820506da15040dd80a3013a06540cb8c5528120d74241872d176202f44138870826f1c44010820507520db44258679249e096430f9555026e2ec41348a571b2a3762425c0210a82120a412c35d04d60c94409c6d500551fce24888248e23212c0104627864e0c94168821918a90b569008e0e850f335c12c81150ace48420d0ccd7000e204c2b381150b7616e4143411587520db4aad825b249e498407082830046566a025c6270529008610283a906da0084396804b0c3e555408a80d514ae0b540d086b9813a22c20d0c2050c3e555408a80d514ae0ea40cc8143034211ac664953319810b5630f955501aa295c09b809d032e31546d3940906ba0b5414880390cfa4c647bf4137aaaa035452b8199026e55d40f4924f27be1fcc900831598ea135a08ad5fd0525012e10280210e5a0ea41b68315017a06ec35c817f00960214021955124c2001c13480b3103e30ac4388115102a14ac432887909ae1afc36e92c90e2208346e7862f0c4121e690a885f064d012e0258673051a096a35cc315040a335c01083a906da21e40218195032e5544930800726e2376401182691b9e0da494c8c2b0d72135c2d1959090f30c54010887919ae37640cc83af27be4a0a43cc20503761cb40af8c2b10e235bc40a8d67230e52346a34315840a0084396836d01c606ec051819507ae21e461586b909ae1b5436e820d062921e607180a307ae30ac4388817235a1ae426b940b1bba37fc533877b12fa2f6235cc09d10be1d7c3d2880b2b6a37fc67d43c78a06140469b885f09a504de06e8c551bb209440028283026d008610283a90a82048c01081a10d72010c04e819518aa124c1e384d30f8314ec39946b986da0f1c051809d032a065c62a84932812134c1ae85010a1a358c22843c78a82217c03a9319050f261439941a181c602f406e80d50306295c5478199102e050c0d040219c2600841438541032a135c36d8732862b0a4c14a81ed1b690a1e010809d0042384c003820507520db414380432aa249840118269032a065c1b484d71bb256440f4874910b647f417d4287840a384c0108123050e156c1ea81bb032a2a3c26b88150dae16ec4328dd90e921ae46ff8784850f08145a28e130042048c1d4836d24220a1c1eb81bb032a065c18a83c90f8237742f48ab108ce134c6ff853b10f2) (ReplayFast.packedGroup 6 0x24de1368024925f50e45b448fda65e2d6a08bc38f022e51ca47cd1cd289123ae380839929ba099c1b7869f278e03d400b81290bda20aa46cc26d106d22c61ae834f05f122bea1c89c4915314a4682427b86f64de45d1830d04f61c2a44cc37b11520a643ef886510b224bcb07487186ea0de4538485b942a50845c34849a366215c8c3948d12864d42140d193068a0a02156c645055920e64329187291a1c140af92bc906f0e449294827819a2642412c0f501ee00920fcc00503f11f361a591c88f6751c452547798a761aec175474b8a761ffa140d439019a0a02388c45d08ca280a381d1e913991be62958aaa8b8b1874a294059a17601647ac41f78b8a52e20adc6b102b607da1f2c0c707c91bce06380cd13991b8659a89f8837f2f9c5124123824606fa35cc61d199d0bbe1778cda8c9b1bf4326463786f218da352c01d00ed1a4613388d28c4f0424313468d86f220da2c4c52b0b11193611e874a8c7b0ddc1bd837914bd17ee1bb837914b517ce6618a2489fb323c22e8c8488c732742318c8e89b747a45ad44a18a5a2a02219c77923d2184427e8432888b51c44e34411942218444e343bd8842586a0fcc26703f10ede29d86a50db61c421d4c903102d0bb655a83b6803b00746c442d59aba3802146c5bd09a108d611a909c85070db41414205847e40c20ffc469126d04de5dd8984822b13bc51140938db605fc193405f8c7636dc14840398b6a017a00ec039040a007444a403b8a460f3c2574039840a06ec08182d500760bb400e8205022a024c30f86b906da40440ca8197075a3cc447c84d706aa0d5c0ff82950cf6110c01c83e32b4d024e102801d05da00ec16a81150c3e0db480894430376021409b86830cfe02f406e80d5242616e40498a570bde496c2c8885b032e1f34146411585aa00ec102836d003a4044a218541037617c4241812302290b566f6810305da0b5430f8ded007600741028d3d13fa111422183a9091612bc1e6937311f10ea64fe845b151e205c8d693831a790b566f68103003a0ef2146cfbf21f6535c8ab828785c6127c601403b840a0db400e901105da06ec08183ad06aa0d5c1ac835b071e561c1d484110c3e1e8c47c8d3f01aa295c250888b051a19ec21c84450076124428e852705aa0a1c0cc44a1871e06ec16a862f071e0dcc4fe866f08860964af58e0a8823040c1dec541090627f21d4c195032e0274a048c5485db0074176428d8cfe0a3407142ed8a8230ac23e90c0830b061426b42bf9b9a2f920f3c42f03cd0af62f3802a85070e3c1d641ff9086170495641db8712207a09bcd191ec1042e748810b1e050456842915321f608dc37e81da80d70414a2482bc80430b84b28401d840a0084133838b037601ac08a8849174e01ac1028021022a212413380bd0e5a150400e81bb07160acc336923d162e096482f962b0f8258ea08ac541040a0084035801d0376099c1b68115124601e491e91eb1baa1b846cc8984822b150439980210a820814035801d056601740dd838b04ce0db429d87192b3e04546f880d514ae135428b8327156904562a08205004201ac00e81bb10721c6429d870100ba099c1b691d30ac6124426a817d23be02dc2c084370c0e04542378c2f2aba33e208aca8f253e205a00ec05d0716099c1b6926d077a171438181151092187c06e80d5052204dc0ff855f003a07e610e841106560da200ed22123ea007416b926903f20da209bc26723a6085409b81d6822b1ccc1de926d07160db408a821d1f060b4c1688c190c7904561b6838b24da0ef414185c504ce0afc30c8491244247d40be81148507099cac38282857f49b41de85c50e0601741c5826706da47ac14880dd01aa295c141922123ea07fc00e81150a2e3562141c26723a608542b181379b5e3152035c205004201740dd838b04ce0db42a0862700d605fc40f884b026e209410687330db605ec2fd4137804201ac102862704ce0db41c5881f00ba06ec2a0926d077a234c31e80bd026e1cb4338866d0cd21934a638317057d04de2a087331a2e15042408021040a49b41b6862704ce0e2c035881f0c7a234c02e87b3026e0a347a2813108ce17ca09bcd1700d6169410280210c4e0db42b882d100ba099c46987b30a821204936838b103e18f40bf82912a420134a6a815d08ce06646ff83a8822b14ec38c84da80d708141b680210c4e0174133838b037604dc08a80eb104a01ac30e86730cee1f8c41c828f11321a34ac8828308ce45ec2a18815104e558417695ac822b04dc10280210c4e01740dd838b04ce0db42a0926d077a171403586710cda19a432691eb100a0a4405e8cd719a2488447481150d1a1a4415fc283212642dc15f917b2c7501ae09b806a857f1bcc37c9154826f0814010862700ba06ec133836d0e5a15c409b88250fc620e46ea938b05ad04de10280210c4e0db42b8872d0a760174133838b156a06ec2a0926d0942120468b871920c20edc29292a702be05cc9bb813708ce2aa415f8c6a9097087c0d048279552298c55588af14e52096133836d1b05193632686450e6519361c5826706da04641b4864d0cd22012388c2b3064d1b8630f87328c4f00c45a2860728891046169821f082117ce59d94f7163112160bf88fc876f1c041db43a999e253dc68f43258b1e544a144c5030a02134a115c53b0d49)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x524c0ad88e0961b0d741678563056d283e38087328f831f044d94185830a134a4b8c36b28e517b6133836f0bd91946136932c8c73122ca3645cd9a1e11bc512457f97ea250a222c639088a070c03b44458c7217340e182071682194400e857f088919460e1801d0f65173631c81c30b9a2d045e18639003a0c0c3288a110a5a537c3ca91ad28422e2c5868b888ca319442458523041e1e544b88d8892fb33645074651a86614b4a6f897d08d61f3c66045cd8c72070c5e18b410ca200742e68a1090b7250c0d745cd8a5a537c2e68795235a216a328c207168218e45e185410ca21ccc081812309063df40768d888ca32d04103853b0e0215040818e0f0916148c0ac84b11b3a194490481230906159420e82b10bd236047038e3901da1bf45114e0f9c1e33e42e68a1a9c1f1f3c275897114451946245853b1b3a1aec32889849c1b2a842748a8c9343268c27589a09c174aa45294e03841e205a5f4c36f293e53ea478c52d06ee485c9bc87df108e461c8d688f122d12e76a388a528c732f0c5ff8b410c720e0c4b0c52d12c1284e57489c692a32e542758b8c8c732f0c5ff8639173a12645a083830a5a380c8c381b122d225444a191af242d256e50b84eb142518e631c8b4117d22ffc1c1895b0916148c0ac95b10961256e1c1852d1c1606c48b492170fbe211c8d6895b1285382e8c38e038fba485a700c9c909d6272a6ffccfd09d634425f4c20716822a8c6ff848b17d2056497f869727b137fe6ff8be8949b29442758a4c9bff485c3ef885907552fc632b85b90d052fa654484ef14f905b60b6965e8afb15f40cc4bddac6e271a5e7c85710c2461c3ad8f37035d128625088c2923321cc48c492f925e320a5e1c2071a8d2ee609190c0976b148c1074b418d4a2eb2450c15f114123d605293de90ff05540cc46a597ca21fc0e186a511ea13bc5a048f591ea139427780770916273c0ac925917671a5ca7284b325fe18ea47ac4eb17b923c64a181b090ff2f941038a551766226427284ef10fe2f3c4808bd490ff226429684eb06f20a648c39169036221fc4b088f090ff2fc447a8be9128624048d6887f17712ece2778bc29287018c4a181a291e323c45d98bce91e3018c5da88f10b1a05843ef91ad10a52ece245815925fe2ecc34b8d5e9be314b48c3948522d206c43c7875502c237c256cc7870dea2b626fac17f0dba0c9c2e584d69be300dc2f14ded8e7e4d226f1c56729d9082e10582a48d2706ec60642d78d260b5a6f0c46f185d0c6e129831b2b41362e6c589de9ba73fa485a84c121b5360e5c2881691f332744618b6c80d714fc1cd8701033603a4428806b11f135360f895da991335346444207840e06ec5ff4d4d89ca138c6454bff993e13bc64244db89b6310a0d9c1b31de1146628c916c840f06e41034b4b866a2ffa328c6510b8613420a9c0db0c3e57f4387413d9de2054c09e92fe80d710dc20e806a968733e4b1b8b8c92c32804a3f842d21f10c46134932c840f081c5d68311040e2742188c20717ca1a941888b4322ee3534480896086230c445a54b49a8422d225a5c8991695081e10389df040e30c46c186a589ca1a924b0c4e500ed1c0e2958b968c17272c5748a16840f25841038d350d49081e1bb83a526a61f7c34b8859144622646cd869909ca01dc0bc87030ec624040758377074a1f7c8d687dd26a651fc2c18697054e06940a180371ba627244f5825f0c160304a0687d3026a081a6e9c48b25fe104269ac4e509c62832381cd350e06056424592ff143125861bb89610d4a45446e7c46b268925861bb83a50fbe46b46e68d9b12c250845c6496186ee0e943ef91ad1b9a13944b080769b9b50845ca4db78a52509a188c31122ed36d66b485430c0e530c40b4d8b88d6305a6c1d2170fbe46b4a108b50913b11dc06d861f113a1c3a6b7d4e12489359e36c86d31ac7070411f4d59a6f24f3caa1878e9227148c48941fb88ee07ea68cd2c30ab6476a4b6c1712a9d24661bc92170fba1f7c8c381b112da06ba1a3c607068d08fe22983ed079e246211cc23f1cfa414411c901a9a2f0054008818e94730dc41b4423f947208cc11f8e88947342241188eca8b6f345c2db8a389a2f101c20984151d5533fe75f84011d69336e02983d899a31f6488248ed8dc653e42e388ec999f03d4a1545a9869a16a20a8c2d102a24f12449c2cb2be217ac45585bb1125330e35f8bc09833114c22a83d1083e00925a2c39d16892f9e2988cfe81df03bc5f04b4597ce2d1461c4c039e6609a40a74bef86aa00261ae82cf001125e60ef8af0907325e441c41f7842654a40fb869097cf567419d8b36875f523c55f41f781ee03d41d78024810f0e54043935703ee1ca20a7c14f02aa00925ecc56328212eee355950323964f0a49cc6bb12712ec68d788d4974f053c0124ba3866a1fb25a2c33f15c92cce0e881d30fa522fe35188be960b07cc0124adb8a3e12c2569d56f11a9259e1b7896683170ddc0c54ad183d246a46ee8dc312fd2ad61f88d8a946728cc1f54ab1ab563d343414a8fa872547c3c34a67a4da2e9cacf8df0909f0cb4161884e94bf0fc43944a5b8a9e43d24c3c6c3130d061e26984d7092249a40c34a39a226103c75f4a3396a6170c50ad215057127f6351833d21310a16142897e928704cc429458b82be24520f2c58b03c9) (ReplayFast.packedGroup 6 0x384c114462b8a8201443a0824105660e2c2ec80952c560664315848b295a1ac435781d70d5a50a415c897f1a9a22e2356c17d01fe1ab413682b68d5b122c45c85010f82194670185428c5706640af8051012a58ac120862b135a26844da837f0f9e06ba315c0510a821d0412082b3071651cc2ec819902fa0d9c315942905720d74338937b01c518ae2a080510e820904159838b28e617640cc817d2b3e03fc377826d059e0e5c338866d03ae18ac6f795f68c5716dc58784eb160d176602885d9031e06622ecc09502b20f8e03b8051059b349c556952b1ba9063e68b86ef06aa0b340c7436787c608a41ae8645072d09062a080510e820acc12083910a82025417bc733075909062a080510e8209040a181b306ce0d9469582f684830b2c55e839100a24f747e8819927ea1bbc195817f2b3e046447286af147a23820d9c2cb157a12540a7409580a206cc04a81590bb217c412045d98e5e2c6c275862a812b066415981b3012a15040288741073219442ec9605031e26140be86ad04524c9482f418f9a2e063c37795b300fa4baa2ecc09503660acc328854100a21d041cc85d9048119462a080510e821cbc31584eb1636139403b848b0ca21ab61cc8af50759194635893251b3a1204233462ba2f626eca138ace8bd71cb4a3940958a8201441658abd0e821c0424a814f012a4fd47e893dd011217ac35780ff0ac60e64380832b146a0ae22f5c8931202585c120c5410906048c12090928bb34c942f588ab0ace2c34a5b43e38dde0f8c17c450f8a5a1be226dd5f10bdd12560cf88d887c756d40088228872f51bc15d855b2b6a567c2ec42b38a8201440e442ab87220b2c99f8abd24f6087c9ee8fd127ea1a24002832b0dcd06ce02885410129056e1bf84da812b0c0c0e440518372014404a81bb0a8235942a081bb00a20ea404a8e9701f2053c0ad8179125225bc36b80a300860124023885f1b225444711897f07c61a5c63a91fd0b2e090c23e95050fd61cf435689a682b7014404a8e9701f2053c2a081bb0752056c79480a328b215ac2878651092a47f437288b128f5056e0dd8051012a3a5c07c814f0a820ea40ad9459270a0bec4bf868928f61b920adc1bb00ee14a402880951d2e03e40a7854107520b2c0bb927b0db20aac15980e90e7a0e5c0d9804702b60fc42f78ef708fa19f4303862b02621c463888c2b0d1f139450b462b8f8235a21cbc0772cda22a417d431f8c561ff204ac541037601441d4892510fe51644ad876303220c7c04a83970e7a03a42b186af0d1e0c2c45892ff2c2615ac07280ba872f0ab434f891b11610256116895b0ec606440ba85410752249443f9459072e066c8fe830b05f622c434f873d01d24adc04a8897056902562a083db0246120c8a9911d226e0254763431f80a2256c3b18191037621fc2a083a9124a51641cb831f285222c434485630571269e5758b0f1abe2bda4adc0f901f6053cae04925859605dc55e87632b8203e40a7476f934e51c44ad43a98a7e2494428405180a206ec3b783a891cb01dc454c69711511dbe1659475032e05dc93d821f0ede150439b88e505f6011c9c2896f25c923960cb82cb02ee49ec10f876f0a821a2497b88e512de0fbc159804907c61acc63a85970cf613dc5dc43a980a205dc0dd887f173e0662028c051075206ec5bd8195014625bc03b854108fa1cdc3718e1b0be61b8461588992bd12dee0dd887f173e01441d4887f0376150439b80771c3e0394ae08199055a34f40ba920708fa595c2728a0c90ff05e443f896e93ef1404258405183762dec028896f1c5101460aa82fb008e01440cc817913ed2e7e0ac89f696f71a5c0dd83971c4a14f40bc921d1b22122cada8b9e9153138c26e88a8937333f44c58b8c9153281492c8b7a8753389c0dd83971c420c2c4b786e3115227dc90f925f29ca06cc0f889b90752009404e821504b126e612589b892df4c4c6e543a984da0ea44b78e2c8ca3487c2b58025013a50d21d4c3a90ca138b609185429c4f38840dd8e271c5338a44fb4e2b93162de2714c1592959389e710839702f248749898dcb1c4705540cc95c505f5388634b81bb1c42388c712c07709ca138c64495ed19c1388e90f86391b9538860dd89f72b6a0e5c29e8179243a2e7e1f7818493ef01dc2a08d272b52139426e837b145645dc5cf48af915e27da120c241216d387e37185410f1612048ac8e1f25a612ec89b4e1f8dc6456484290fb060e375270dd007097e45626eac4e518d50026380839929ba0dbc06d80092aca15c2004c36f04ce036c06985ed052a375400480249c2f1b0c1a4928f1d061e1c4a146d18c8e148c29d8f4f0da21b5c0e093550d761ac41e791fe8443075c11048f3a33e218c4798c449b1318dc1d240d384da03d420f80d30175002607b8008966314a45984af5930a362492f8af49c2b47d4a888e138b92135a6c4c3990e321b446c449858c961b5c4c24af58ac6261241bc6c115e908869ce82b904421b2214bc44b052d0bde1658837000a0bda454c52b115106ce0d9850e9c1f401c25e91369c0f140c8ec4d898d9251ba102d0cb040a3a6a6c0ce9b2b1a432a4dcc2b9056a16e436448df86ba0d3caf888de8e5f490439789b89a9b1404aec4937926e488266cc35d1a9a1b225e1c36b0cda4e7415c835d04de16fcaf8802a91c3)) (q (ReplayFast.packedGroup 6 0x1dc99781ad06ce13946264367806a0224091815906d60b3410b87090d2e4d6ca1089f284f7045c02885410392048c245881710b246b440a803501120564166821723d21c2434b92ff2842286210bc38b06d621948c395610e0a085c2884117822e01dc137c4e509c62df208bc52d022e150c04482d9006a048c0ac81d304de1b4416686e084df2e5424c84ef16fe2d849e8886b0f36234413d4117806a02242968815230e219408b807704de06b61658391042654a455e83212b2600940af826d1a8206b2137d32f07562d94166963116cd045e40b91ad011200d416c812302b2074c08b86d1059a162208bc817235a20548c3852d09322d841bf826f035e06c4471811684df205c8d6881510ca461c296837f272e06bc0d888e7022f018c0b08852811301442a087d1006a048c0ac80510a82022408b8a0f0e661cf41b5822500ee09bc7e88495059654a455e836684df1394137932f0f2a46b442c9421233e28ba137cc7f255227c208bc0510a821762044c117006a14b409180510a82150c13784e500ee0724112808884df2ea423789ca844b15fc2f58628811301442a0873312e202244e2411780a215043e8881710b220548c380350a5a01442a0826f0c4208941f1811703910f8e2a0873312e20f8a310c26f102a461c40b80350a5a048c0ac86210c560dfc99781af00ee057c245853b03321354269809d0dae1d7a315c859235a50848cf89ee8c4301442a087330bb325c40e4426f902a461c01a852d04de08942ec811711f2271208bc36b022d17662a0873312e22dda137c5d9102a219401a812304de2db41cc881710b20dac3848da30e161a5c167860729ca4d540f8802b042e2c322f5c70102b2122c29d857f2412181c01884488bb3205c8d68815230e00d429685410b120dac4b885d9022e1cca2ecc817235a1624314881510ca461c01a812300a209bc2bf8077265e270c3bd8b5e8b1327143bd8b6a8aff05641b589850a2215fca7282f92c2607c416785630c4115fe1cc86b10d5e158c01582b7273a181410a80b68a23336435788b084df1504399897104dd1286523899909422a1a1f1d19f19610bbe53f81c31339076654481c3134507461bc943915b2371a079c1d906f237c40e8830c819307641bc852d074a0a9c3ee87df230e46b48b481b1034a018c09980c901820534079876b0ee9074e1c882ee8247074c09182b2875723f45b8412383a6048c2d78b8c872f2f3c385412383a6048c70081c316de13a45b441d380a2074c706436783de00921a4d2150b1109ee0fe86bf070e14b4a46935102be018c0b084d71522485438241fda51e3a0c2bf8da883a7074c09181fd0692321c1bc93791bfe09ec44c951f18e10d2616c81c3071600d45148a271112385ca9b8d3883fb048c42381fd2bbe321a0fec1c32865074e0fe836705b214b41a4837926f2461c0d781b101d61a7c12e87d303a652c44a143678b5e0d2664382cd86d617aa155c379044349149bc41fd824607f42a0873312e20aac2a0873312e20884643837910e64de4697886504f636a46618c7e844313ac64b8873113234820fec22103fa070c155d5a910e60aac68f84dd1a490aae27584e51a2908864809433038608844798c7f09d631ba110c37f190e21cc5a184eb1a19048e4a8810905560884296942103b21e1c8c382cd069256a403b836b0606045c27281228693509c1a4846f24b234343508cf886931d2c64342cd8442042415580510692349c03b953705990d2608482ab04420764a108787190e0e2c17788651bfe0d243c294ef18d502260848088844301441108a4c85df084cafd4241829e0bd2110d4210f22218c1d541238a5a5084a13878708de461c692932f18fd01be0378408806b00d41b38159031e0bbc1cb807713ea52b435786b10d2e0904028831f07c614b4384885710c221943ed8543144651c428886390246029c66982208a23279c3c593970e9617ca1f1c9a309de266a1cbc2ef1a690d9ea1982ef863e0aac0ac82ee863f2e542778b788567014452542ab85560acc12089510a5a230c18f807706ce13ac6e68d0d0f0e1d2c41c8d1086cf33e4a10874b0f0e20e467e431f89ba139467d424186d6090401a42ab831e00d40428051150629341b5838b24b24a2c34b80eb032a065c15588b12a290bde9f794ac85df31e4a56426f96b62dd49e88b7684830b2ca2841fd8a8201dc2728a2a831f0e741594095818e031452440358a8201443a0809505660e2c17b82b3071609042a080510e820254a398035031e05640c8826f0a22417c6ae866d0ede0ae4a058ce503f909be04a83e283fb0e2c0a791df04da0bbc3b9866d2a31063e3a09473071606640c7817d26260d9ca5686b10d5e075c0fe9429126e2f0c1378639063d07f61c5959f01fe1bbc0fe826d10de545c3b9436786ce417c33683971e0e0ae201ac2b30a8201443a094730716090404a85d9262618ac0ac8155032200d449b96230a221cbc07194328a2347d426b940b2342157c6bb4035832205642a080510e8200d4356807900f6135ca05872f0ede191442182af030a1444a1e476f856e0d7446f93470cf91cbeb15845b0ce2150c15b9497102d1ab60ac8051029e477c05b826d05de50f435682b70ce219b442186691a6e1154373876f08ca2c4a373d0251016226c56746ada3ea) (q (ReplayFast.packedGroup 6 0x48c38993a306e61c5443689f5114e27a2091c48b1b21039e0dc81f10be6039c1378703024509be062843319d907c608b81b9011201dc24581f1044b36449d141f1822e02240dc80770a7a05e4953848b09a6148c073819b11da00fc1e6883b1b22217c225843501c5022604481f104fe09bc2328b8083e306ec13d80890a5206e40918529037200d414f82252c1607c2112c9c50a86205c112881c853f2d3c46d89c08247273446b8b8a8113048c13f808908d62de2044c5290246150c40b8859235a205413f81170a4610940448659034a02fc3858709041e160c24384ff0bee184c3e2883284ff06ec091827b04fe262c6e4427f806a048c13d829f08d63234a10878d0f7603148bb9175068a09fc159c2df05c2536a14fcc331316303213dcdb7024509be0dc89c6844b1d742cf41238376039c09182250372288cb1989f8844b06e401a8d8a8247039c0dd81b92c1627e2073c1b91449022604481b90f1614a40dd80e7284e150c40b91ad024607c43bd8bbf170d07c646d8b6a82471dec67640e7837602240dc878b0a52150c40b91ad115e0694b0586f3143102260dc8529011206ec091811702ee05442a081d303e20894137827b193a262c073960a84f7230c4a28bbf167d09be46e850b04de32744c5837b01ce43e2137c52308de1942112c1b90b9a509c5cb41f1837206ec5128a2113f20dec5ee41d38a46004c008815707a2244c0cc8513008613dc228412393d231a44618b60811306e40dd85290112048c0e985cd0ee236fa0e9d4270a8620743ae87f516d9048e04485290246150c2e6877113f1048e40a881d10ca1d746c787f513fd022601a808907021b344ee8de113bd04861968d58822f045c0e98117037200d450d8b8d22ea30a419d8cfa822f06ec08b84eb193d045e08b82072a0646b43ef84eb242e2f9208bc12302f206e4090891f022e07c44a89503235a1f7c3fa829f076e31aa0f8c03503e224c45a8917706ea30020f8c0eb006a37848b981d9806a2d4208bc179022e540c8d687df0fea0e9c19d83b713e1063e40b881d235a1d741d3921706762d22091c1b9024504860c7812103a706ec64b418f824226e409081b914350486090955d006a1a4a091c4dd00ed04860dc8121011228a45cb829f1a2104861bd964d06f600d408b917716a1045e01a89de811300d461940518d92181201ac05105b200d42228207022d014616c8035088a014435283830972322490b87dd166623c2028c1c305b200d422286a509ca138c13792c7141900d6091818f0112014401a812103b2048c0c780350242022402881d2806b0224028803503a6076608b8ab883a7139455140358112014455481230916074c01a808900a207640f883750b1a0cd46e387df041e148c54c41f182b251c444c8a710da229ea0ecc035073a022402885410e7a199453941d381120aca0c7c18f006b0224028803503862a0201ac0350112014403b811789ca138c54a4035822e00d40e98123091602240ac805103e2089429186d125fe1a5c107925910d207644cb93971349089608b808900a208941668a80844b07c401a81d301120144112852b173a2a7a112d47105de29c454f8a9d28422fd49cc41f1822e00d40e98123091602240288a51148e264452282cd14a614ac9cc88db10d22ed45244117824600d404480510a8212844b882250e65022608b808905b2048c24c83e306f22284093412183a60482093c0a52869045e09180890386045c0f881211911045e04481c31912022408b82d9038614b409181590932122c5b6947105ee049c2a1815b0e121a5c97f84fc82b7215c43091870eb60e2a093c499102a205c093815a83e302240e18c89024602240e180a5035a07c408b852d02b2122c0cc815f28e20bdc0d78795235a083c29195d109de09ea17bc38706fe313c3688c4284f751c40d78795041e148c641415b902a205c8c38859041e06bc291815a822f09ec16c812309320a6c064827b05b2048c1bc81170a5a1264a57916903620bdc1d5c3790a5a0d9c4a1829911c509ee13d80890386322213dc11705b2048c0448121075609ea1f1c2f706f214b49bc836718090bde0ac879110c60bda1d5c379295e45a429683790932577c1b5c7dd0fbe049e8d6836682434c4c0ac82cb07222af40bf8bc1109652b40cc86d50d62049c04f81210d9200ac01282bb0c0202ea13dc1230112070c2458159093207c413d885710c21d6c16c81c30a5a461c1b5838b86ce06ba1b5c37f18890d9e8c381b11666250a13dc70923d2467c34b92ff192507c65ba84ef16d1045e091808903860564052811719120de4a57857c835b0b2c1099529157a564c01280f504da234a08bc089014a048c0ac81d30332057c45180890386048c08b85410e7a122c29681590a8606b497f8462835b1a5c35886af0e12215c8c381af291a0dfc627853b17b1045e2968815102e461c42c9169035e0dfc625919f16b5022602885410fa201442a081c901120b341c5836b04f601dc08b80350a5a048c0ac854309ca116c0d688570e121a5c38594e505f222c430381f1059e075c33e821784960ada0d6c159230e085c0d6932f190109ee02885410392048c24581170a5a05642a1827b10ae2ecc384427b81120b3401a812302b2085c4be4117822e00d42968815102e461c8d6885904f6) (ReplayFast.packedGroup 6 0x4ec0b6854308ba305a0b6c3790a5a205440b9187235a45a40d89439075504ee60a84ef184d048e3d98a8b09de2a7207dc00d024600d409d831f06f205b407d8dc706762ff45478ce081f732fc65e84e50676553407d8cb882db14b42778ceb28721174a12413b806a04ec5a684ef16b104ee09d84ef183e074460a413b984e30fc0668a8f12be3022091c06b0193292c37c80c9024651c4545412388ba2a62064c543102e46b4a1c960b153d003605a800d019204ec08cc74506f2138c2778b950232048a09dc035182e13bc61841239a0616946354101806a138c2728887183a507c19c8b0e801b00ec00681010191044e19d8c328203196401a81010226048c2778c1701822de2091c035186203045ca4113999613bc68841018a5a10940848b41020204ec0898bd30246553209dc4e517c904065fd84ef17a9003601d80b5019214b423b80d3013e46b440b85430fbe23543c3918722d221941bc829b084a196408480350276040400691ba820314b48c381b1006a13bc6188d1102022e5209dc4e309ca12fcb078ce081f71f741a4851a819301ac6a3409f834606940a180bd12b204bc04d809f032a00940a8848f02820d541ae9220807700ec64e803b16da032401d852d0fee3212064c03b00d62a0201dc0c9172602d401d80c901f60bbc2918be3242e340462987de81f72f8c5748ce8819303ec064813a81cf067c07340e988d2597a064c87301f500ee07d816d019203ec05a80e905de34041cc85230a82122c29d873d2b2a1c9432486bb079e00ec6e184ac81d303a40b784ef1a1905be14d8cdf12962082064c0fb016a0a6c064813b96f20764296811788d235f2064c3790a5a126408480c92bbe597c15387dd0fbe11a40a48145230e46b48b481b1034a25042f140fb80d603ec54984ef155103ee05a806b01f658dc1ba8117027605bc27785a514f105be59887f6827701ac546411786f6045a09cc06b1531045e0358aaa81f701ac52540b5816a325c05a80352aba303205ac0b501f6045a091c1230fb9030609c83790a5a485ca9787dd054e06948c38865166605240a280c122d206c438a84bf01e21e0496e4139909e0482091c7e5001a56e2090c7f501e61f7207dc0fb0bc233ea08cc2c30241045e01a85af185100368c380f30019040643280630e2e1c542d681170fa6040418682c70d9d045e1308263077500361bc852d22d200340d84101861a1f4c162816a81f70de4b26400d80c611c4403876b0efa0032074c035185d02260358088816b01ac044806b2aba2a82044c03514c501ee0ae819d027101ae0dd80e901120e6c29f87010372045c0cd803500d6247c0bc85a50916134c702893500f6564408080b5147101ae074806b037201dc08c86e101f6139430589d4823301ac0dc80770a5203a410385430232205c8d688590ef650848d98b88823314a42a1881d0eba205c8d6868f115e485c1f281a481f7139456e40e981d2045c09180890276191c29f82eb01d203ec08b80f9039601ac01a8371073604640b7945910fa0d7418b82b682df49fcaee84b282330464074413b80d606e42a084810f16361a08cc0fb022e03e40e595c081d301ac01a80890a7e06e408b891f0ec601dc0bb819102320baca2c927f0966377c388854108fa14a401a8543204a205c8d6885909c6542c07441198372022448f80770a521d8c0bb806b0f16150c40b881d0eba138c8d6803501d224bc3fa862b16b903a64ed9421169901ae0dd8117011201ac091891e80d706e403b827b1b9e00d41b8827b0372022403b8529073614fc3808117033604640358175127604ec3b195792a7e4a0414f86d90da6070407482cd0486065c1e680e7111a1d9c03c8db320be0f2c2728b0e81d3022408b81b92a7e4a046b38207006a377c1e783f11dee18fc13880e9020219e403c8db30fd6063a09dc035022e06e40448371023201ac0ba820704f601dc2948523073614fc380819b0a8205dc0b7813b28aa4734a2c829f0a320da46b2857304e6317c009820111ee095c0c7caf9031e150a0bac523073614fc380885127c619c431f86690cda05d43b195792a7e4a0460c845316123a5c03c8ddf1bf20954373406b823206e40448077022e00d42a0826f12761cf403590b502ee12f47f44119806a0dc4044839b0a7e1c040dc81170a820ea408c82470ec603e407d81cb04fe49f493f83c528b224ac166943f2b8104661d48371073614fc38081190ec603e407d81cb04fe49f44269209059a123c0e9928085df139468641758a46066c0bb817502de039c60c952512f50b361219208853f4734ac8903c84ff148c25884b3091e0f4446e4247833605dc0ba813b28b20da493f826d0396091c2b541198a46066c0ba816f0276039c08c83690a2609b40e5856b07a212cc7888483089d09ee0dc8d3500ed09be9f1837107361c040cd8d1925ea09ec137817729d109ee1b485190c06560a137cd49090607c685490bf09823f8a073c5230a3a107c48940898376045c04481b900ee14f40bc92a704de039c0f8827b08ca2cd44c58b8084f71afc29585432c22205c8d694270b1109be0dd8117037202240cd80350a8201dc29e81790916134c953873703e2048c38993a306b623b421b83cd10be112c21a8cb683e3045c0dc808900ee2634103853d02f24a9c35f80e70a56)))) (q (q (ReplayFast.packedGroup 6 0x1bb46f986fb21fd0a66221937084ff00343168cd084f7043c7a94279a12a423c206800d212a423c7d087e9093a47e2139c3ef142909be0068b45195a304419e8afc84c70034662426184f235ba123c6a10d462b8a10fc00d143d08769a6802a840f1bdc37d909483ff003464d41fd801a2a920fdc6470732084c46795cb056e1b64136892b0d9107e6109953c83cb00346248cad06262a1202bc00d00ad07660068c6683a300340e841d38a6232aa0e8c97916c506ce0068d0a83570fa426b419d84ce0e4440f81d704ce0e4440f91d7043e07e4106829080d721648d681a50e121c2c2ee80bf0b061f0a00ec36f092a06cc1658fd1157a2c12006c06b001a007403b84e509c633220bdc73d243505c6ab582130aed056e0bd896d1932099c1b691eb2aca37420a9c26714cd04fe2df832682433dec25d8f72822f03b45f240f3a65e31aa074c34d2c51000e4b581a50006178a065c42b19c5030e1c28bcb06fa313a04fc6372a19018e42b8861230e1d6c0d8882d034900360068cc9001a070c031809f190a14b41bc84eb0532056c8c3870922d21bec5d88366813f018c2f08c8480c706e4546400d8386018c00681b9018613bc8bd80cb193e03cc074806b037245ec61e80091b06027a079c1171a19032e031806b001a06e406184ef22f6099c475869f01d6032c07981b10f2a461c3ee8c9f106a30c2079c37f06f23132065c06b04ce1a7c07581b922f624740b8809f102a461c0d88379193d00360e184ef193e018c00684ef0339018e2778120801b032c2778c9f09de30c406184ef01e60de4296806b001a0424274813f02a631ac3fa832d0fbe1f94346878f232a14248d687db00c6058405580a50346150c44e814908ba255c6f641538b4a33ea09fc4e31a0503ce27780f3037229aa079c06b0186138c27480f3027e06e453c8ab3110a26dc3fa848b0d2e1f7c8d6820f0346148c0a19608827f06e455c40f383722ae42d28ab28197138c09f40c3838601ac06581b901e6030c2a0873b02a632346708a9706f206ac05281f70a120cd462c41ab99be33842f893ff1621054e0798cc901e6054c065c1c301e6332c07980c30a56032c5e98c8b12e63372065c0f30196139409f8899125a00d460540cb81e606e406540f3838603cc0dc80c309de32cc69780e9158d03ce0e1852b00d603cc14d80c3021213bc68684690a86205440b881d230e46b43ae81210cc606aca4288d510ca01ac3318bde835752344938964824306e455440f38386030c07984ef196634bc234812081e7030c27781b901e62f240ff8cae81e714ac079819dacbe11a46864121acbe06e456340f395862a244b98a5c8187070c0d5806b018606e40798c8d152e33841bc852d0bc213ac60f815b06de1c2437d8ad281e701ac0dc8267053614ac0a98a951916067462b812101e630744ae836f275a32f20cec06b03722a5429581f70cc605c44ae8cbc82a706740dc80cb02a607444c393970d8624b46e081fc83a3226462041538372054c065419d80d606e40658007072207dc7a4821f043a054c00b9375182d030e0e181ab0372030c6468a9719c217840ce8c1e82a7139444c892d0069032e44c8a7c818706e42a08737035601ac061861f01b611dc0a981d1083a0fb2061d1dd151a321465a8cc909ca04fc60b898709ca14ac19d954d0f1e1d5434691950fba030c065814500c64b7459987808357070c03581ab0a82074c06d847702e202943d189590e6e2fccb2b41d380d606ac0dc850f013e205440b81d309de07940ec8d83187d0766035826703b107963ac8a6a83a720743ae881710b220540dc91b303a62b1c6bc8cb283a701ac0dc826703a607663e6956083a7167c544409f813e150a0d5c1c300d606ac23b80db0c3e054c1f6841d1b62074623b861f03a106ae0d5806b0372143c2778ceb186211746da41ab80d615040d5861f01b611dc0a981c307da107439b81d197e259820d5c1b9038613bc675850f08ba150c40b881d0eba327c31e879707450676272813e82e3187c387817101b64c520cdc0a5249d063e0be80e781ce244a04fc45d013d05e62918c1882ef0e44991415388ee054a0bac55f127105c644e81fa82df035c2f6416d8a5a2f9a0a8cb41175d003613a800c827f0b64222413b827e0b5a09cc0d5062104568de81aa807b00f40f2406b80d600345bc406b801a13bc5ca4035a9d62122006c035001a01ac50194210f22218c60b91b3199101ae035800d0a5a2c9c08a408991364092035c00d00d604e404486a324b2267a09cc06b1551048e67d91b318510466aae89de801b070c00640979052025a080c5970d6903ee61893e919f5032667e86ab186500360068bfe816b452c889842f1e45003600680eb071a02d2060c17102a102d6035803514c602d43ef885923662aa205ac03500d6298c3b08aa880770294a1b400d80d615040e48bff016a0034060803b01920de44b040c9806a0464610403b807603240358a5515d2292a064c00d0271030601d800d016a126403580c90a5a04ec0808bd719da03045c0409f89de33aa01dc00d007602d407d849900d6048c296813b013e04066bc854308ba51c45bc409f89321a7c035812302760de4296835d0c8e0e64a158d790a86116c04f8787235a461c3ef91690fea552c0808c6b1f0633ca09dc52d006a) (ReplayFast.packedGroup 6 0xd645f803480fb18740fa86b127510176a8191cb137d012e02581c70a79012e29e804b037a350a025c0fb181d005e61786a30d56347a004c1c502de1c041cc94dd104a099c15a800906de23ac025801700fa1d8c18f805d03fe07f41608310802f005c06b40f782fe1b5416992a701ed07460e884ea86d318cc0fe42db84ce049409582db1aea0ad205cc0b906d118ce076830c8c57241416b462180ae0ba230dc8ab1245184e2af8aca8c17431c32f90d285170eec307828a8c07430c32e90c4848f091c59686ab15cd18063078c2e8bf717cc48745f78b624c422f9c89100a621022f6ced50cb63b5a15ec5e5057917ae613832d18c103be24e80ee85d3107c27484a105d2113a13fc73704fd178e02492b48bb342bc1eb80490331173632c853f8e7214fcaab4325864a2bfa2d7d0252c3a562c742459f8b3e105420983fd1d6d16b635d93aa8b3f33fc20c8403225d0c962fd83248b1721148784395872a297a2c4c4bb097a402a119d071046604a2210c34b28f10d8e362883685830b04aef43259676366c59541058a7e04148ae42698a220c941c1846281a30d8c401404b84d2034405d8421009516060c487de8a8314c442d4417ac8e103c201909e876f48ec201841921550d862638b990a390cbead58d9686570eec0ef841a858b1394197841a8443156c20b41fb858a350a03cc07901fd0006000832b06c60d440188607052250720fbc361000a0bd20f1c1e3063d053e14e81e90416193c0688f33174d018e2c181b9044211740a7854103ee07ec2c487370b021d3c031414f8b0606e4110845d05962af40a788eb002e259c0f5414f8442160c1658abd035a0eec8c983a526a651fc27e87df0d2e181c23b80d3235a053c0d282fb017a4bba110c33f0b0606e41c882211262191c0fd82ef076e333c1cd82cb0a622af40a79379230e06c40d780eb02be1a7c9ab834f06c64fd430d4221867e06e41c8858b035a0b2c1c282210735162e0dc85410b16160410988bd26f10b2606d8ad08017002c164458b88ca0cec22e458987760cec2224583869a0b5c0ff833b05d516060f5833b07d90d3602b821e81af0dbc1b4882b105e035c1a6457f8a2214641d1457d89d20cdc227438d876e0e6c1be838d17460e2a1a6c34d2a71089e1d4833f0775026e04d80a5044d0f9e1f592d307cd15de0e181fe877f0efc0e18a0903fd15ce235932f09d10efe0dc81a30f22218c1df870908ba1a5c35186a108ca4b6426e457181b6187c23b84528ad701241ed44f38dfa13ea0f3c27d03cd03be20687e923ca13ca006c00d01dd150e00694a88a8300345a2453f801a554a1d7c00d075d14f600687d880db0034036452d801a517a295c00d0d6d14a60068a768a370034aa24519801a551a288c00d28d1143e00694b489f7003427d4509801a2d1a27fc00d14b113f60068cf489e7003427944f5801a13d2277c00d1a2513ae0068c0689d3003462444e5801a31ea271c00d19dd13760068aae8983003463644a1801a329224ac00d17d5121e0068d1c88e300345d0446f801a2ada235c00d195111a60068a9a88cb00345344463801a2a1222ec00d157d113e0068cac888b00345aa4433801a3092215c00d1869107e0068c108837003461c43ed801a30ea1f4c00d16c50f960068a4e87c700345b943c5801a2e6a1ddc00d17490ede0068b2e8757003457243a9801a2b321cdc00d147d0e360068af08717003457e4385801a2ce21c0c00d16510df60068b3686e700344b1436b801a2f6a192c00d178d0b460068bf68517003469441eb801a34b20cec00d17a105c61c38533031221a43ca8da9035e1afc2c5404d809a05c49fd91d2823b56d479740f981f204741198ff1097a43b20c0c23d046e406a094d08920a208bc87e411da0d612f47eb40f99f9240d207ac9e3144e285c5dd8a2e809b0134ab580f501f20c9491740f9809a03d4ab5836b069a4b5a07ac391009a5594133956b01c2075c40f80f50516199c109825281ef18b434a40f58d2255ac026891d01c2075c169829301ee03e407a92d701d6084c1c8866d0cde093cab687770d7e595cab38d3081ef013414981eb2ad603840eb82d30d22084c93d81f7030246d2070c61d2b0902be057811d2aa10136026834d0d220384a3a87e281c3047c348404d8d2202bcab58267072203dc0948291117601340eb80e11b5e2092094c6070c3a00c40ce40f7aad61a44109826707220dcc07b801702520b442b88369239e21544024373815e335cab192632aa216040f588550b1e09521b5c2672afe46f21a4c72b24350d16269932109a90b3e36b94ce853b07a41b791a918063f42105c36f2ab621eca3285e5059e08320a4cd3f053a46a20a2c00d163d03c617781fe815b23543c793d5279e1f743ef869d0d52182430687bd166646b40d1814502920b743e980ad019e1da439f841b14ea03c4319820a867300345c8431f801a341a18bc2eb2aba0c4e0068cf686230034673430d801a2f82031c00d06f630e4a3887e719ea500423b862f00c50bde00694692a190bbe00682ef038a3422177c905038a0bae0068c2c85b30de446a836b0d190b5e0068d0880c719fc30393cf0e1609bc0528062859b1d3c9be42c784564c6c24242c58d461a8453240fb86f20e943ef885901f50a7e14f8df321fa1bd48af429f8d2e)) (q (ReplayFast.packedGroup 6 0x12f425d900c88bf428c1e090aa88ab0fdc84f44338fbe46b43bd8310883310141fe84ee882f37f41d5833d2145105682d83c120b1104e8a483c12259103e25e876d0652408a00ec40f003910362ea801c8817103400e408d811a0072045c08b0039101e230801c880b13b400e440388da0072200c40b00390f0e1e1801c87ff105400e43fd89ce00721fdc4df00390fe6201801c87ef100400e43f587fe00721f6c3fd00390f9e1fd801c87970fe400e43c187ee00721dbc3f500390ed620c801c8757104c00e438f8bae00721b2c5d100390b4e2c482d283f348940fc40938b56024a068c36501a10e161bc92c0822f045c511432fa6e20cba032c0650bed030eb1780c282eb15b40ba41f786a607da1bfc5930ad50b3e29d82ce86fb4cdcb1a827686ef164c66d43678a3e14d448a848b1082171c257875f0022016a1a3c01d082e3d341db433d880e0072198d2a7091637da0b9c48b1a464a9c0b980e6865714b410f4323897a12ec7f342e7a28a400426b84bf00ed0b767f084bf21650b4e7ff84bf22790b4651d80ed15a90b1621c8436858719f41518a208567413c28e409f9332268c04f8994854749c415186028553381c2fc845509aa107440942a7898a132c22442a580620722151d2710cbe1984866427ba12609ec746410f9e1a043c6bd8ee08543122c976851c85070afc51142778b6e0072132d33707cd098e22f801c84c322c4415425d849e17c2102c0050c764dac21a843683f34b4c98282b483eb06e41a641ed92ea0a4a087c10f021a394a0f1c01d080a18ec10241df8b3e00720e9c3cb003907461e0801c834f015c1598031088a07440dd8057034e00c41d441a787360eac954831f0e5a0e141c38277034d07460ef82ea834f09d40d3832b066e0744950838903be1c2c0e98600834f0eac1be82df034e46ca0e9c72d07da06ec232838728422484130878682b7148c8d68859041e06943858513068d00760ad801d1909056e0e38262803b098c0e28263037a332400e8377074a1f7c546815b00ee074c6cd8cc083a70624131415b803a056c29881d31102246200ec01d1799056e132826302b621d4663415b82b6078c00e89cf19920ddc1318d9b242e28143ef818900ee05440fa415b803a056c65a4151874a1f7459989050fbe46b48c38541293500761318265113e07e40d4801d04ea0542098c58111a900765bc81f904c609941cc889f04ba04240f68379050601dc00e95df0fba461c9978cc90262543460d401d86f2001ca6e94af000e4cbc00e8c508507098caef87df031233243ef885927423302132cccb04ba38ac1328c511992078c1bd8263066a25a49ea8755235614bc34b814300ee210466042658506099460b428386de0dec151426586f65434664425d83c6280a0fcc263037a2a320fac1bd133507b60de826283c7071413141dd83ba4584378916483bb1bdc376916283b70dec1d187dd0a661a343ef91ad235654341b3419d8a0658fa0b3c5350645025604a88271339058e06380c51705056ea508bcc82a32a340a88cc6827704ec51c4153a6d658b20a8c87316f104de439800e8263071413a8a8d00ee003e298837929361fec1d282a728fe4d4c3ee87df0c12461c59991ad035e06940b38163015600dc007896b0e9a1d1c0e98265076a1ee43ea868705ba1ed207bc3d92cd20f5a06bc39927f1016e3d3859d00b60ac420e83d881273cd411b8830809b0e440fc4031812600c402681eb01ae1cb417582d701ee0c7c11685d3212a54744fe40f7867a0b12018c1bb009a07ac0e180d701261cb401880f7045601dc10f831f045a04dc09881510ba60cf484a415185a211749bf87950f2e01b484a4131843e08b4232841b02a253dc07685d326fe10cc7ad87952bae46b442c86a7277a068c0d2870929aa4d040a180bd026104de11685f0826312d429e40f7806201340e180d701260e240dd81eb0e3a18bc10f872d063e08b4081836925e249cc7a98f5b0ba608dc168841b054a1e5c3df4031809a070c10f80d701261cb418f8389037608b40f5836d04ce03dc09b864b0e3200c40ad94c70902078c7b290b90c1a13f2018c64b04ce0db4303803103b6158c30c859b0906078c09841378712054a07bc36d2a423d142c7861a809b0134049c093061a06cc0dd81eb0386087c0fe91790f2a0bac42c91b305ad024e0d981bb055207f2026c0930376051406b872d063e070c10f804d29ee0c42026c36d23a607f406b804d0386099c07b807723921e5499781d881ef0e3c0f580d706da14ec6f48d99026d024e0dd81fd01ae07d4aae872d063e070c10f94f703ba0e3c1b6809300ee06749bf879510b246cc07b837c833b0b44273819c81ef0e0c07681ed26fd024e0ee81bb03d6070c10f836d0a76169404980f70c5a0e0424a853d09c6086410d80ed0c323d7c7ae41f583d60baa0f6c795235a216435381a50e1607b405e8607052a097413583f1054107760dd81eb06da076417582d70d460cc416191b310ae217443087c70eb60b9c0d281dd017a0a3c12e87d3272a0dfc27f41eb83860d3206bc16f0a5a0db4798810903d60db480881bb01ae07d20f5c10903760db4808828301ae07ac22e9179159255dc3ca84fd12061e8a0fac89505a105be0e1821e81af07f40ec821f00ae035c42b886527a206ca06bd1b305d5) (q (ReplayFast.packedGroup 6 0x44aa0a0d2930b1e16442ca85930af2024c10182b91ec2434485390d912664354020856b17c902de0a080b70b2643a400e8ea4828302dc2f385910b260504b1a936524360424241889104860c14635840518c5090e7fe801d1ce9050605b85930cbd041e0838eaf07823aea083c3f9003a443205bc0b70bce04242418203038e041c2c8847f0b2a164c2ae855b263e0abc22b814125e2500c4a38727057e3544b06833b066a24cc5d541418b26080c2c783990bb20ad41ae826d013a028c0cb819501be0094121814088af423c1e09090855f3d541e08f56816f179c08484830406041c2c7847f0a4216542c981b50e4e4bc41578251162e06f491e80b708ad11662f3810908b112de2da84b689ff13fc75483f9220d17f641d93aa8bb318ac45d45d1803a3b0a27fce9307ce42a2131c5e704c60c7c2c985910ab6343427f83eb1122101467c44ff867a164c1f6909e84c7116c2ca85930b1e174413184532c7202f42ec84ff1241098e13183110bb307142e8c26308062844201845b0b26163c22985d113f2100c05e821f037a282c4cf45d18806158a2c0ccdb0952156c2b8c39b0a4b006c3af452384ee114c8fd85fd18c914262a7827681e703cc68144f3964a2c742e8940e89cf48549d593291cde470a200cfcf1ce208c47ee43b788020edc1fa8eb288033af4200911088e3067c0124469a6524eac39444339daa450c1f3912687e31f246c440b9817214721dfd14b07ee44c21cdc55d079e108a1b5c36b0a06147c11281c886d73d3414ec29d223a0ffc759429d867a007476342899eb20cf47aa42819fca0eac7f1425f8cda17c20fac1f50a3e05fc2a585210bb216dc0fa817f09cd089e13c8fa9214e13cc86541f5869a24040bf81c303ea0b2c39b825f242a21e4afd834b044e06640a18159077e1494759847707fe447212fc17f0511089eb1681530a4618ea0fac31f03ea160490d8867035b06b42e641f58b0201b62f8806d2195076e1f38ea481b7036c04381b306720dec8bb821f0372021c0d981db06f607f49bc874f10ca4fb435f837b26f2461ca46815f05964cfc922830d069653c490b41db86f645dc0bd4035806a0b5a06dc0db03ea053a0bdc2ef043d036e043852b03fa0b5c0d9950d03b60bac19f89770289021e18081ff010e05ec10f81b901b608741868be9029d08762a182d7043a002c19c421d86d6464c28440db83fe05ec10f81b905de06b400480db010e08740ff817b043e0bbc0048087074e1f7c19c91ad28720c4210ec22700c611a4308828082f704242c1808703fe10cc1d34087810e0d340a7c21d05d5021e0ff81b9010e0bbc00481ad01b611dc19c864b03f90536325845c81b70c7c39e838b07364272043c1b903fe0c040a680db010e0c7c39e817b05de0a740a286692b461172043c0db08ee36ac30f85710e1e17e42d083f105de053c043414d85ae0ce40dc81ff0a860c04186800b84be485c3ef821d001504d62708470801746b442c87b90346069438493a1006e04d40a68699001519a6aef88730fbe003c5c284708ccf050c32746638372087a330c98115a1197e85390b507ce3a6a328c1df0a9e180630083f90ca1195676383e7226d194675e83b5227d15161fc85448c970de4aef947f0fbe181c8d681a5017a09f42298975087d19261b2915288bf0fe41e08e8e88ab117c20584548c570d2c973421d8c5607fa106c20d04391916158957a83db07b4229463f85be3ef231ecf73097a3ce2317cf1b07ee3c8a30dcecf08163aca306cb8f0696482a304c6091ef20fb47ba460987560fdc7b946038c063dac2058f748c070f041fb8f6e8c033b3c1fb8ebc8bef0fdc2058f148beb3c5c2058f228baf127c37d8c36887302cc21c45d5956a18fc4a341e583ca107a2e9c26d04ce037a1b1c36315e61b3459e45d18ea22c8a275c4eb2aba130221cc439084516de2db83ff067a3a3a2dbce93003a42822d5c5ab1d260fe485445ab87da0ffc748459f9d360ffc860412f81c604bc10f456b839a16c403285f50f521ec434d920488eb1954032443f812639dc1da83ff07f200748139025204640842de856b0d79103e0498e77161636e41ff83f9003a40948119021087e10d441d92d28127024c81183f7204e0fb4812856b0126408c20783ed09ee4092207c09320460fdc81383c1204213e41bf83ed204a10d45858db908ea10dc2078076886f14d421b440f881e3f4a049d31f0b3e409498d902b0b7a171c2e59027205e403c20581950de240847e38091205215ec32d8093203d167e1d59213204d103e25c840e8b1706742b044b7803e0c3c25b4589869a16060e1873c8afb00441ed456da42a09422b5c679206111a61bc81b908d111863c984bd0b150b9e23082e68ac7071c10f45419bde3bd44f691fa8a5f285c30889ca8a5b44c41e0911489ff183c19c44ef87c611c41dd815107c913761f183e908e21fb41f243a982b61f7a1cdc33f044e21cc22e438b87520e2c439839a892b143c27f838a8703137424a84c1070213bc298818b82d21f240c544ff8a1e15f227ecd75241510362068365137513b602480f689cf140c69b885f0ac1138e78d84bd1dd5137e78f84bf1dd1132e024834107ad12d625a83ed0782446225ad10d067a44d21a0c51f0681120619e912088db02241f6854486cf14d41b393b688c3) (ReplayFast.packedGroup 6 0x251c5f2966b2a1a4e845d6807d1aad062e22d8ac082d32f14647937f26ba1e52098c023026a06a4095847308b60d240988d510686323a098c37902622b045db898317c904c61bc8c5b19d60cd41cf87df10b24e840c48ce28047017c0958023069201dc02f83fd144501f60ac807c8047017c0958473026a28440118131142627e2098c05f13a1008e02f89d10256017c1c189f913d204c403b85310fde062c0b4932f13be26cc1c28795028646b49c180228263288c47f83350262286a09ac1c7025504b606689c68257017c0d482a500be116c10f8633024b45cc19c405f88f211dc188947108f2017c19c4099867251c4188405f88ee04ac02f82930c7604b41119215026a074c2df85950bdd017e09681250482088c90a813508f211dc33586770c3a185c04c93e709e24f241a5835700be076a135d10121d20f2c879422385b611e41868479006207fc11184790062036c23c949103b1088e09a84790289086e1338bf30569078e294852b08c5026623c813508ee116c095812d04d602640a281e305aa08d20f1c1450b8a0dbc90a821b05960a2c11187f103c5088e33c81d284371714111939100220f640e9409982560264096812508ee086a0edc49503b5086e16d9215043509ae23c803101e1086e27e860d0cea086a04cc12d025611e409a866b0ce219bc15d836f0b8a4c5414a879904d6051404c8d80857711dc095866b052618ec09a842b242a4c642e182db0022382432b427f84de09fa09ac135025619ac23b82930c7604b4337842b056f485412c421b8c76074a09ac241043611e409a8737025a197c096847704d323a431d881109b2096a0edd0f303b643a209ac479026a090409580f102b2008a10dc479242a086c096825926c20ae4499830c84c30744895424188f200c210dc12d242a19e412c4215842a0cf420590b6842b42841d590a2841706ec0fcc0db03fd07060e0821b063506e629e94da82db0d3418b413585ee047c03b841907f6121a08fc2f7001211dc16481b9060657e4043813502da047c0e98a3304d105b600482f708ee04d4b1a8346826b04b4004411f814a09940e9400980120bdc174832f02da0d2c1a783130c8e0adc15d81f90cfa543c125811f08da0eec09a83c482db0ba418986470cfa0e6466782f703720b24181832f041605b438082dd042a46b442c8da303461c241ae835f02861a5c9e382b705760bec13081ef2a1d0856288864706061e543ef81b111aa03ac24a869f05720d74125821504810c4e0dc82f705920c0c197826903fe0c4c8d687910fbe218c16b858d27421302189c1b905ee0cbc05281a3034a050c05e895925fa0662134c269092a0c4a197c32f05910ba616482e9065f0c0c04342e983860cbc0dc82f70c0e0ba2197c2f70372082c0b68607092a029416e8511072d0ba616e8511279d0b260e182f70372021c17784e908c6128423595a5083d082e550845d09c211ba004c381065e06e4219803105ee0ba400482690626125416480a5041623a41ee829c870306e4219803105ee0ba400483af02da0e02189c31305b90e060188269170a1f7c0ff88d5092a029492781e9179e19cc8c093ef29110cbe17b843300620ba40dc8477025604b419783810cf22b441c681d3088b485482f42e985de0ba21c0c2f708ee0cbc018812d025606e421983af02da002413481ff179e0e0434b95b52b861c341f58607085635d4391438184d2377424a9507070110ce0188086885719bc09681d287cf0e740434313862646ac16b42f786260bdc0dc842a875f118c1f383af0a224f52215c1ff010e144416b88ff03b10bde18182f687cf2a84350845c85ef0bdc29d87ff0c5a14f40dc81c30647087c08183691eb90bde04381b906460ba417b8aa10bc2121a17bc2f70f961392191c519083e106c2158511235506e60dd81b9069a021c10f85830a7a188444184ea85bb128422784e108d508ce119903684bf097c0148edc855f16e497885e8851718ecb16426d9dfe424c0868f5284c70c8c16e424d8a424c5a0a0c52d067a0fb488541098cfa0a8c18f408f811e437a045c5d1223100a613185930052022c126921509fd022e01485e70ab6022c98f8d8c816f41cc88b80651ed9023e00e8ea08117098c2c98061a1420f0485440338caa4472014c0290066156c98f808a805300a4030854f043d01860968033805216542c9858f0bce15e4116808f242a042423d8425016e10cc0a08061093200cc75190ef07ce4382019c26d23da00ca136d0491cf60f9c82040618b1214f2019d10b1d5a018401940b78052042410f858f0b2a179c23d96390b26164405b90a50bce0a2c18f85950b22183c35186a1078a539422240b7821216542f3847b084a023c90a85930b2215e411680b68283163c2c891411bf60f9c7694109811e48542c9854f0cbd023e2f3855b1b1900ce019808f26bd00a62c9802908b204240a042439cc23d541f38f568283050490a865e82833a2c00e90788213116401485930ab6093498f9079078241fa05bc01d020e0f0424d8e7923da3a7a014c5e70212120c2a7855b00520fbc045c593008342d41e090a68053179c05b92930b2608b40a080291cce00747b840298b2a164c2c880290116090c2ca8593003a43a4822912908ea4d7a014cea51dae3b647598e7f00ca01040144243803a))))) (q (q (q (ReplayFast.packedGroup 6 0x197c90a83272cb616a446681011076136c0f4866f1f4a24cc69e89d32a66275206cc61b076a0074891404d82fe013406c811f0a6a0ee40b3858b0aa21b7442f81c50a4207d43af836b002255d407b8276823f0364105804d243600cc0e48127023e065c052827f27ba0bec036836f1bce57843414127891600cc0bf811f10f2065c4fb93b6823f01342cf40d9809a486c01987f302fe0e240e380d909160eb44f280e9242a20f428084b1032e16aa06cc0d90712070c1a6853d13ca3a6485e921507ea42c206cc87903860d3429e90b107da42f204dc1c90e7a047c39b4085820204fc2f4404d809a05fc04d84d7010a077c080867304be1b7424280330fe6030424593b72c82140428684ad0962014c2c983770056083411f83bd024e036406f404d82fe026c26b808503be0404339825f090a001c01987f302da084c15e804d03761cdc29a85610a9a144c302834f043201ec2f185b68377071c0dd81c3069a14f4191421382fe026c26b808503be1b7409785ee82db05fc0428198825f164c2db411187fe0fb419e8ea6810b05fc04d84d70d7e121401987f3010a08b405280a3013a04bc0de96410ac209c40cb81c7092600940b68101042609142018241133e27e40888a24848b30bc6878c9d19f20e4c68642418806208a109c467042609048758fb50487127c61b424187820fdc88990051f764dac00c902482db069c0b684670096084e89a83f7229d05b61d583ed067a05b489d86fb0095069e12f8673077a0af20b6d0ed06fe4372097c085014a087c105809b02fe135c01987f3025e05b408183691eb20fb47ab416d809a084c33681d704a6168422a412f80660c7c080840308ce0b5a042c085025e070c018820b043e46dca1f834d04da49940d3843e825f021404d84850e6d0216042817f0136121401981bd2c8215840e28271038e04bc1018073014e178c25a8247181e012c4a9838f067e0912097c5a9025e12d40fd8247181e012c4a987dd117a0322097d1b706fe00bc02494d50c12029c9eb8e072c461fac09782d1135655744da412f8722379204dc17f10f248540bf8327242a1b7426484c307de1d7c04d812e82a742bc1ec839b095104be07682770db6001c09781c502a6112c66b41538db604bc0e280e304b236b204dc4c30dba1d7c1f784c90db64854080809b025f04bc093c737038600c4b1141018be200a48ea409b8a9a001c019867301360044af785b681970ffc19e8eae813705fc258889106ee164cb2d844b055100ce0bf8033000e026c29a854f0196245412193b70daa1b7442f875f00221e2402dc27700b603b60768e39076a352a076c3ff0756353a065c0330136153c0768535000e05fc31695b50202065c98f82690ac2135c1a8836f0a2612449858c750c8a05040c680e50822032c072840522d617dc2fa83ed1e39032e0b185f70bea032c78c41018066026c2a7817f03324cec14a827681db071404dc03301360404316890101d904062d280ed83861cda04dc34d0c5a05fc145817f0482135a019c0ed243604040b681c30c5a00cc18f81ad00d900ce08080ed02da18b416595b502fe017c0938bc1064e03a404d921502a60edc0194127a3fa31d42cb8682820303b40bf8101242a135c120817f276e140426b86dd0daa122c0e1826f02b21ac409382af095e00ac99c805f116d09be93e878904d6074c052826e820303b40bf8327054a0404157927d00810abe195812700d90406076817f0b520c9c36a86dd054a486c120805f02020b2c093927b09b6375a080c78902021a0a120c17f276e140436a848b069a49f43c48241095d0a960bf828b90f2370c0cc40ed82fe14d414582a50a3e07141dc92a7276e1b5436e890d242a1d7c00d819902b21ad47c0855d2cb61e2412b88f7000e03b441d8473084503b6003921b08fe473c157832124f60d6407642af86be2034076c2c51a7a03b2152c28b0a6a06f40bf8199038a071c99d829503a609dc90a854b064e1b74486875f003655d4179898919aa095c47b835906b620ec8fe855d084610e46bf8325219634f42064295862a485463a8326851705fc43c96410c5a05fc43c817f0a6a134c28b851309ae1b540cb81f70c8a0102138c1c5032e4f7417d834b2cda57ea134c2cb048605fc49f8fd1038a59b4ad38326848714d40bf8159276e21e449f4219859605fc10c898906b20d6c121815906cd090ead38153032e153c2db4219a6260b2ca328219004a067c18e86d50a6a001c0fa92c9017209c424584c3057a569c0a98241832e074a111d003097e45220edc9b103a226d20d9d111081644fc2f8802921e6475437a841283630a4c4e341a9826217c4014839923aa0abc390418bab3200a4129416993fe16344f9413586ea23fa098c917005217c208dc05f00fa049408d8a2513f20e1c500411b8256116c042811b034904ae06380c5170104960e3803481db24cc4d4408d935a26ac4de94eb137500d603e81b300be0d341758373006901f602f807d113e087c0d4845b039200c4046834f1e61023644f869f01d6049203ec13500be04c403b85310256190c01181a9020611cc22d816906f201f45eb80ed0ff2281c0628085011a2e045898269048501f60958473026a008c02f813100ee05a41bc85310a6e1cac0c580c70ef61e1c3c8918710c64cbc0d88bb70baa) (ReplayFast.packedGroup 6 0x253c00141898312000a0e4c9150005071e44f8002838b21d400141c38772000a0deccbb000506e64a48002835b224400141a9acd6000a0cdc8410005063e6bf8002830314d4001417b8a3e000a0b7c1c5000505b6395800282c314dc001415b8a72000a0a9c7310005053e0e38002829b06f4001414588e6000a09ec551000504a62a78002824b1534001411f8a96000a084c549000504162a3800281e3148400140e9992a101464840db867a437206bc0030a9e0362069c3b508163a3a067c0d7000502b62de82728133000c28f883e810f15bc0014063860a08dc57640578ab60f6a018c651000500267fa84bd21e5000e018821f0386002418f805700c6000c22e844f10e60eea001c0090e7a000c18f83652195018e0fc805704ea018c28c81ff0a22021c004831f00ae00c422e80ad0835021ea8682ea80c700c410f80090e7a000c031844f0336000c004831f27fe0512031c0090e7a0b5c33281d88007002400185bf00bf17c401485e88017017c22f909e8007000c0048031043e02942f840038006002c004808700c6026429f8f472ad10266018821f12ee03c2031c00b0062087c078800b00060024018821f0e7a018c04381ad063d018e004831f00ae08d41c540038012002c39e800300c614ec0d4406380160264069806300ae033a069c0090062087c005873d11ea08d40a240cf89ba0eec1f1833507d1026602b8031043e0bbc082406380120c7c02b919f10ae461c031857308c5018e004831f00ae1444b1b400d887e0034447405f88be0074748400d845e08ec740400b806205ba004c009006215dc10f4009873a036c018821f0016002438782ef03d2003201bc7010d7605ca004c00b001a00c410f805f073a000c004803702b2369c3038660806f002c1ce83110062087c02f80030012015c28885190afe1e3c9e793d50fbe10b421386070d2e46b440081a3028610c4259400d80160e7424a80570a220e8c3ef800d08ba54345c28464801b002c1ce849500ae14441d187df05ae17845c282ea80170264005839d0062087c02f8057001a0024043851101a600dc06780e90a1e018c28c40e989164f549e786970c0e4d546398778819f00c410f8037073a021c02b80cf05dd034e02b800d073a00c410f805f0012021c288800b045a12541d087df10b20ce4325814d236611940ac86d107fa11ba067c38d00c700c410f805f001202940ac86d11466018c35781df0ce64d5415e40638062087c02f800902b2034c17f88b1278e04f40124037873a021c32383990062087c02f800900ae36f43b2868105de0e342dd86e502b21a24a7288b1042d0036005839d00061cdc07480632139002e1ce800d061a002c01b80570a8604949e740378016015c1ce82d7066a0872005c031043e017c004803702b20f9c24c870100ae150c067850f014a002c29d848b2626063c0cc400b80ae0e74277800b066a0b5a005c39d00161392067c0570a860ea41cf4037806205ea006c0db0007003400181ff02520e943a7829b00621f743ef9187166646b416688c7035d000e001800d80ae07f2001c74f0062087c001805f03fe04a402b810904ea28241f895df03b21f743ef9187166646b416681a501d6003405e8037004e25643b48145019e0ccc2ac9092821300c410f800300be054c0529443028a047c3f593852bc2156c2ae86570211047e018821f0006017c0ff8de7242610fc0a7811f06fe056c47d41538062087c001805f0e6e167a001c31f0b9a07fc094805703b207f414d874f063e00c402b887307e2577c0b281610fba1f7c8c38b33235a000c166414f887e1fac27c814f067a232c849414fa11e08bc82c412980ae078a092c3390c220c4208fc457045e105202bc663006300c419c805705d653cc16b40318062015c0a7410583ca11aa074c52b0416146a065c4930ac1026e573955d16590246853801d1d35022e11981810251021607182c2809b024c8638fa70c9a426201dd14f0816446201ac0cb011500ce0bf8033009a00d401d80850122122c2d280e9012211f4241821f25fe056439b820b0062049423283e529e61172048c20b013606640e18143069a06e2042c17f10f200ec01a804d00661fcc16384d70dba021424593b70a0212c4256809101d3017c3994091812211f424183cf0ce200ac1de935903960d741ab964a810b00ec1058035013607ac01a803b0416026c026803309ee19e4092853d08ba431c37e9098807700d42a7804c806b00d40e2817f009a00d402f803b00db17c401480848077013401a805f063e00ec1b282d68077013401a805f2436041401d806c806b047c019848b009a054c23e92ff02b20f34220848308860f441e7822502fe07240cb8389006a00c41d689e507ca08040749215081e15144624153809a00cc0bf89152c82224436e92150ebe596c00d8127086a001c21b4127912221042f98535000e054a08fd21b006605fc09381bd0a6a071c08f8271032e21e426b86bf02da35fc08081a103761bdc1fb90f304863ee20ddd1010bae3f020d0d14707ee45820b6c4ed0192451c1e0912a819307ec60788b50191049e1a6853d21b1047e0bf811f024e194432f813f8bc657ba093d21503421d7a08fc04d037a00cc0bf8011127e050caba8df519aa152c08f80d90ca24dac90a88cc823f001c08182cb2bde)) (q (ReplayFast.packedGroup 6 0x5b40a6848b030205bc0a18197032205640ab84ab254e087c2e383e10aea00cc1f780ad00aa038c13d844b00f605c402d8d850df62aa202dc2830df6536a02ac09f010a05c40b48a308077060403781ad0322056444692a6800b0014037819704ed0016002819504e5001601d84ab09160a240c08199099e016c002805502e6084a02dc48b007612ac0cc818102fe096c45c88f7095606640bf814d038600dc0b6869715f218dc9a9403b89160a240e1803702da05340c0816f035a066c0de81eb0286065c0c892a70b8e00ec019800701da48541f782b70896026447b808d021e29bc5048171160100ee0cd8197007603b4093403b83360644245828903024a9c2e38524806f122c0bd8181006e00ec0cb819102ae4a9c10f85c7000e09fc076805b107609dc2b881e4810b06243ef403b8916082c0cd80370302001c13f822504260a2407680130022011415840378916060401b819b0416001c13f83d102e60a242e3931f00b500de0c8821f03024a9c2e38197091605bc000800704fe03b41f7827704020f3c225841d005600dc8e880848003060401d826f0172000424583cd0336001c13f8449032e03b203dcd1102263282023cb9522ee327a000c14f04de000405c859b0b1e166413b819705f60604078813d00761cd40b384b9087e09e4acb8c2f008e0a7c10387190499011e07d8c12800309bc0a7818101e204f401d873500023664023807b01ba02ec97684d703fa065481c81de8177004498c407b84de0604380807b0dd212440c1407b84de0604078813d1b321c040a6816f25da134426b8d710922061c52b404784de053c0c080f1027a00ec39a80011b321c0405c814d02de033c68d810306aa04e434a861900f635c40238c5514ae06aa03dc26f0302144c21d92ed0b6616f413b4047800209bc06e814f030203c409e803b0e6a366468d8357069607f402a828e80030554137803b0c4a476c20e85ff00f609bc0c080f1027a011c008814f00761cd4115837102de02ec38d800105d902ee11080cf242202ea023c0470ea6377c11940bb8442062c7a18f510fd62c8a03dc14f030209bc078813d00761cd4380841d045617fc1b88221017205bc03d81f32b4237a41cc871b036a02ec52b84d7263e066205dc43f044212e400d80bb242249e40c58f431ea209e43f5959715cd05560a7818104de03c409e803b0e6a02e40a6816f262605d40aa82190036061c11091db0e0207cc28980b9030209bc078813d007605340b7805f0ebe4f5c0ef80db03fa12d40cb81950df6102417d84d70c1222cc38d918f0505061e00d8619030e315210cc03b04de02e40aa814f030203c409e873502ea4c4c52b8025043218646cc81aa843300ec13780b902aa053c0c080f1027a1cd438081f30a2605bc06f93d703f907ce13781810307039c0c1415582aa0c2ca6c82fb0c4a107410c41838076060452b84d3051609fc9eb827681cf03c40cf91b88173060413780f1027a00ec0a7816f0b2e1cd438080e7255618b494c86b326260dbc248826d032205f417a81f318aa00942c281b50171039e0a7818104de03c409e803b0e6a1c042cb848b02e61b5c93f93130c72039c13f818300b509be137814f191e05bc0a7826f13f2181c2ef426f82ce181c1384167829a05bc4cf8167029a2aac137814d029e181c5408aa90bbe2414a3f8a61120221c2137c18104de00ec003827f05120a2c076844904ed0a2e0c0885f0b650a2610b819503bd09fe0c0805f02020a32137c14d0c0e060428985150a2e122c248826f154224842b4805d017a050c0fe936b0c8a0bec2028a6a84df05342458aa10076053c0b78607079218a4540826f0ad2177c02e947f02862984407887084df268c2b4805d026a050c4ca880f132d061e167810282cf053c0a68a810c0e0deca3f41179a66278c4eb8d5f13b101be245820a807709bc0ca818100760f1c09e403b807609bc0ca8181006605b498f8184807709fc1378195032e05340b78181022e4a9ca11816709ae19cc11f85cb2b6a061c01d804b0e92154c0fe806f055a0a0c144403b80760eac2404187ab92105c04dc2fb0135045e13f803304de06540cb814d029e05bc0c085c70dae16ec2e48217043e087406d85132b6a12d437d804b05f6011c1458cd314de061c08b8602851705340b787490aa607f403782ad0506180a13fc26f032a01249eb8273843e217c0e4426f830209bc13f81df01da0a2c0bd848b000e11241399294811b02344c7428bab564f5c2f18007054d09fe0c086730386063c55842738302004c2f184c5056509c61bc947e811f023c19e83ff1d3909be13b8673053909b60c095d284d3100c590425980be04046d0424d8c1642f2123c5df19e1091607280b12301090e0c082b081b7090c1f680da8487437c1e090ea80c301841f6833d213d090612083ab07ee44ca120d13907da453211fc5c72b6a0a7a065cca715f6328c19b8033188d000e0658002824f049c001423b8a12000a11ac24d000508ce2918002844b13b4001421fac82000a10ec58b000508662a08002842f158400142138682000a106c4cb0005082e7968002840310dc00141ff86ce000a0fed1fb000507e677a800283eb2b6c001419d833a000a0f5c5f3000503de07b800283cb17ec001416782ce000a0b8c1710005078e52d800283b3) (q (ReplayFast.packedGroup 6 0x8bc03dc30515d9016e0b7803500ea000c0538043006647d4ae48195032e102c02d808900f604a47e08197000600cc02d806f029e12e424e809781960236046833f066631c2046caef066a2cb203dc40b067a00cc037800108a6409403d8fba8113484c01a407b867a127416f807b1dfa079c841407b845e076c58a8aef018e0c14775405b806a484c205833d032e12e40f1805a80cb037c07280b303f1016e8808faf01de43a201ac195032e01bc001814d029e00cc22a82170a06060426b85f1006a04f42dd81850bde01f42c88aa114de593a01ac4d70b7606040b68184804f009c1d58034804f009c1f6833d2211009e02d9112802f02a41e0840b227d000e0ca819700f6000c0328129002e009a02bc0a907823ee427d913e804f096405483c11f7244fc0d984fa802f000c0328129032e12e490982268007027405181950006217c3af81c900ad000e04e80a3000606040ea8205025201ec0ca8197029a053c10f837f0f4e0bec0d081fb181e005c04680fa800702740ea802701e200cc0518195032e053c0c08001027a001c044821f09ae085c00183db26d61e9c703802505f602c406a80a10e3604ea044c007013a07540518195032e1d7c0ff805680f7009c019809d014606540c081c5028a015403283db0ab61d7c0c240658002009c0ca8181031a0a2c269403b85c61552013c027025200cc04e80a3032a060401d802904b2179433a866f0ebe000c0c28025077a369201dc065004e04a40cb80a301ee01bc0b7862d007601ec30380890096025c05280f504c2091a052c65910be45948959161094e3f0a04bc62d034102260cb80a301ee01bc032862d004e04a40198195029a053c14f86bf007e02240d081fb011a005c03e80c8811b0d940dd4089823e02740518089012e11c441d403b832e01bc0948033029a053c01d8c61011a325203dc197014603dc03780650c5a009c094807b014a012c0d040a5804e04a40b7931b0cf611fa04bc51305150226249828a80f7065c05180f700de01943168027023e04a4019809d032a0a7c01f807b004a124c145800280f7067c037862d053e029405783c1085e023c059883b04d61bf489f4065804e04a40cb80a301ee01bc0ca816f00f602240328097015a02be87486fd224502b609480a5085e023c6d38ade812f03dc037812900ca025c23f40a9a2220fdc89140a5a2b6102c89340979b4e45ac0d4867a811301ec04e80a3032e009c07b806f006606540a6816f012e11fc33a808901ca45ac0528aa103a23c02052d16b0235025e03d802702de11fc0138129032e028c019809d032a05bc33a808901ca023c063812c811f3c4c37e8f2a80f7028c0138129032e00cc0ca814d029e01ea044c61d050a07a41b781490e920bd45f78dd8810b05bc23f407b81ee01bc032803b19d5019612782fb18ea188a01dc0e9080a21c462e833527aa1bdc8804027832e028c07b806f006605340a7803b004e0214044806f01d221c403290df1f5a127403d8cf080cb01942f54085832e028c07b806f0076009c019814d029e05bc074833d075621c4042807b18c2023667887cb184d01ee202807a810b0004037800b1b4e039478c916b080a058a03dd50d1845019619d8b4a8077065c05180f7029e05bc508803b142200040378033067a01943168d33224a3ecc872808500f50196000800b1b4e0394032403b832e01bc019814f02de00ec86f8fb1010a289c0a589e30113002c10a4085880a27ac19a89fa80f7289c297814b1b4e045a032c33d0756447c2168f1880b331dca004055829e001201dc0a5004e0744212802f000200ec07289c9011203346f385f48077029401989eb00020154149803b2aa1015612781e913c20154196856313f5015620590f4807702c40008245052227841b689b713f5009e212802f014a028c1168001080e00ec1278627204a073485083c303a2015413a880505261134ab19551015e02cc122879d0f4202a40ae91e300b23d9c7d68195004e3fba02cc4b909ea1bd437d862d22ae455425a8125107501560528425080e0394456403b813a00ec212802f080e015498c803480ab109401784070076027488983c1263244ba01dc407084a00bc000803b015e031c2fa403b880e109401780a5045a00ec812805500b2485401a805b878244ba02cc425081602d48a690811ef2039403282752cdd015688b9115222600d490a885f016e446c32986f1012d00ee2038425005e092433e82b900b20a8c5f681d1214100d61fb840b220d002e00585bd000a00d41d995ee806b015400585bd007617bc0198001006a34fc9ef8267240100d60b78055001616f401d85ef0aea00040c0856d03de00d407280df031a039a01ac00b0b7a00ec2f7805502de15b4047936507de06640718767006a1bec5114055a426002a01dc12f032e4c92005c03b264a002c01d80050302040402d400b807600140008181001605b409e819d0a0a134463a86bb116234ea005c03b00664c4c002818100f616ec56b8185032a05f402a800a80f700ec002818100b7135c268819509221acc17d936b001501560c084c718ea0bec9b780e7099900ee01981810322087426b85bb030a05b412c4005838600dc0b680050076066c02a81b9043e16ec0bf94f880ab06042de803329f20cc201dc005006e00ec2c981c30cda) (ReplayFast.packedGroup 6 0xd2cb16927c804703440a7803f038605340b78a11138e00f40e3802313262ba44cc403d81a2001c01f816f138e2844066801d82de034401f80e50386122c00e800b006606040d48091022e0cc4047401d801600cc0b7801d007a0114068c15302520012022c16f0066002c00e803d029a070c01f89a301ca45ac0d4807d01220114089403d8c7600bc7a6894d26e20f5c1ea95ab007a00442ad852f10ee03846998229047226ea00ec00b003a034409480ac81a3001c0b6800b006606040bd862701a6087c0dc80a1120e0d8200ec16f003a00fc8b5811a807f05ec245800b0c7600cc0b7818101a203ec0fa81e50322156c26992a7007e1d7c0778cd706a20a3a07dc181091605ec06881c30c764cec2ce82131022004c147835106a6255407d82a106c207fa08dc01d0386116c0a6816f01ca06a40488113008a071c03e828306862a72022c00b2676122c0198181008a07dc08b40458916002c99d82130022004c0c09291008a07dc6b982b08227002c99d848b006606042838113022e4a446b980fa822f4cec109801329f215942e385bb08460ac46b583f71ad9044e005927d17f10246245817b001607d49c783770cf50076005801b87aa156c1eb80110ebe002c7a6802f0061002e00d800301ae002a00dc003001619e4048400b8036007400180690f4a4d940a7800b1b2900760018276803701bc0ac817b091612b40c0801b111a0cc200dc01b00de087c0c981d2803701bc0ac817b091612b46f1803303024c7c3af801d04ee006c0be8d23028a00fc93f8909107504460888af90c6e044c5508a6f23562902089d5df0fba2c948c3853310720b449be41119376263c4d689af130e26f204ac145012a06a2087ca1114420b044cf410d891a1a240fa40f7877e090432d80eda25e12f4802401f8b4e176c924801e8043008487b40e99cda102c738401d81d20ed400e8e1881d3353c2058d4480f34c5c03c80e2807b00f41fc80e8807b00f405580e907fe44c2074c03d01563ae41f68ec0815700f4055812907f2450a055c1291da900f601e80ab067a007476040ab825200f400e8ed4807b00f486180ab01da00f40748deb2c6a1e9400895ef040210d40e192fb02a60012055c03d223e16f407680ab028a017a055c0f7015503b601e80e9015637ac069911f01da03de1ff911481db05bc23f8679224d034e488818101a603dc00980110ebe01142ad83d505620792074ce411c3a164c2ba40ab807a3ab476485930b7a02ac1d983d8815703c42de85931aa637acb1a87a5242a0fbc0c080111d0e39941ed8201086a10f4760813d1cba043481c92c501563b4411687aa807b37ac2e783b51d5a354c0b783ab1d8200f4769933b1cd203ec078843501da48548678e8701d212e40c082050a3a232426287ad1ce503ee2ce894d07b2004c0088911008a090a01ec3ab1d82354c6f5803d219e03d6b2c80ed01df171c9d580d30ebe004407b40ed81e210d42fe403d87563b040b78d530b9e37ac342803d01e210d490a8e8701d212e40c082050a3a232426280df1ce503a603b8e6f097e39ca01ec6f71aa6173c6f5863b1cf6242c24c9215119200f473489110302034a06fc6eb017d034e2c090ae819f48a41f5855b0af9032e06583ff07f244da065cebd07da3b1a064c17b01e24dc205fc685096d02ee78d83c11e2d02e690a931f04a902de90a821a816b16e402f40b381a6428c00e8e94816302c425d84bd1ff502c60db8ff6815f000c99b40ad9e9a0f5401783d70ab60ecc0ef4089828210a421680891e2902a65898c8f067e33aa052c26300ed028e0ca8262812f03c422984510ce6143409e408987da12f47fc4069822213fa031c269136501460c08a57098e039a01ac02b03ae0142010c0210c7d000e01a806900c600b40ca816f0006016c10f837f0092065c019936b0f4e385480a907d1fb641ec7ce823d003100d60348063005a06540b7800300b6087c1bf8049032e00d4044936b0f4e0bec1fb901721120b7c24f8c2881130fdc7cf407b85c230c2034c063005a06540b7800300b6087c1bf80331c2a41ac1fb906e80c706540b78003005a016c10f837f00c601a41f683f703c64402034c063005a06540b7800300b6087c1bf8049032e00cc1fb936b0f4e0bec0348f8b1f9e402416f822f2ca501a617d8203060a01ec117808b050e3e5a031c02d032a05bc001805b043e0dfc024819700d200cc9b587a705f602240318fb7208e44ec117801881133e247ff8fcd200208dcb2a406982de000c016909100b701248f04035800606540198e14805b000c0ca8197029a05bc25c8035006647d402d80891f563fac834802d061e217c873402d80d2572481981cd026601d405380431e1600b496e877f0f061d0c3d780ab1ec654c43bb829b0146438a044c05b02de00d403a8003014e010c016803323ea57240cb8195029a12e4044809720263f2c77981cf00d204cc182816b0efe1e0c3a187af01563d04a9887770536410c051c5b10421025e0b7814f029a065c0ca800300de00cc01a95c923ea01d4053804300b6022401684b905be29bc04b8405093e028c57389bb15e6051c17d897f014a0c141838ee71ff6031406385c70d122b3c6dd8b18814b07347ec8efb02ca02fc062873f0f3a0782051c23d045e41d483b85bd25d102267c38f931f36)))) (q (q (ReplayFast.packedGroup 6 0x1e6c42d402f829e327a00ec379003900ae0b78076803b366c0a8400b829e27e2002c16f000a01dc1fe800b002705bc511400b801600740a2802b07c2004c0b7814d002203fc31d867526d20a4c27c80052c6a00bc0858f56805f0fe40958e5080570074002800b2c6a19e4020401d800a002c0a2801d266e244406b401d82de001403b803100160074094819707fa015a00ec01d006200140058145009218ec1ec859d0c2605bc0948195032e077440c82e705f6014a00ec455001601f40a68031028a0014024863b07b216740ca819705f6098c63e809328b20c04026820705ca29aa00dc0e9076a1002005c14f0016006c00282648037006c00e81df000a05bc0518076803700bc00e81df009200d40e280050c260f6c01a800b003a077c04e801b038a001437180c102f2187c30a802f087601241e780f103aa05bc003803f2cda0c640ac82cb021a00ac2e0868100960be40ca85a880970424158403f806a002c00e81c5000a00fca7292f70b92094a022c19703e900fe01a800b003a077c04e801b038a001437180c102f2187c0e08197021900d6017801d03be012401a800b000a05bc03b801b07b203841fe916a803b002c2f2802f00360014022936b0c7607146b1801d04ea377c0ac802524bd007600d800b0bca00bc022936b0c76358c0e2814d049600fc0b78005009608d42fc818f04be013c3d193df23ae040c071801d00ee123401292ff2ada1a5c04f80c30a622f3c384404f938e377c07191b52869011601f8035001605bc00d8251009e11b41498045018e05345c080f100f1013e01f804b8ce6032a022c16f08da06c201fc02f000a05bc03b84f906fe07140ca8197004a098a01ac02f0016006c01f8045049e4b8c01a40458c5e0fb41d58f1c807f00fc78d83f91cb100fe1ff83ed1cad00d6017800b000a05bc03b801b04a2094c27c837f038a06540cb84e3004a0fb426f402f800a0df4030402381760fb419e8f14804317d41d5833d1e31002e002800b06fa002c0348195004200140b7807700460cf40584023804205bc00d800b004e025c034819501b6001403b85bb0bde163c04480a880170084002816f00ee00d4005863b004600fc0ef8049005e0f6405382f10b3a01c403994e5011603e417089df080e308201fc63b09f2496c2df800c804705bc1fe8022801700d4002816f00ee006c0e2814d007e0124053807100e60114025804f064e002a027c6bf14762be445a8b24809705bc03b816f0092334c30480a700e601c40e287eb29aa2d5c1b7861f03da0454141838f05a5011601f816f0092029c0388035000a01dc99c8262807f16ac01ac16f000a4b4c962805b007e23dc9b594d502b200d201fc16f00b64eac9628b23053e4cec01ace6f0331008e4dd840716310086002816f00ee008401a8911000a4eac0e292c5003605bc02d800525a6202c91483eb1cde2d4c008855b03320f6c0ac84a5013237f40118d55137500d6010814d000a05bc03b801b006a00fc92d85bb0b7e16e40f88195019619cc11a91b502420ae4022403f803600140b78077004200d40e2814d03be01240ca819719a6029c0f880ed0c7a01cc37186130b52596c1ed810d0dbe170470786bf038a03c40b78109000e00fc224879f0f6e4c5414181bf071e503c57c403f8946119c15c8282806b0534002803503be01240ca819707b207c4106861302da067201ac16f000a0f8492d80130022178c2dd85bf0b72345c0bb80fd008a0482010c00502de01dc1be802700d2036c0ca819703e216ec2f785950b224c9481284b3096a0084570804b067e303a011c25711ee0c9c1b1401b8046010c002816f0036013c013814d0102190403b8195032e00d40728cd707b218ec10680a70abe167403394e5033a1ae4987807b05cd00d6027801b02de008c01380c9029a020432086090086202421e83cf006a588c01f82830ba61a0c33e881b162e04240eb8359091a112a01fc16f000a0ff403b4035804e0f3c0b781d5014e065c304816f000a01dc0a6803f07fa0a0c01a868302121a2a01fc60902de07d4246803f006b0ab401a408182de001400d804f004e01dc01180430f4e0f6c9b8936b0abe156c0e286df032a065c173881905f601ee14f805380f61182027c0230086013caf7801b00c1013e011804302de013c66b955109f2029c0cb820b033a12340d3404f804600140e2804f032e0092027c023032a006c0b78005014901160b7803f87fa0a0a012c10d1605008e00d85aa803b064404181ca8037001400d816f1149006e002801b02de335c914401b8c3e001499496350cf9002e2798a36800b0604019800b003603c40a281c5031e05340a98003000e00149b5801d0046013c21e80d52bde0f6c6b880310ab6009404080b911ee05bc0884023803a002c00d81450302063c0a9800526d60004149401d8016006c0a28181031e054c002936b000603c400081c5003a4c5c70380230022014c01f87a50ebe485412d95b5047e23dc04d403f82de006c0788145029a000400581810006063c0a98005003a071498b8e070046567c9b580e308da271a01ec1810689008e019818107b6295c05084d4803b05bc02796232bde0f6c99380308037002c00d80d1007e008c01e80070256007201ec0d1007e070c0a6800b0c7605bc0c0807d012a1c9c0488bf906aa) (q (ReplayFast.packedGroup 6 0x24035812901ee0054023400d81e200dc002800c80df1f742998d9e805b33ac017802d15510196380807a808f07c426b802a8017011c005405782de0192002c00500ad01b6705800a80c704ac005400f800a003c098405f8806002a02ec2bf0015014ea7b800a809f50840054045818a002a020c16f01c900f60028628807700145624037801e04f2016c2fd0015009e0028037009e04a40044025a93a002e0a7816f13f20534002816f0016043a00ac0051459004e34b81bc801b009c012400b82de002c006814d00da271a008c0050ace017a006c005001e00ec380800d0026014c013804500220fcc73784c50e520d2c1ab8359000608ec9b5806f052d0046008801500060014008803b002600b4013401580264cdc020837c8023004c00680cf001e00349b580450076004c013805d002a004406e83d3007a01dc39484210882000202ec00502de0034022801300a64f5c161803b002604a40134045800a00ec0098027001a1c7c98c8011008a0f6c05b92f0808b0014009803b2632009c03a802d80a608ea013c00907e601fc98c81d88027003c0b78005001a00ec380801300f204c402f811d00520d541a583570ace3844699801f096a041c12e84471999007e007835926d6580c21084490882000424b401380620014007816f01e200ec0068455029a0ec4477936b001628840128195027a000c0cb8a1d05f634cc02e82e70e32090432e80f6801b00ec006801f02de28741fe8012803f003c3808172801b001400c800d006e0094094885f003d00360b780270032003450e93ab08aa49f4251800f00761c040738025006206540318ef1013a244a013c005005a0404013402d80764eac1f981ad00120f3c6cc4027804e00960128030804f0014007816f007603c409e81010e361c64445802707a20f3c1ca8d990b5a28740ef8195005a0034022848f029a018c6ed809d1b89018e0b780051442103403180ec808b01140ef402d800a04040ef81970059009e00781ad08d2009a03bcd9927f901760b78d330e0e218c3ae8d6102de017427089e28077053401d800b00ee00140b78a21133e05c450e952b026d00ee01d816f1b2500ee0b7814d133e00140b78077144200ec299800b12e6274463b8da90d7e2f044f48987144500ee0b7814d133e05bc03b8a1b02de002c50e8083007605bca95800b13d20e4416582aa810705bc08c407782de289201dc00502de00ea036c00502de2884439899e801705bc005406b800a01b2033c005154d016e0028cf880b300145c9404d800a31a2024c14f191d003e0a7816f001e056c4cf800f02b62a040b78049030201dc293804d06f60824a07949d0fba1f7c3f286cb0d8e219438b863102de003c0c0807702b6149c280850b00d6083c3eb8489154101360b0815b001e2aaa024c15b000a003c553403b8c6a0162007c161007600146878161007632840b7803b02c228940b7818102c200ec03b95df0fba1f7c8c391ad265e003ca108b96801f09d4007403b870e149c01d95df0fba461c0d7815f0212002201dc16f030201dc01a8c9e80730014686402d821a1b92012c129032a002200fc18101e204f4003800901b2131421a80390a39005e04280d68013007c0048025015e005a012c01f242600240b7801f005a01dc6e98019800a0402004c16f003e3fa40048197033a000c106807701e204f499b8161097a0064111802506fd006689b83ab227d0026006801f023e000c03b8105032e013421a933700324dacb368499000e3fa41fe84bd001238d47dc907f010600ec8a34019803e000c0269337086a047c03b8105032e01240038fe9003224f425e805b1c6a020c8a34019800e12f471a904d1f72020c00c81a080b73fa41fd83fd097a002483f85572099007e2cf8087003e180401c80d9000e03d201ccd5b076a391a00fc08701b205bc7f48089097e01dc0c084d7254e4dac46082990156019c3d3805b0022485498c80391d9e3a2c2f6857b0de2007a01cc3b520aa3cac846858704fa00e2033c089097e03640ee806681133b6c1da916280cf016c90a8067076a423405f916080cf3b3c76c80671d15021e04383df0cbe05bc7f484bd00ee087c09f4087800a05bc02982590202088c03b4085800a014c32f40838d16167428e82b1092d020634b819a80fb06e404396031c0d01ee0028734801b00341168079800a17c2006c00d00a200c2039c005193901860b796228037035c229400d82de08b400695c900c1003602d800d0036000c030c05b001a02ca00dd215266e4eac737816f00ee006c03084bf08160ed4758400da42a08b490985bd0bde16540064071800a014a02dc22d258a016a037c2a71cdd016e116844502de016a033c4bf01bd0146037806702de0014001807707da0ff41d590ab06524b4c0ca8309064e0142037c06702de000c03b806f266e01c485584bd032a3f92038c003266e0fdc09490b480df05bc001807700ce42dc1fb90a90652065485f84bf0501019e0b7806709724cd400281950202098a033c00300ed01464f8840318fd013e02881570302013a030c401097e3b34845823120a5015e08080b503b1014e2de805e80a3060403783d1009f01440b9404d800a11fa025c0050109010609480d92c6a197a01fc14f194100d629886c1070e22fc9c996311d0621a443591ad0bba) (ReplayFast.packedGroup 4 0x42001c001009600340948003008a006c02c8379000a0024aef806f172d000e0038129005a001c001808f00e23c841fc8e5e80030004006800f0026114c030805700860052009c04100c6008c0388020801f004c0078036802703c40bd80ac801f00040078013005e00aa009c593003201c402a807d07a9003e02880308003001c00780010059003e0068129001e00dc0258441002300240ca8016801f03c401e400d800e00340078379004a17846108d9b003a4d4c67180130055003e0a7800d0092014c039400d800e00340a78065025201ec028803100f201c40078011005201a400f8027005900c60038129006209dc90a802f005600cc02a936b006a017c2d7840504ae2c6a01ac00700e6013409a805a805f0ff4003402d87fa00aa006c00d00590016003800b000a017c324402d805a00fc00383792bbe366c00e87df19fa0624682402d800e053c1c38533006a00ac0b88009000600cc0c88bcf23661c249d08123192e0b6434b85a30119006e0228b6c800f0534003401580d21e9413b400b82520032003c02f1552577c3ef8859277600bc55495df0fbe46b41bc839d005a001c00a80270006002c67d9503034a30c405e829303d24dac03c801a802b00e402f802f1552577c3ee918706f200ac079949b261a03ac02e815f09ce))) (q (ReplayFast.packedGroup 2 0x1f7c8d68009001b068c0038001028600cc1b28a73066a2ef437f8081154100260008066800b0e94003800112a60dec31b8a43074e0cec536800915424fac0024009800200ec0ac864f00d90016000804f0346199c5294003800e000c02a802c8007001c000814d080a2a82000c14f0002012c00184430252) (q (ReplayFast.packedGroup 1 0x1436186c1005600cc5394005800a053c0008a80800b0004007803b000a1f7c3f091ad0eae00bc0068aba801f082400387dd10ca4fc401587e10eae) (ReplayFast.packedGroup 0 0xa68001000600240298a98800700140058002800b000455580070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34145 : (runProg 6 (evenMask 217) (s34145,get4 s34145 0) p34145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h62 h64 h76 h80 h88 h92 h100 h103 h108 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34145 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,Z7367,(R u1 Z3 1)⟩,⟨Z934,(R Z4859 u100 100),Z934,Z934⟩,⟨(R u44 Z1826 44),(R (R Z5590 u39 39) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2719 113),(R Z6496 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z130 65),(R Z4009 u100 100),Z7606,(R u65 Z130 65)⟩,⟨(R (R Z1119 u24 24) u30 30),(R (R Z5260 u39 39) u103 103),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R Z2080 u103 103),(R Z5706 u124 124),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2891 u88 88),(R (R Z6806 u24 24) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z349 u103 103),Z4426,(R (R Z7722 u64 64) u92 92),(R Z349 u103 103)⟩,⟨Z1360,Z5372,Z1360,Z1360⟩,⟨(R u109 Z2313 109),(R (R Z5824 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6972 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z550,Z4696,Z550,Z550⟩,⟨(R u29 Z1566 29),(R (R Z5473 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2526 49),Z6138,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3427,(R Z7171 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3767,(R (R Z7502 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z981,(R (R Z4879 u39 39) u103 103),Z981,Z981⟩,⟨(R u109 Z1917 109),(R (R Z5617 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2779,Z6560,Z2779,Z2779⟩⟩,⟨⟨Z179,Z4210,(R (R Z7644 u24 24) u88 88),Z179⟩,⟨(R Z1169 u24 24),(R (R Z5285 u39 39) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2156,(R (R Z5731 u39 39) u103 103),Z2156,Z2156⟩,⟨(R u62 Z2958 62),(R Z6831 u92 92),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u80 Z384 80),Z4494,Z7756,(R u80 Z384 80)⟩,⟨(R Z1407 u92 92),(R (R Z5393 u39 39) u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2357 109),Z5849,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3258,(R Z7008 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4777,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),Z5494,(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2558 113),(R (R Z6248 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3493,(R (R (R Z7227 u24 24) u88 88) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,Z7526,(R u1 Z45 1)⟩,⟨Z1009,(R Z5205 u124 124),Z1009,Z1009⟩,⟨Z1962,(R Z5653 u100 100),Z1962,Z1962⟩,⟨Z2817,Z6656,Z2817,Z2817⟩⟩,⟨⟨(R u14 Z255 14),(R (R Z4282 u39 39) u103 103),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u14 Z255 14)⟩,⟨Z1254,Z5306,Z1254,Z1254⟩,⟨Z2209,(R (R (R Z5761 u39 39) u100 100) u103 103),Z2209,Z2209⟩,⟨Z3005,Z6858,Z3005,Z3005⟩⟩,⟨⟨Z455,(R (R (R Z4557 u39 39) u100 100) u103 103),Z7788,Z455⟩,⟨(R Z1437 u12 12),(R Z5421 u100 100),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2435,(R Z5986 u92 92),Z2435,Z2435⟩,⟨Z3318,Z7085,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z812 80),Z4800,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1723,Z5531,Z1723,Z1723⟩,⟨(R u113 Z2612 113),Z6392,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3540,(R Z7282 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R (R Z7574 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u29 Z1050 29),Z5238,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2043,(R Z5677 u124 124),Z2043,Z2043⟩,⟨Z2852,(R (R Z6736 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R Z295 u78 78),Z4354,(R Z7692 u92 92),(R Z295 u78 78)⟩,⟨Z1322,(R (R Z5344 u39 39) u103 103),Z1322,Z1322⟩,⟨(R u44 Z2245 44),(R (R Z5787 u100 100) u124 124),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3047 u124 124),(R Z6890 u92 92),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z524,(R (R Z4627 u39 39) u103 103),(R Z7841 u64 64),Z524⟩,⟨(R u93 Z1495 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2509 113),Z6046,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3351,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z904,Z4831,Z904,Z904⟩,⟨(R Z1787 u39 39),(R (R Z5561 u39 39) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2653,(R (R Z6460 u24 24) u88 88),Z2653,Z2653⟩,⟨Z3616,(R (R Z7334 u24 24) u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3726,Z7385,(R u1 Z10 1)⟩,⟨Z954,(R Z4863 u100 100),Z954,Z954⟩,⟨Z1830,(R Z5595 u124 124),Z1830,Z1830⟩,⟨(R u62 Z2736 62),(R Z6512 u92 92),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z148,Z4021,Z7620,Z148⟩,⟨Z1138,(R Z5265 u124 124),Z1138,Z1138⟩,⟨(R u45 Z2084 45),(R Z5711 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z6815,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z353,(R (R Z4439 u39 39) u103 103),Z7735,Z353⟩,⟨Z1370,(R Z5376 u100 100),Z1370,Z1370⟩,⟨(R u109 Z2317 109),(R (R (R Z5829 u39 39) u103 103) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R (R Z6981 u24 24) u64 64) u88 88),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z556,Z4708,Z556,Z556⟩,⟨(R u93 Z1580 93),(R Z5478 u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2530 49),Z6184,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3452,Z7179,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,(R (R Z7507 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z986,Z4888,Z986,Z986⟩,⟨Z1936,(R (R Z5625 u39 39) u103 103),Z1936,Z1936⟩,⟨(R Z2784 u126 126),Z6570,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z194,Z4226,(R (R Z7652 u24 24) u88 88),Z194⟩,⟨(R Z1173 u24 24),(R (R (R Z5289 u39 39) u103 103) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2180,Z5738,Z2180,Z2180⟩,⟨(R u62 Z2964 62),Z6840,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z392,(R Z4502 u124 124),(R Z7765 u64 64),Z392⟩,⟨(R Z1411 u92 92),Z5398,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2383 45),(R Z5863 u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3263,Z7025,Z3263,Z3263⟩⟩,⟨⟨Z724,Z4785,Z724,Z724⟩,⟨(R u80 Z1642 80),(R Z5503 u124 124),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2578 49),Z6258,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3500,(R (R (R Z7237 u24 24) u64 64) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,Z7534,(R u65 Z65 65)⟩,⟨Z1018,Z5213,Z1018,Z1018⟩,⟨Z1967,Z5658,Z1967,Z1967⟩,⟨Z2828,Z6680,Z2828,Z2828⟩⟩,⟨⟨(R u14 Z264 14),Z4314,(R (R Z7676 u24 24) u88 88),(R u14 Z264 14)⟩,⟨Z1278,Z5314,Z1278,Z1278⟩,⟨Z2232,(R (R (R (R Z5765 u39 39) u100 100) u103 103) u124 124),Z2232,Z2232⟩,⟨Z3012,Z6869,Z3012,Z3012⟩⟩,⟨⟨(R u14 Z476 14),(R Z4568 u100 100),(R Z7796 u64 64),(R u14 Z476 14)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R Z5428 u124 124),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61)⟩,⟨(R u80 Z2471 80),Z5996,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3323,(R (R Z7095 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4806,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1735,(R Z5539 u124 124),Z1735,Z1735⟩,⟨(R u113 Z2616 113),(R Z6408 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3572,(R Z7309 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3882,(R Z7578 u92 92),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),Z5242,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2047,(R (R Z5683 u39 39) u103 103),Z2047,Z2047⟩,⟨Z2868,Z6759,Z2868,Z2868⟩⟩,⟨⟨(R Z299 u78 78),Z4366,(R (R Z7696 u64 64) u92 92),(R Z299 u78 78)⟩,⟨(R Z1330 u30 30),Z5352,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u44 Z2253 44),(R (R Z5792 u39 39) u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3051,Z6923,Z3051,Z3051⟩⟩,⟨⟨Z531,(R (R (R Z4638 u39 39) u103 103) u124 124),Z531,Z531⟩,⟨(R u93 Z1499 93),(R Z5454 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2513 113),(R Z6058 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3372,(R (R Z7127 u64 64) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z920,(R (R Z4841 u39 39) u103 103),Z920,Z920⟩,⟨Z1811,Z5566,Z1811,Z1811⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R Z6472 u24 24) u88 88),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,⟨Z3620,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R Z7490 u92 92),(R u65 Z19 65)⟩,⟨Z962,(R (R Z4868 u39 39) u103 103),Z962,Z962⟩,⟨Z1834,Z5603,Z1834,Z1834⟩,⟨(R u62 Z2754 62),Z6534,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z163 u12 12),Z4034,(R (R (R Z7634 u24 24) u88 88) u92 92),(R Z163 u12 12)⟩,⟨(R Z1143 u88 88),(R Z5272 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2121 109),Z5718,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),(R (R Z6820 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z366,Z4452,(R Z7740 u64 64),Z366⟩,⟨Z1382,(R Z5381 u100 100),Z1382,Z1382⟩,⟨(R u109 Z2321 109),(R (R (R Z5836 u39 39) u103 103) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6990 u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4769,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1590 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),(R Z6192 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3458,(R Z7204 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R (R (R Z7511 u24 24) u64 64) u88 88),(R u1 Z37 1)⟩,⟨Z992,(R Z4902 u124 124),Z992,Z992⟩,⟨(R Z1946 u46 46),(R (R (R Z5629 u39 39) u103 103) u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2789,Z6584,Z2789,Z2789⟩⟩,⟨⟨(R u65 Z226 65),(R Z4242 u124 124),(R (R Z7657 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1191,Z5294,Z1191,Z1191⟩,⟨(R Z2185 u108 108),Z5749,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2992,Z6846,Z2992,Z2992⟩⟩,⟨⟨Z406,(R (R Z4523 u39 39) u103 103),Z7771,Z406⟩,⟨Z1417,(R Z5405 u124 124),Z1417,Z1417⟩,⟨(R u45 Z2395 45),Z5956,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3310,(R (R Z7041 u24 24) u88 88),Z3310,Z3310⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4790,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5521,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),Z6284,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3506,Z7249,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,Z7554,(R u65 Z69 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5219 u124 124),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1972,(R (R (R Z5664 u39 39) u100 100) u103 103),Z1972,Z1972⟩,⟨(R Z2836 u103 103),(R (R Z6719 u24 24) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z276,(R Z4329 u100 100),(R (R (R Z7681 u24 24) u64 64) u88 88),Z276⟩,⟨(R u93 Z1292 93),Z5327,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2236 u108 108),(R Z5773 u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3037,Z6874,Z3037,Z3037⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4589 u39 39) u103 103),Z7806,(R u76 Z489 76)⟩,⟨(R u93 Z1487 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2482 u108 108),Z6008,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3327,Z7103,Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4818 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1756,(R Z5546 u100 100),Z1756,Z1756⟩,⟨Z2645,Z6432,Z2645,Z2645⟩,⟨Z3585,Z7315,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3942 u39 39) u103 103),(R Z7585 u92 92),(R u65 Z116 65)⟩,⟨(R u93 Z1088 93),Z5249,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z2053 u39 39),(R Z5690 u124 124),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2874,Z6773,Z2874,Z2874⟩⟩,⟨⟨Z317,Z4385,(R Z7703 u92 92),Z317⟩,⟨Z1351,Z5358,Z1351,Z1351⟩,⟨(R u44 Z2263 44),(R Z5799 u124 124),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u44 Z3060 44),(R Z6948 u92 92),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u76 Z541 76),Z4656,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R Z1552 u78 78) u126 126),Z5458,(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R u113 Z2517 113),Z6092,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3393,(R Z7136 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z924,(R Z4846 u124 124),Z924,Z924⟩,⟨(R Z1815 u100 100),Z5571,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2679 u100 100) u124 124),(R (R Z6480 u24 24) u88 88),(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩,⟨Z3639,(R Z7347 u92 92),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,Z7496,(R u65 Z23 65)⟩,⟨Z970,Z4875,Z970,Z970⟩,⟨(R u44 Z1838 44),(R Z5610 u100 100),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2770,Z6546,Z2770,Z2770⟩⟩,⟨⟨(R Z167 u12 12),Z4194,(R (R (R Z7640 u24 24) u88 88) u92 92),(R Z167 u12 12)⟩,⟨(R Z1147 u88 88),(R (R Z5277 u39 39) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2136,(R (R Z5726 u39 39) u103 103),Z2136,Z2136⟩,⟨(R u62 Z2947 62),(R (R Z6826 u24 24) u88 88),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4470,Z7745,(R (R Z378 u16 16) u24 24)⟩,⟨Z1402,(R Z5387 u124 124),Z1402,Z1402⟩,⟨(R u109 Z2325 109),Z5842,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3242,Z6995,Z3242,Z3242⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4773,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1594 93),Z5488,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2554 113),Z6224,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3464,(R (R Z7215 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R Z7520 u92 92),(R u1 Z41 1)⟩,⟨Z999,(R Z5198 u100 100),Z999,Z999⟩,⟨Z1954,(R Z5644 u124 124),Z1954,Z1954⟩,⟨Z2805,Z6606,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z239 65),Z4262,(R (R Z7662 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R Z1197 u88 88),(R Z5300 u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2189,(R Z5755 u100 100),Z2189,Z2189⟩,⟨(R Z2996 u124 124),Z6851,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4542 u124 124),Z7783,(R u65 Z441 65)⟩,⟨Z1424,Z5411,Z1424,Z1424⟩,⟨(R u109 Z2412 109),Z5978,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3314 u126 126),Z7060,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4795,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5525,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3525,(R Z7264 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3874,(R (R Z7568 u24 24) u88 88),Z88⟩,⟨(R (R Z1040 u88 88) u92 92),Z5230,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1976,(R Z5671 u100 100),Z1976,Z1976⟩,⟨Z2840,Z6723,Z2840,Z2840⟩⟩,⟨⟨Z286,Z4342,(R (R (R Z7686 u24 24) u64 64) u88 88),Z286⟩,⟨Z1307,Z5335,Z1307,Z1307⟩,⟨(R Z2240 u108 108),(R (R Z5780 u100 100) u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3043,(R Z6882 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z501 76),(R Z4610 u124 124),(R Z7817 u64 64),(R u76 Z501 76)⟩,⟨(R u93 Z1491 93),(R Z5440 u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2505 49),Z6024,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,(R (R Z7110 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4827,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1761 u100 100),Z5552,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2649,(R (R (R Z6452 u24 24) u88 88) u92 92),Z2649,Z2649⟩,⟨Z3596,Z7322,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3990,(R Z7596 u64 64),(R u65 Z126 65)⟩,⟨Z1102,(R Z5255 u124 124),Z1102,Z1102⟩,⟨Z2076,Z5698,Z2076,Z2076⟩,⟨Z2883,Z6797,Z2883,Z2883⟩⟩,⟨⟨Z340,Z4404,(R Z7710 u92 92),Z340⟩,⟨(R Z1356 u92 92),(R (R Z5365 u39 39) u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z5819 u39 39) u103 103),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3067,(R (R Z6959 u24 24) u88 88),Z3067,Z3067⟩⟩,⟨⟨(R u76 Z545 76),Z4678,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1556 29),(R (R (R Z5465 u39 39) u100 100) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2522,Z6118,Z2522,Z2522⟩,⟨Z3417,Z7146,Z3417,Z3417⟩⟩,⟨⟨Z930,(R (R Z4851 u39 39) u103 103),Z930,Z930⟩,⟨Z1821,Z5580,Z1821,Z1821⟩,⟨(R u49 Z2688 49),(R (R Z6488 u24 24) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3647,Z7354,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R Z7369 u64 64),(R u1 Z4 1)⟩,⟨Z936,(R (R (R Z4860 u39 39) u100 100) u103 103),Z936,Z936⟩,⟨(R u44 Z1827 44),Z5591,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2720 113),(R Z6498 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z139,(R Z4010 u100 100),Z7607,Z139⟩,⟨Z1127,Z5261,Z1127,Z1127⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5708 u100 100),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R Z2892 u88 88),Z6809,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4430 u100 100),(R Z7730 u92 92),(R Z350 u103 103)⟩,⟨Z1362,(R Z5373 u100 100),Z1362,Z1362⟩,⟨(R u109 Z2314 109),(R (R (R Z5825 u39 39) u103 103) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6973 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z551,(R Z4698 u124 124),Z551,Z551⟩,⟨(R u29 Z1567 29),Z5474,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2527 49),Z6148,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3428,Z7174,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3769,(R (R Z7503 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z983,(R (R (R Z4880 u39 39) u103 103) u124 124),Z983,Z983⟩,⟨(R Z1920 u103 103),Z5618,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2781 u126 126),Z6564,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4222 u39 39) u103 103),(R (R Z7646 u24 24) u88 88),(R u76 Z181 76)⟩,⟨(R Z1170 u24 24),(R (R Z5286 u39 39) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2170,Z5732,Z2170,Z2170⟩,⟨(R u62 Z2959 62),(R Z6834 u92 92),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨Z386,Z4496,(R Z7758 u64 64),Z386⟩,⟨(R Z1408 u92 92),(R (R (R Z5394 u39 39) u103 103) u124 124),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2360 109),(R Z5851 u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3259,Z7010,Z3259,Z3259⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R Z4781 u124 124),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z5499,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨Z2575,(R Z6250 u92 92),Z2575,Z2575⟩,⟨Z3495,(R (R Z7229 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,Z7527,(R u65 Z62 65)⟩,⟨(R Z1010 u24 24),Z5207,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1963,Z5654,Z1963,Z1963⟩,⟨Z2818,Z6660,Z2818,Z2818⟩⟩,⟨⟨(R u14 Z256 14),Z4294,(R (R Z7673 u24 24) u88 88),(R u14 Z256 14)⟩,⟨(R u29 Z1255 29),(R Z5307 u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2229,(R (R (R Z5762 u39 39) u100 100) u103 103),Z2229,Z2229⟩,⟨Z3006,Z6860,Z3006,Z3006⟩⟩,⟨⟨Z459,(R (R (R Z4559 u39 39) u100 100) u103 103),(R Z7790 u64 64),Z459⟩,⟨(R u29 Z1473 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z5988 u92 92),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3319,Z7086,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4801,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1725,(R Z5532 u100 100),Z1725,Z1725⟩,⟨(R u113 Z2613 113),(R (R Z6402 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3559,(R Z7291 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3879,(R (R Z7575 u24 24) u88 88),(R u1 Z99 1)⟩,⟨(R u29 Z1051 29),(R (R Z5239 u39 39) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2044,(R (R Z5680 u39 39) u103 103),Z2044,Z2044⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6737 u92 92),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z296,(R Z4357 u124 124),(R Z7693 u92 92),Z296⟩,⟨Z1323,Z5345,Z1323,Z1323⟩,⟨(R u44 Z2247 44),(R (R Z5789 u39 39) u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3048 u124 124),Z6918,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z525,(R (R Z4629 u39 39) u103 103),(R Z7842 u64 64),Z525⟩,⟨(R u93 Z1496 93),Z5449,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2510 113),Z6052,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,(R Z7118 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z906,(R Z4835 u124 124),Z906,Z906⟩,⟨(R Z1788 u39 39),(R (R Z5562 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2654,(R (R Z6462 u24 24) u88 88),Z2654,Z2654⟩,⟨Z3617,(R (R Z7335 u24 24) u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3729,Z7386,(R u1 Z11 1)⟩,⟨Z955,(R Z4864 u100 100),Z955,Z955⟩,⟨Z1831,(R Z5598 u100 100),Z1831,Z1831⟩,⟨(R u62 Z2743 62),(R Z6516 u92 92),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z154,Z4026,Z7621,Z154⟩,⟨Z1139,(R Z5268 u100 100),Z1139,Z1139⟩,⟨(R u109 Z2110 109),(R (R Z5714 u100 100) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),(R Z6817 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z354,Z4442,Z7736,Z354⟩,⟨Z1374,(R Z5377 u100 100),Z1374,Z1374⟩,⟨(R u109 Z2318 109),(R (R Z5831 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R Z6982 u92 92),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z557,(R Z4710 u124 124),Z557,Z557⟩,⟨(R u93 Z1581 93),Z5480,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),(R (R Z6186 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3454,Z7182,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R (R Z7508 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z988,(R Z4891 u124 124),Z988,Z988⟩,⟨Z1937,(R (R Z5626 u39 39) u103 103),Z1937,Z1937⟩,⟨(R Z2785 u126 126),Z6572,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z195 1),Z4234,(R (R Z7654 u24 24) u88 88),(R u1 Z195 1)⟩,⟨Z1186,(R (R Z5291 u39 39) u103 103),Z1186,Z1186⟩,⟨Z2182,(R Z5740 u124 124),Z2182,Z2182⟩,⟨(R u62 Z2965 62),Z6842,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u80 Z394 80),Z4510,(R Z7767 u64 64),(R u80 Z394 80)⟩,⟨Z1412,Z5399,Z1412,Z1412⟩,⟨(R u45 Z2385 45),Z5865,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3298,(R Z7026 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4786,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u80 Z1648 80),Z5509,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2579 49),Z6260,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3501,(R Z7238 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,Z7537,(R u65 Z66 65)⟩,⟨Z1019,(R (R Z5214 u39 39) u103 103),Z1019,Z1019⟩,⟨Z1968,Z5659,Z1968,Z1968⟩,⟨Z2831,(R Z6688 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u14 Z265 14),Z4318,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u14 Z265 14)⟩,⟨(R u93 Z1281 93),Z5318,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2233,(R (R (R Z5767 u39 39) u100 100) u103 103),Z2233,Z2233⟩,⟨Z3016,Z6871,Z3016,Z3016⟩⟩,⟨⟨(R u14 Z478 14),(R Z4573 u100 100),Z7803,(R u14 Z478 14)⟩,⟨(R u93 Z1484 93),Z5430,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2476 80),Z5998,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3324,(R Z7096 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z830,(R Z4810 u124 124),Z830,Z830⟩,⟨Z1736,Z5541,Z1736,Z1736⟩,⟨(R u113 Z2617 113),Z6412,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3575,Z7310,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,(R Z7579 u92 92),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),(R Z5244 u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2048,(R (R (R Z5684 u39 39) u103 103) u124 124),Z2048,Z2048⟩,⟨Z2869,Z6766,Z2869,Z2869⟩⟩,⟨⟨Z300,Z4370,(R Z7697 u92 92),Z300⟩,⟨Z1341,(R Z5353 u100 100),Z1341,Z1341⟩,⟨(R u44 Z2254 44),(R (R (R Z5793 u39 39) u103 103) u124 124),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3054,Z6924,Z3054,Z3054⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4639 u39 39) u103 103) u124 124),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1527 93),Z5455,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),Z6066,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3382,Z7128,Z3382,Z3382⟩⟩,⟨⟨Z921,Z4842,Z921,Z921⟩,⟨(R (R Z1812 u100 100) u103 103),Z5567,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R Z2676 u124 124),(R (R Z6474 u24 24) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3632,(R Z7343 u92 92),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z7491,(R u65 Z20 65)⟩,⟨Z967,Z4869,Z967,Z967⟩,⟨(R u44 Z1835 44),(R Z5605 u124 124),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2757,Z6536,Z2757,Z2757⟩⟩,⟨⟨Z164,(R Z4038 u124 124),(R (R (R Z7635 u24 24) u88 88) u92 92),Z164⟩,⟨(R Z1144 u88 88),(R Z5273 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2122 109),Z5721,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),(R (R Z6821 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4454,Z7742,(R (R Z374 u16 16) u24 24)⟩,⟨Z1383,(R (R Z5382 u39 39) u103 103),Z1383,Z1383⟩,⟨(R u109 Z2322 109),Z5838,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6991 u64 64) u92 92),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4770,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1591 93),(R (R Z5484 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2551 113),Z6196,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3460,Z7205,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R Z7512 u92 92),(R u1 Z38 1)⟩,⟨Z993,Z5195,Z993,Z993⟩,⟨(R Z1948 u46 46),(R (R Z5631 u39 39) u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2794,Z6596,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z227 65),Z4250,(R (R Z7658 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1193,(R Z5295 u124 124),Z1193,Z1193⟩,⟨(R Z2186 u108 108),(R Z5751 u124 124),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6847 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4524 u39 39) u103 103),Z7772,(R u1 Z408 1)⟩,⟨Z1418,Z5407,Z1418,Z1418⟩,⟨(R u45 Z2398 45),Z5964,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7044,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4791 u39 39) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5522 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),Z6286,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3512,Z7254,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,Z7555,(R u65 Z70 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5221,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1973,(R Z5666 u100 100),Z1973,Z1973⟩,⟨(R Z2837 u103 103),(R Z6720 u92 92),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z277,Z4334,(R (R Z7682 u24 24) u88 88),Z277⟩,⟨(R u93 Z1293 93),(R Z5330 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2237 u108 108),(R Z5774 u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3038,Z6875,Z3038,Z3038⟩⟩,⟨⟨Z495,Z4602,(R Z7807 u64 64),Z495⟩,⟨(R u93 Z1488 93),Z5436,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2490 49),Z6012,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,(R (R (R Z7107 u24 24) u88 88) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4819,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1757,(R (R Z5548 u100 100) u124 124),Z1757,Z1757⟩,⟨Z2646,Z6436,Z2646,Z2646⟩,⟨Z3589,Z7318,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3963 u124 124),Z7589,(R u65 Z117 65)⟩,⟨Z1091,(R (R Z5250 u39 39) u103 103),Z1091,Z1091⟩,⟨Z2070,Z5694,Z2070,Z2070⟩,⟨Z2877,Z6774,Z2877,Z2877⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4390 u39 39) u103 103),(R (R Z7704 u64 64) u92 92),(R Z323 u39 39)⟩,⟨Z1353,(R Z5360 u124 124),Z1353,Z1353⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5804 u124 124),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3061,Z6949,Z3061,Z3061⟩⟩,⟨⟨(R u76 Z542 76),(R Z4662 u124 124),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1553,Z5459,Z1553,Z1553⟩,⟨(R u113 Z2518 113),(R Z6098 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3395,Z7137,Z3395,Z3395⟩⟩,⟨⟨Z926,Z4848,Z926,Z926⟩,⟨(R Z1817 u103 103),Z5576,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2680 u100 100) u124 124),(R (R Z6482 u24 24) u88 88),(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩,⟨Z3641,(R Z7351 u92 92),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,Z7498,(R u65 Z24 65)⟩,⟨Z971,(R (R Z4876 u39 39) u103 103),Z971,Z971⟩,⟨(R Z1894 u39 39),(R Z5613 u100 100),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2772,Z6548,Z2772,Z2772⟩⟩,⟨⟨(R u76 Z172 76),Z4198,(R (R (R Z7641 u24 24) u88 88) u92 92),(R u76 Z172 76)⟩,⟨Z1148,Z5280,Z1148,Z1148⟩,⟨(R u44 Z2150 44),(R (R Z5727 u39 39) u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2950,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2950,Z2950⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4476 u100 100),Z7746,(R (R Z379 u16 16) u24 24)⟩,⟨Z1403,(R (R Z5390 u39 39) u103 103),Z1403,Z1403⟩,⟨(R u109 Z2326 109),Z5843,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3244,Z7001,Z3244,Z3244⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4774 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1595 93),Z5489,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2555 113),Z6242,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3465,Z7217,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3820,(R (R Z7521 u64 64) u92 92),(R u1 Z42 1)⟩,⟨Z1003,(R (R Z5200 u39 39) u103 103),Z1003,Z1003⟩,⟨Z1956,Z5646,Z1956,Z1956⟩,⟨Z2809,Z6608,Z2809,Z2809⟩⟩,⟨⟨Z244,Z4266,(R (R Z7663 u24 24) u88 88),Z244⟩,⟨(R Z1198 u88 88),Z5302,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u44 Z2197 44),(R Z5757 u100 100),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z2997 u126 126),Z6853,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4550,Z7784,(R u65 Z446 65)⟩,⟨Z1426,(R Z5412 u124 124),Z1426,Z1426⟩,⟨(R u109 Z2420 109),Z5980,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3315 u124 124),Z7082,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4796 u124 124),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5526,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3531,Z7266,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R (R Z7569 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5231,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2030,(R (R Z5672 u39 39) u103 103),Z2030,Z2030⟩,⟨Z2841,Z6725,Z2841,Z2841⟩⟩,⟨⟨Z289,Z4346,(R (R (R Z7687 u24 24) u64 64) u88 88),Z289⟩,⟨Z1309,(R Z5337 u124 124),Z1309,Z1309⟩,⟨Z2241,(R Z5782 u100 100),Z2241,Z2241⟩,⟨Z3044,(R Z6883 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z505,(R (R Z4621 u39 39) u103 103),(R Z7836 u64 64),Z505⟩,⟨(R u93 Z1492 93),Z5443,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2506 113),(R Z6026 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,(R (R Z7112 u24 24) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4828 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1762 u100 100),Z5554,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2650,(R (R Z6454 u24 24) u88 88),Z2650,Z2650⟩,⟨Z3613,Z7323,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,Z7599,(R u65 Z127 65)⟩,⟨Z1105,Z5257,Z1105,Z1105⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5699 u124 124),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R Z2888 u88 88),Z6801,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z343,(R Z4410 u124 124),(R (R Z7711 u64 64) u92 92),Z343⟩,⟨(R Z1357 u92 92),Z5366,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R (R Z5820 u39 39) u103 103) u124 124),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u44 Z3068 44),Z6961,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4682 u124 124),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1557 29),(R Z5466 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2523 49),(R (R Z6122 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3418,Z7150,Z3418,Z3418⟩⟩,⟨⟨Z931,Z4852,Z931,Z931⟩,⟨Z1822,(R Z5585 u124 124),Z1822,Z1822⟩,⟨(R u113 Z2708 113),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3649,Z7360,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,Z7371,(R u1 Z5 1)⟩,⟨Z941,(R Z4861 u100 100),Z941,Z941⟩,⟨Z1828,Z5592,Z1828,Z1828⟩,⟨Z2731,(R Z6500 u92 92),Z2731,Z2731⟩⟩,⟨⟨Z141,Z4014,(R Z7611 u64 64),Z141⟩,⟨Z1128,Z5263,Z1128,Z1128⟩,⟨(R Z2082 u100 100),(R (R (R Z5709 u39 39) u100 100) u103 103),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u49 Z2895 49),Z6810,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4434,(R (R Z7731 u64 64) u92 92),(R Z351 u103 103)⟩,⟨Z1368,(R (R (R Z5374 u39 39) u100 100) u103 103),Z1368,Z1368⟩,⟨(R u109 Z2315 109),(R (R Z5827 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6974 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z554,(R Z4700 u124 124),Z554,Z554⟩,⟨(R u29 Z1568 29),Z5476,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2528 49),Z6158,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3430,(R (R Z7176 u24 24) u88 88),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3773,(R (R Z7504 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z984,(R (R Z4882 u39 39) u103 103),Z984,Z984⟩,⟨Z1924,Z5620,Z1924,Z1924⟩,⟨(R Z2782 u126 126),(R Z6566 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z4223 u39 39) u103 103),(R (R Z7649 u24 24) u88 88),(R u76 Z184 76)⟩,⟨(R Z1171 u24 24),(R (R Z5287 u39 39) u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2171,Z5733,Z2171,Z2171⟩,⟨Z2961,(R (R Z6838 u64 64) u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u80 Z388 80),Z4498,Z7760,(R u80 Z388 80)⟩,⟨(R Z1409 u92 92),(R (R Z5396 u39 39) u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z5857 u124 124),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3260,Z7014,Z3260,Z3260⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z4783,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R Z5500 u124 124),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2576 49),(R Z6252 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3496,(R (R Z7232 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R Z7530 u64 64),(R u65 Z63 65)⟩,⟨(R Z1014 u24 24),Z5210,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1965,(R (R Z5655 u39 39) u103 103),Z1965,Z1965⟩,⟨Z2820,Z6664,Z2820,Z2820⟩⟩,⟨⟨(R u14 Z261 14),Z4296,(R (R Z7674 u24 24) u88 88),(R u14 Z261 14)⟩,⟨(R u29 Z1260 29),Z5309,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2230,(R (R (R Z5763 u39 39) u100 100) u103 103),Z2230,Z2230⟩,⟨Z3009,Z6861,Z3009,Z3009⟩⟩,⟨⟨(R u14 Z465 14),(R (R (R Z4560 u39 39) u100 100) u103 103),Z7794,(R u14 Z465 14)⟩,⟨(R u29 Z1474 29),Z5424,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2469,Z5990,Z2469,Z2469⟩,⟨Z3320,Z7089,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4802,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1733,(R (R Z5534 u39 39) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2614 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3560,Z7307,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R (R Z7576 u24 24) u88 88),(R u1 Z100 1)⟩,⟨Z1065,Z5240,Z1065,Z1065⟩,⟨Z2045,(R (R Z5681 u39 39) u103 103),Z2045,Z2045⟩,⟨(R (R Z2865 u24 24) u64 64),Z6743,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4358 u124 124),(R Z7694 u92 92),(R Z297 u78 78)⟩,⟨Z1327,Z5347,Z1327,Z1327⟩,⟨(R u44 Z2248 44),(R (R Z5790 u39 39) u103 103),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3049 u124 124),(R (R Z6920 u24 24) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z529,(R (R Z4631 u39 39) u103 103),(R Z7852 u64 64),Z529⟩,⟨(R u93 Z1497 93),(R Z5451 u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),(R (R Z6054 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,(R Z7119 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z907,(R Z4839 u100 100),Z907,Z907⟩,⟨Z1789,(R (R (R Z5563 u39 39) u103 103) u124 124),Z1789,Z1789⟩,⟨Z2661,(R (R Z6464 u24 24) u88 88),Z2661,Z2661⟩,⟨Z3618,(R (R Z7337 u24 24) u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,Z7395,(R u1 Z12 1)⟩,⟨Z959,(R (R Z4865 u100 100) u124 124),Z959,Z959⟩,⟨(R u44 Z1832 44),(R (R Z5600 u39 39) u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u62 Z2748 62),(R Z6524 u92 92),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z160,Z4030,(R Z7622 u64 64),Z160⟩,⟨Z1140,(R (R (R Z5269 u39 39) u100 100) u103 103),Z1140,Z1140⟩,⟨(R u109 Z2115 109),(R Z5716 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2928 113),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z357,Z4446,Z7738,Z357⟩,⟨Z1376,(R Z5378 u100 100),Z1376,Z1376⟩,⟨(R u109 Z2319 109),(R (R (R Z5832 u39 39) u103 103) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R Z6984 u92 92),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨Z558,(R Z4726 u124 124),Z558,Z558⟩,⟨(R u93 Z1582 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2532 49),(R (R Z6188 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3455,Z7202,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3797,(R (R Z7509 u24 24) u88 88),Z35⟩,⟨Z989,(R Z4895 u124 124),Z989,Z989⟩,⟨Z1940,(R (R Z5627 u39 39) u103 103),Z1940,Z1940⟩,⟨(R Z2786 u126 126),Z6578,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u1 Z200 1),Z4236,(R (R Z7655 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1187,Z5292,Z1187,Z1187⟩,⟨(R Z2183 u108 108),(R Z5744 u124 124),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2970,Z6843,Z2970,Z2970⟩⟩,⟨⟨(R u80 Z397 80),(R Z4513 u100 100),(R Z7768 u64 64),(R u80 Z397 80)⟩,⟨Z1414,(R Z5400 u124 124),Z1414,Z1414⟩,⟨(R u45 Z2386 45),(R Z5867 u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3299,Z7039,Z3299,Z3299⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4787,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5513 u39 39) u103 103),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2586 49),Z6272,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3503,(R Z7240 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3857,(R Z7538 u64 64),(R u65 Z67 65)⟩,⟨Z1025,Z5215,Z1025,Z1025⟩,⟨Z1969,(R Z5660 u124 124),Z1969,Z1969⟩,⟨(R Z2834 u103 103),Z6704,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u14 Z267 14),Z4322,(R (R Z7678 u24 24) u88 88),(R u14 Z267 14)⟩,⟨(R u93 Z1286 93),Z5322,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2234,(R Z5768 u100 100),Z2234,Z2234⟩,⟨Z3018,Z6872,Z3018,Z3018⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4578 u100 100) u124 124),Z7804,(R Z483 u12 12)⟩,⟨(R u93 Z1485 93),(R Z5433 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2477 80),Z6000,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3325,Z7098,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4812,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,(R (R (R Z5543 u39 39) u100 100) u103 103),Z1737,Z1737⟩,⟨Z2626,Z6416,Z2626,Z2626⟩,⟨Z3581,Z7311,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R Z7580 u92 92),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),Z5246,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2049,Z5688,Z2049,Z2049⟩,⟨Z2871,Z6769,Z2871,Z2871⟩⟩,⟨⟨Z308,Z4374,(R Z7699 u92 92),Z308⟩,⟨Z1342,(R (R Z5355 u39 39) u103 103),Z1342,Z1342⟩,⟨(R u44 Z2256 44),(R (R Z5795 u39 39) u103 103),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u44 Z3055 44),Z6946,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z538,Z4650,Z538,Z538⟩,⟨(R u93 Z1528 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),Z6078,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3385,Z7129,Z3385,Z3385⟩⟩,⟨⟨Z922,Z4843,Z922,Z922⟩,⟨(R (R Z1813 u100 100) u103 103),Z5568,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2677 u100 100),(R (R Z6476 u24 24) u88 88),(R Z2677 u100 100),(R Z2677 u100 100)⟩,⟨Z3633,(R Z7344 u92 92),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,Z7492,(R u65 Z21 65)⟩,⟨Z968,Z4872,Z968,Z968⟩,⟨(R u44 Z1836 44),(R Z5608 u100 100),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2763,Z6538,Z2763,Z2763⟩⟩,⟨⟨(R Z165 u12 12),Z4046,(R (R (R Z7637 u24 24) u88 88) u92 92),(R Z165 u12 12)⟩,⟨(R Z1145 u88 88),(R (R Z5274 u100 100) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2128 109),(R Z5722 u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,(R (R Z6823 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z375 u16 16),(R Z4458 u124 124),Z7743,(R Z375 u16 16)⟩,⟨Z1400,Z5383,Z1400,Z1400⟩,⟨(R u109 Z2323 109),Z5839,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6992,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4771,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1592 93),(R (R (R Z5485 u39 39) u103 103) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2552 113),Z6212,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3462,Z7206,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R Z7513 u92 92),(R u1 Z39 1)⟩,⟨Z997,Z5196,Z997,Z997⟩,⟨Z1951,Z5633,Z1951,Z1951⟩,⟨Z2796,(R Z6598 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z232 65),Z4254,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),Z5297,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2187,(R (R (R Z5753 u39 39) u100 100) u103 103),Z2187,Z2187⟩,⟨(R (R Z2994 u124 124) u126 126),Z6848,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4534,Z7773,(R u1 Z414 1)⟩,⟨Z1420,Z5408,Z1420,Z1420⟩,⟨(R u109 Z2409 109),Z5968,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7054,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u80 Z758 80),Z4792,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5523,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),Z6288,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3517,Z7257,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R Z7556 u64 64),(R u65 Z71 65)⟩,⟨(R Z1038 u88 88),(R (R Z5227 u39 39) u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1974,(R Z5667 u100 100),Z1974,Z1974⟩,⟨(R Z2838 u103 103),Z6721,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z283,Z4336,(R (R (R Z7684 u24 24) u64 64) u88 88),Z283⟩,⟨(R u93 Z1299 93),(R (R Z5332 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2238 u108 108),(R (R Z5776 u100 100) u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3041,(R Z6877 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z499 76),Z4604,Z7815,(R u76 Z499 76)⟩,⟨(R u93 Z1489 93),Z5438,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2494 49),Z6016,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3331,(R (R Z7108 u24 24) u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4823 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1759 u100 100),(R Z5550 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2647,Z6444,Z2647,Z2647⟩,⟨Z3591,(R (R Z7320 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3982,Z7591,(R u65 Z118 65)⟩,⟨Z1095,Z5252,Z1095,Z1095⟩,⟨Z2071,(R Z5695 u124 124),Z2071,Z2071⟩,⟨Z2878,(R Z6778 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z329,Z4393,(R Z7706 u92 92),Z329⟩,⟨(R Z1354 u92 92),Z5362,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z5808 u124 124),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u44 Z3062 44),Z6950,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4664 u124 124),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1554 29),(R Z5461 u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),(R Z6100 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3412,Z7139,Z3412,Z3412⟩⟩,⟨⟨Z927,(R Z4849 u100 100),Z927,Z927⟩,⟨Z1819,Z5577,Z1819,Z1819⟩,⟨(R u49 Z2682 49),(R (R Z6484 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3642,(R (R Z7352 u64 64) u92 92),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,Z7499,(R u65 Z25 65)⟩,⟨Z979,(R (R Z4877 u39 39) u103 103),Z979,Z979⟩,⟨(R u109 Z1905 109),(R (R Z5614 u100 100) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2773,Z6552,Z2773,Z2773⟩⟩,⟨⟨(R u76 Z175 76),Z4202,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R u76 Z175 76)⟩,⟨Z1161,(R Z5282 u124 124),Z1161,Z1161⟩,⟨(R u44 Z2151 44),(R (R Z5728 u39 39) u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u62 Z2953 62),(R Z6829 u92 92),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z380,Z4486,(R Z7747 u64 64),Z380⟩,⟨Z1404,(R (R Z5391 u39 39) u103 103),Z1404,Z1404⟩,⟨(R u109 Z2328 109),(R Z5844 u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3245,Z7003,Z3245,Z3245⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4775,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z5490,Z1606,Z1606⟩,⟨(R u113 Z2556 113),Z6244,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3488,Z7218,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,Z7522,(R u1 Z43 1)⟩,⟨Z1004,Z5202,Z1004,Z1004⟩,⟨Z1957,(R Z5647 u124 124),Z1957,Z1957⟩,⟨(R Z2810 u39 39),Z6624,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z247,(R Z4274 u100 100),(R (R Z7664 u24 24) u88 88),Z247⟩,⟨(R Z1199 u88 88),Z5303,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2198 44),(R (R Z5758 u100 100) u124 124),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z6855 u64 64),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4553 u100 100),Z7785,(R u65 Z447 65)⟩,⟨Z1428,(R Z5416 u124 124),Z1428,Z1428⟩,⟨(R u109 Z2421 109),(R (R Z5982 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7083 u24 24) u88 88),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4798,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5527,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),(R Z6360 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3536,Z7269,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R (R Z7570 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z1042,(R Z5232 u124 124),Z1042,Z1042⟩,⟨Z2041,Z5673,Z2041,Z2041⟩,⟨Z2843,Z6726,Z2843,Z2843⟩⟩,⟨⟨Z292,Z4350,(R Z7688 u92 92),Z292⟩,⟨Z1317,Z5340,Z1317,Z1317⟩,⟨(R u44 Z2243 44),(R (R Z5783 u100 100) u124 124),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3045,Z6887,Z3045,Z3045⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4623 u39 39) u103 103),(R Z7839 u64 64),(R Z510 u78 78)⟩,⟨(R u93 Z1493 93),(R Z5444 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),(R Z6028 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,(R (R Z7115 u24 24) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z883,Z4829,Z883,Z883⟩,⟨Z1763,(R (R Z5559 u39 39) u103 103),Z1763,Z1763⟩,⟨Z2651,(R (R Z6456 u24 24) u88 88),Z2651,Z2651⟩,⟨Z3614,Z7326,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,Z7602,(R u65 Z128 65)⟩,⟨Z1114,(R Z5258 u100 100),Z1114,Z1114⟩,⟨(R (R Z2078 u100 100) u103 103),Z5701,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R Z2889 u88 88),Z6803,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z347,Z4418,(R Z7720 u92 92),Z347⟩,⟨Z1358,Z5368,Z1358,Z1358⟩,⟨(R u45 Z2303 45),(R (R Z5822 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u44 Z3072 44),Z6963,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u76 Z547 76),Z4690,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1564 29),(R (R Z5470 u100 100) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),(R (R Z6124 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3422,(R Z7151 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z932,(R Z4856 u124 124),Z932,Z932⟩,⟨(R u44 Z1823 44),(R Z5588 u100 100),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2713 113),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3661,(R Z7361 u64 64),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3689,(R Z7376 u64 64),(R u1 Z9 1)⟩,⟨Z953,(R Z4862 u100 100),Z953,Z953⟩,⟨(R u44 Z1829 44),Z5593,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2734,(R Z6502 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z147,(R (R Z4018 u39 39) u103 103),Z7618,Z147⟩,⟨Z1131,Z5264,Z1131,Z1131⟩,⟨Z2083,(R Z5710 u100 100),Z2083,Z2083⟩,⟨(R u49 Z2913 49),Z6813,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4438 u39 39) u103 103),Z7733,(R Z352 u103 103)⟩,⟨Z1369,(R Z5375 u100 100),Z1369,Z1369⟩,⟨(R u109 Z2316 109),(R (R Z5828 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R Z6980 u24 24) u88 88),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z555,Z4706,Z555,Z555⟩,⟨(R u29 Z1569 29),Z5477,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2529 49),Z6180,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3451,Z7178,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3774,(R (R Z7506 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z985,(R Z4886 u124 124),Z985,Z985⟩,⟨Z1934,(R Z5622 u124 124),Z1934,Z1934⟩,⟨Z2783,(R Z6568 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4224 u39 39) u103 103),(R (R (R Z7651 u24 24) u64 64) u88 88),(R Z190 u100 100)⟩,⟨(R Z1172 u24 24),(R (R Z5288 u39 39) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2179,(R Z5735 u124 124),Z2179,Z2179⟩,⟨Z2962,Z6839,Z2962,Z2962⟩⟩,⟨⟨(R u80 Z390 80),(R Z4501 u124 124),(R Z7762 u64 64),(R u80 Z390 80)⟩,⟨(R Z1410 u92 92),Z5397,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2382,(R Z5861 u124 124),Z2382,Z2382⟩,⟨Z3261,(R Z7015 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z4784,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z5502,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2577 49),Z6256,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3498,(R (R Z7235 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3843,Z7533,(R u65 Z64 65)⟩,⟨(R Z1015 u24 24),Z5211,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1966,Z5656,Z1966,Z1966⟩,⟨Z2822,(R Z6670 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u14 Z262 14),Z4298,(R (R Z7675 u24 24) u88 88),(R u14 Z262 14)⟩,⟨(R u29 Z1261 29),(R Z5311 u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2231,(R (R (R Z5764 u39 39) u100 100) u103 103),Z2231,Z2231⟩,⟨Z3011,(R Z6862 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u14 Z466 14),(R Z4561 u100 100),(R Z7795 u64 64),(R u14 Z466 14)⟩,⟨(R u29 Z1477 29),Z5426,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2470 80),Z5992,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3321,Z7093,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4805 u39 39) u103 103),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1734,Z5537,Z1734,Z1734⟩,⟨(R u113 Z2615 113),(R Z6406 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3566,(R (R Z7308 u24 24) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R (R (R Z7577 u24 24) u64 64) u88 88),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),Z5241,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2046,(R (R Z5682 u39 39) u103 103),Z2046,Z2046⟩,⟨Z2867,(R Z6747 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z298 u78 78),Z4365,(R Z7695 u92 92),(R Z298 u78 78)⟩,⟨(R Z1329 u30 30),(R Z5349 u124 124),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u44 Z2250 44),(R (R Z5791 u39 39) u103 103),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3050 u124 124),Z6922,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z530,(R (R Z4632 u39 39) u103 103),Z530,Z530⟩,⟨(R u93 Z1498 93),Z5453,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2512 113),(R (R Z6056 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3359,(R Z7120 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z908,Z4840,Z908,Z908⟩,⟨(R Z1791 u39 39),(R (R Z5565 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2667,(R (R Z6470 u24 24) u88 88),Z2667,Z2667⟩,⟨Z3619,(R (R Z7341 u24 24) u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R (R Z7489 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z960,(R Z4867 u100 100),Z960,Z960⟩,⟨(R u44 Z1833 44),Z5601,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u62 Z2749 62),(R Z6528 u92 92),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z162 u12 12),Z4032,(R (R (R Z7633 u24 24) u88 88) u92 92),(R Z162 u12 12)⟩,⟨(R Z1142 u88 88),(R Z5270 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z5717 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),(R (R Z6819 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z360,Z4450,Z7739,Z360⟩,⟨Z1380,(R (R Z5379 u100 100) u124 124),Z1380,Z1380⟩,⟨(R u109 Z2320 109),(R (R Z5834 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,(R Z6986 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z564,Z4768,Z564,Z564⟩,⟨(R u93 Z1583 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2549 113),(R Z6190 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3456,(R (R Z7203 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R (R Z7510 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z991,(R Z4898 u124 124),Z991,Z991⟩,⟨Z1943,(R (R Z5628 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2787,Z6580,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z221 65),Z4238,(R (R Z7656 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1190,Z5293,Z1190,Z1190⟩,⟨(R Z2184 u108 108),(R Z5747 u124 124),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2982,Z6845,Z2982,Z2982⟩⟩,⟨⟨(R Z402 u88 88),(R Z4514 u100 100),Z7770,(R Z402 u88 88)⟩,⟨Z1415,Z5403,Z1415,Z1415⟩,⟨(R u45 Z2394 45),(R Z5870 u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3300,Z7040,Z3300,Z3300⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4788,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1659,Z5516,Z1659,Z1659⟩,⟨(R u49 Z2587 49),Z6278,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3505,(R (R Z7247 u64 64) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,Z7552,(R u65 Z68 65)⟩,⟨Z1031,Z5217,Z1031,Z1031⟩,⟨Z1971,Z5662,Z1971,Z1971⟩,⟨Z2835,(R Z6712 u64 64),Z2835,Z2835⟩⟩,⟨⟨Z270,Z4326,(R (R Z7680 u24 24) u88 88),Z270⟩,⟨(R u93 Z1287 93),(R Z5324 u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2235,(R (R Z5771 u100 100) u124 124),Z2235,Z2235⟩,⟨Z3023,(R Z6873 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u76 Z488 76),(R Z4588 u100 100),Z7805,(R u76 Z488 76)⟩,⟨(R u93 Z1486 93),Z5434,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2481 80),Z6006,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3326,Z7101,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4816 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,(R Z5545 u100 100),Z1755,Z1755⟩,⟨Z2628,Z6428,Z2628,Z2628⟩,⟨Z3582,Z7314,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3923,(R Z7582 u92 92),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),Z5247,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2050,Z5689,Z2050,Z2050⟩,⟨Z2872,Z6770,Z2872,Z2872⟩⟩,⟨⟨Z314,Z4378,(R Z7700 u92 92),Z314⟩,⟨Z1350,Z5356,Z1350,Z1350⟩,⟨(R u44 Z2259 44),Z5797,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3056,(R (R Z6947 u24 24) u88 88),Z3056,Z3056⟩⟩,⟨⟨(R u76 Z539 76),Z4654,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1531 93),Z5457,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),Z6080,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3390,Z7131,Z3390,Z3390⟩⟩,⟨⟨Z923,Z4845,Z923,Z923⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5569 u124 124),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z6478 u24 24) u88 88),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,⟨Z3637,(R Z7345 u92 92),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,Z7495,(R u65 Z22 65)⟩,⟨Z969,(R Z4873 u124 124),Z969,Z969⟩,⟨Z1837,(R (R (R Z5609 u39 39) u100 100) u103 103),Z1837,Z1837⟩,⟨Z2764,Z6540,Z2764,Z2764⟩⟩,⟨⟨(R Z166 u12 12),Z4190,(R (R (R Z7639 u24 24) u88 88) u92 92),(R Z166 u12 12)⟩,⟨Z1146,(R Z5276 u100 100),Z1146,Z1146⟩,⟨Z2133,(R (R Z5725 u39 39) u103 103),Z2133,Z2133⟩,⟨Z2946,(R (R Z6825 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4466,Z7744,(R (R Z377 u16 16) u24 24)⟩,⟨Z1401,Z5385,Z1401,Z1401⟩,⟨(R u109 Z2324 109),(R Z5840 u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6993,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4772,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1593 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),Z6216,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3463,Z7209,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R Z7519 u92 92),(R u1 Z40 1)⟩,⟨Z998,Z5197,Z998,Z998⟩,⟨Z1953,(R Z5635 u124 124),Z1953,Z1953⟩,⟨Z2802,(R Z6600 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z233 65),Z4258,(R (R Z7661 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),Z5298,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2188 u108 108),(R Z5754 u100 100),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z2995 u124 124) u126 126),Z6850,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4536,(R Z7775 u64 64),(R u65 Z440 65)⟩,⟨Z1422,(R Z5409 u124 124),Z1422,Z1422⟩,⟨(R u109 Z2411 109),Z5976,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7056 u24 24) u88 88),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z776,Z4794,Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5524 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),Z6350,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3524,Z7259,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z87,Z3873,(R (R (R Z7567 u24 24) u88 88) u92 92),Z87⟩,⟨(R Z1039 u92 92),Z5229,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1975,(R (R Z5669 u100 100) u124 124),Z1975,Z1975⟩,⟨(R Z2839 u103 103),Z6722,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z285,(R (R Z4338 u39 39) u103 103),(R (R Z7685 u24 24) u88 88),Z285⟩,⟨Z1304,Z5333,Z1304,Z1304⟩,⟨(R Z2239 u108 108),(R Z5779 u100 100),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3042,(R Z6880 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z500 76),(R Z4609 u124 124),(R Z7816 u64 64),(R u76 Z500 76)⟩,⟨(R u93 Z1490 93),Z5439,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2496 49),Z6020,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3333,(R (R Z7109 u24 24) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4826,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1760 u100 100),(R (R Z5551 u39 39) u103 103),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2648,(R (R (R Z6450 u24 24) u88 88) u92 92),Z2648,Z2648⟩,⟨Z3595,(R Z7321 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3986,Z7594,(R u65 Z125 65)⟩,⟨Z1101,Z5253,Z1101,Z1101⟩,⟨Z2072,Z5697,Z2072,Z2072⟩,⟨Z2880,(R (R Z6794 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z332,Z4402,(R Z7709 u92 92),Z332⟩,⟨(R Z1355 u92 92),(R Z5363 u100 100),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R Z5818 u39 39) u103 103),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u44 Z3066 44),Z6957,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u76 Z544 76),Z4670,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1555 29),Z5463,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),Z6106,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3413,Z7141,Z3413,Z3413⟩⟩,⟨⟨Z929,Z4850,Z929,Z929⟩,⟨(R u44 Z1820 44),(R Z5578 u124 124),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2687 49),(R (R Z6486 u24 24) u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3644,Z7353,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R (R (R Z7501 u24 24) u88 88) u92 92),(R u65 Z26 65)⟩,⟨Z980,(R (R Z4878 u39 39) u103 103),Z980,Z980⟩,⟨(R u109 Z1906 109),(R Z5616 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2776,Z6556,Z2776,Z2776⟩⟩,⟨⟨(R u76 Z178 76),Z4206,(R (R Z7643 u24 24) u88 88),(R u76 Z178 76)⟩,⟨Z1167,Z5284,Z1167,Z1167⟩,⟨(R u44 Z2152 44),(R (R (R Z5729 u39 39) u103 103) u124 124),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u62 Z2957 62),(R Z6830 u92 92),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u80 Z381 80),Z4490,Z7754,(R u80 Z381 80)⟩,⟨Z1406,(R (R Z5392 u39 39) u103 103),Z1406,Z1406⟩,⟨(R u109 Z2356 109),(R Z5847 u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3246,Z7007,Z3246,Z3246⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4776 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),(R Z5491 u124 124),(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2557 113),(R (R Z6246 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3489,Z7221,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,Z7525,(R u1 Z44 1)⟩,⟨Z1005,Z5203,Z1005,Z1005⟩,⟨Z1961,(R Z5651 u124 124),Z1961,Z1961⟩,⟨Z2815,(R Z6628 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u14 Z249 14),(R Z4276 u100 100),(R (R Z7665 u24 24) u88 88),(R u14 Z249 14)⟩,⟨Z1200,(R Z5304 u124 124),Z1200,Z1200⟩,⟨(R u44 Z2199 44),(R Z5760 u100 100),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2999,Z6857,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z452 65),(R Z4556 u100 100),(R Z7786 u64 64),(R u65 Z452 65)⟩,⟨Z1431,Z5420,Z1431,Z1431⟩,⟨(R u109 Z2424 109),(R (R Z5984 u24 24) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3317,(R Z7084 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z811 80),Z4799,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1712,(R Z5529 u124 124),Z1712,Z1712⟩,⟨(R u113 Z2605 113),Z6364,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3538,(R Z7271 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R (R Z7572 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),Z5234,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2042,Z5675,Z2042,Z2042⟩,⟨Z2846,(R Z6730 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R Z294 u78 78),Z4352,(R Z7689 u92 92),(R Z294 u78 78)⟩,⟨Z1321,(R Z5342 u100 100),Z1321,Z1321⟩,⟨(R u44 Z2244 44),(R Z5785 u100 100),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3046 u124 124),(R (R Z6889 u24 24) u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z512,(R (R Z4626 u39 39) u103 103),Z7840,Z512⟩,⟨(R u93 Z1494 93),Z5445,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),Z6036,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3341,(R (R Z7116 u24 24) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z894,(R (R Z4830 u39 39) u103 103),Z894,Z894⟩,⟨Z1765,(R (R Z5560 u39 39) u103 103),Z1765,Z1765⟩,⟨Z2652,(R (R Z6458 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3615,(R (R (R Z7332 u24 24) u88 88) u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4006,(R Z7604 u64 64),(R u65 Z129 65)⟩,⟨(R (R Z1116 u24 24) u30 30),Z5259,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5702 u124 124),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R Z2890 u88 88),(R Z6805 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z348 u103 103),Z4422,(R Z7721 u92 92),(R Z348 u103 103)⟩,⟨(R Z1359 u92 92),Z5369,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R Z5823 u39 39) u103 103),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨(R Z3074 u64 64),(R (R (R Z6971 u24 24) u88 88) u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u76 Z548 76),Z4694,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1565 29),(R Z5472 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),(R Z6126 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3424,(R Z7162 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z933,Z4858,Z933,Z933⟩,⟨Z1825,Z5589,Z1825,Z1825⟩,⟨(R u113 Z2714 113),(R Z6494 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3665,Z7364,Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34145 ok34145)
