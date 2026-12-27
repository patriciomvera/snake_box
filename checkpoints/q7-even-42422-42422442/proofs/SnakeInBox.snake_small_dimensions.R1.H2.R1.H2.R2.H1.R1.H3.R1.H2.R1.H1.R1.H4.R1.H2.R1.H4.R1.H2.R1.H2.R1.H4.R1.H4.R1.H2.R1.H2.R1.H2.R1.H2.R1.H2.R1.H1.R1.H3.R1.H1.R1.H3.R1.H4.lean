import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s26036 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774708755769425936) (lf 57349) (lf 57349)) (node (lf 95119098552453) (lf 810733699934355484) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736550504451858498) (lf 1130534363923857512) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 68727060930637)) (node (node (lf 40133315338245) (lf 1080956280485314600) (lf 40133315338245) (lf 40133315338245)) (node (lf 11611234443) (lf 9297969756748374245422) (lf 11611234443) (lf 11611234443)) (node (lf 16040681615) (lf 1153022669206519822) (lf 16040681615) (lf 16040681615)) (lf 16980549875)) (node (node (lf 9731956871) (lf 131952334995532) (lf 9731956871) (lf 9731956871)) (node (lf 16308936883) (lf 1130537656016338952) (lf 16308936883) (lf 16308936883)) (node (lf 14564384921) (lf 15838576720) (lf 14564384921) (lf 14564384921)) (lf 3178761)) (node (node (lf 14429659287) (lf 8265042144118633463824) (lf 14429659287) (lf 14429659287)) (node (lf 1548467) (lf 2056438) (lf 1548467) (lf 1548467)) (node (lf 7852597349) (lf 140751984590928) (lf 7852597349) (lf 7852597349)) (lf 3342663))) (node (node (node (lf 1335443) (lf 774708756306296856) (lf 1335443) (lf 1335443)) (node (lf 783718705347707014) (lf 7379472340983537303592) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 57729259987013) (lf 7305586267904576503816) (lf 57729259987013) (lf 57729259987013)) (lf 1080994218402152620)) (node (node (lf 92919001391241) (lf 1135001675037114412) (lf 92919001391241) (lf 92919001391241)) (node (lf 846771849111306380) (lf 8265006135112823734324) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396716473473078755400) (lf 1107986673469685782) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 7852466233)) (node (node (lf 5435957263) (lf 5756068777307456864272) (lf 5435957263) (lf 5435957263)) (node (lf 134702322573461) (lf 1130537656284774412) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056395) (lf 16510779508) (lf 2056395) (lf 2056395)) (lf 3424537)) (node (node (lf 10330573028832560971784) (lf 7379454317788934766616) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094074909) (lf 1130522264866586662) (lf 4094074909) (lf 4094074909)) (lf 16443547845) (lf 3490145))) (node (node (node (lf 10000343173) (lf 1080953530968047640) (lf 10000343173) (lf 10000343173)) (node (lf 3825541157) (lf 8855337967672552390696) (lf 3825541157) (lf 3825541157)) (node (lf 57729796874249) (lf 9002758780282980319240) (lf 57729796874249) (lf 57729796874249)) (lf 62129856946281)) (node (node (lf 13624270987) (lf 98961147322420) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 9298059838636526469184) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443285653) (lf 129753513033766) (lf 16443285653) (lf 16443285653)) (lf 141304224653533)) (node (node (lf 14161207443) (lf 8855139796094808195088) (lf 14161207443) (lf 14161207443)) (node (lf 170428060712982) (lf 1130493676355878932) (lf 170428060712982) (lf 170428060712982)) (node (lf 794719) (lf 1107986674543427622) (lf 794719) (lf 794719)) (lf 3309863)) (node (node (lf 1286173) (lf 8264952076524132401176) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 140754334187576) (lf 1581247) (lf 1581247)) (lf 16040911015) (lf 3244399))) (node (node (node (lf 4764852231) (lf 1008895937198424092) (lf 4764852231) (lf 4764852231)) (node (lf 101716168319113) (lf 8264952087519248678956) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044953874296258696) (lf 118756651761676) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 140753663541484)) (node (node (lf 86321394720901) (lf 1080969474624847936) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362444841) (lf 8855446079352376918102) (lf 4362444841) (lf 4362444841)) (node (lf 135804116066455) (lf 13153992772) (lf 135804116066455) (lf 135804116066455)) (lf 141304157438144)) (node (node (lf 99516071190661) (lf 6641611572038928285712) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543145) (lf 1130534358420930582) (lf 4362543145) (lf 4362543145)) (node (lf 1892581) (lf 8560181070686570725444) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 1335331) (lf 9298167903037351002136) (lf 1335331) (lf 1335331)) (node (lf 680003) (lf 1130537660177088582) (lf 680003) (lf 680003)) (lf 132506789159081) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864770297789153296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 8265006121918684200988) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430052551) (lf 1130534364192292972) (lf 14430052551) (lf 14430052551)) (lf 68726792233005)) (node (node (lf 79791760533807327459983364) (lf 864785697394393132) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 8265006131814288850990) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15973564558) (lf 101165002326036) (lf 15973564558) (lf 15973564558)) (lf 139104664461493)) (node (node (lf 11745239183) (lf 138551552344140) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579221) (lf 1130484879725854732) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101272217) (lf 127557845188696) (lf 15101272217) (lf 15101272217)) (lf 3326217)) (node (node (lf 963853893275631750) (lf 1080943082922934288) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564843) (lf 1130511269615927332) (lf 1564843) (lf 1564843)) (lf 7315693637) (lf 3178833))) (node (node (node (lf 872488965) (lf 864780748853870616) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 7379481348182792060968) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 107761266884616) (lf 44535120453641) (lf 44535120453641)) (lf 1957999)) (node (node (lf 6198790635083801870468) (lf 95668450983982) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8707709974640019669132) (lf 8265042163909842763828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12470512451469747699730) (lf 108862657576996) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 206715166064696)) (node (node (lf 5435957257) (lf 6641512492847125954576) (lf 5435957257) (lf 5435957257)) (node (lf 134702859460757) (lf 1130494775464869902) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389402717) (lf 8560036937906308562980) (lf 8389402717) (lf 8389402717)) (lf 3473693)) (node (node (lf 119307280507017) (lf 7084324427007554584600) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107741) (lf 1130537658029604902) (lf 8389107741) (lf 8389107741)) (lf 7449944167) (lf 3260771))) (node (node (node (lf 11074117765) (lf 774708756574732316) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999397) (lf 8265105207707556298792) (lf 57728185999397) (lf 57728185999397)) (node (lf 110514274869385) (lf 7969876220142187741192) (lf 110514274869385) (lf 110514274869385)) (lf 7584211049)) (node (node (lf 15944059559947) (lf 1008905283517022260) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071961176664260750) (lf 8265105220901695832128) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098997070428668052) (lf 17181229094) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 9335178535360133824700)) (node (node (lf 29139004465171) (lf 7379454313390888255504) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825639449) (lf 1130512368053829652) (lf 3825639449) (lf 3825639449)) (node (lf 1585320401457348696) (lf 1108013062822887462) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211569)) (node (node (lf 85837127663780156267462668) (lf 8265006119719660945432) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 141300197744825) (lf 1130522266879852612) (lf 141300197744825) (lf 141300197744825)) (lf 9076870068535266164902) (lf 3482023))) (node (node (node (lf 9597689991) (lf 1080971123422527516) (lf 9597689991) (lf 9597689991)) (node (lf 828755251310133384) (lf 900814488574951468) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15772246155) (lf 9002749775282748817420) (lf 15772246155) (lf 15772246155)) (lf 16577896691)) (node (node (lf 6346382602072256233604) (lf 963880284506996808) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583670289) (lf 1130484879457419272) (lf 7583670289) (lf 7583670289)) (node (lf 1108004270018969750) (lf 130855037943876) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3162371)) (node (node (lf 10537312389) (lf 8264925050528321617936) (lf 10537312389) (lf 10537312389)) (node (lf 106115288703129) (lf 16845684774) (lf 106115288703129) (lf 106115288703129)) (node (lf 1876131) (lf 135253084209220) (lf 1876131) (lf 1876131)) (lf 3506497)) (node (node (lf 1351843) (lf 7084324429206577840156) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 138004279394384) (lf 1728707) (lf 1728707)) (lf 1080992019110232232) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 963877532305375248) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1080949679992700956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497927) (lf 138005220016238) (lf 118210990497927) (lf 118210990497927)) (lf 139104396091627)) (node (node (lf 79791760605869320014209028) (lf 107213927055404) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 3020201997) (lf 1008901980485681198) (lf 3020201997) (lf 3020201997)) (node (lf 62127843418185) (lf 16509992980) (lf 62127843418185) (lf 62127843418185)) (lf 135805928259798)) (node (node (lf 1171591) (lf 1135024762163740739) (lf 1171591) (lf 1171591)) (node (lf 64325255864341) (lf 1130504670935449612) (lf 64325255864341) (lf 64325255864341)) (node (lf 778315) (lf 17181638744) (lf 778315) (lf 778315)) (lf 3162383)) (node (node (lf 31337759301641) (lf 6420169582758764707864) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056363) (lf 1130533259848810532) (lf 2056363) (lf 2056363)) (lf 6778560549) (lf 3424599))) (node (node (node (lf 1409392645) (lf 89620398833688) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 7084360464600666636328) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852101) (lf 127552476479496) (lf 48933703852101) (lf 48933703852101)) (lf 16175194347)) (node (node (lf 7379454317793767399558) (lf 1008913530592428078) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7449468971) (lf 8265105214304626065460) (lf 7449468971) (lf 7449468971)) (node (lf 16309215443) (lf 134151425392676) (lf 16309215443) (lf 16309215443)) (lf 2056427)) (node (node (lf 79724123619464) (lf 7895891089861657165840) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 137998239399950) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389369885) (lf 1153012775078117412) (lf 8389369885) (lf 8389369885)) (lf 3195173)) (node (node (lf 119309428007061) (lf 9297933715856727310360) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980123837) (lf 1130512370469748792) (lf 16980123837) (lf 16980123837)) (lf 7449927719) (lf 3211625))) (node (node (node (lf 13221798021) (lf 900809546141335580) (lf 13221798021) (lf 13221798021)) (node (lf 7046766601) (lf 7084333445201925619756) (lf 7046766601) (lf 7046766601)) (node (lf 128107668906181) (lf 140746615816200) (lf 128107668906181) (lf 128107668906181)) (lf 7584194641)) (node (node (lf 42333143965709) (lf 1135006073083625524) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154485265) (lf 1080973869248512072) (lf 3154485265) (lf 3154485265)) (node (lf 48934106488855) (lf 118759604551736) (lf 48934106488855) (lf 48934106488855)) (lf 25636487262)) (node (node (lf 86321931657363) (lf 6420241635954756255760) (lf 86321931657363) (lf 86321931657363)) (node (lf 532537) (lf 1130533258775068692) (lf 532537) (lf 532537)) (node (lf 141302345474265) (lf 1153030368606601272) (lf 141302345474265) (lf 141302345474265)) (lf 3424565)) (node (node (lf 120958896808076) (lf 8855337958876459368472) (lf 120958896808076) (lf 120958896808076)) (node (lf 1153027620231151800) (lf 1130537660042870852) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7047028777) (lf 3424633))) (node (node (node (lf 10134610055) (lf 810740302842593320) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962468488) (lf 1080958476085723180) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535388872717) (lf 129751902421006) (lf 44535388872717) (lf 44535388872717)) (lf 16309182643)) (node (node (lf 774704907278172292) (lf 1135017068199903304) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583834129) (lf 1130504670667014152) (lf 7583834129) (lf 7583834129)) (node (lf 5973401673) (lf 118760544075846) (lf 5973401673) (lf 5973401673)) (lf 3260675)) (node (node (lf 1237015) (lf 7379508356586416799760) (lf 1237015) (lf 1237015)) (node (lf 105565532881048) (lf 16845946950) (lf 105565532881048) (lf 105565532881048)) (node (lf 1892515) (lf 8781623064364780814404) (lf 1892515) (lf 1892515)) (lf 3195205)) (node (node (lf 1351717) (lf 8855211860285916020764) (lf 1351717) (lf 1351717)) (node (lf 11953832472922519257092) (lf 16846340176) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16040960235) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 1134996725959720976) (lf 1597575) (lf 1597575)) (node (lf 3154436103) (lf 9298167905236374257692) (lf 3154436103) (lf 3154436103)) (node (lf 8486466154191170060422) (lf 76974940848136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 139104396091565)) (node (node (lf 110510650499205) (lf 1008900885470511148) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125925) (lf 9298167915131978907694) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843418129) (lf 9002839851673342902292) (lf 62127843418129) (lf 62127843418129)) (lf 16577773782)) (node (node (lf 1140973581) (lf 1135030262339436640) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593222676) (lf 1130522263121756172) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1810635) (lf 16510713964) (lf 1810635) (lf 1810635)) (lf 3195157)) (node (node (lf 48932092846089) (lf 8264843990133075312664) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575917) (lf 1130504672680280102) (lf 4362575917) (lf 4362575917)) (lf 15638241445) (lf 3318163))) (node (node (node (lf 4630683653) (lf 963877532842246168) (lf 4630683653) (lf 4630683653)) (node (lf 7046766631) (lf 8265006128515753967656) (lf 7046766631) (lf 7046766631)) (node (lf 48933166948361) (lf 9002749773083725561864) (lf 48933166948361) (lf 48933166948361)) (lf 16040943791)) (node (node (lf 80396297311661228071944203) (lf 864790088998453300) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 61026049810471) (lf 9298239976024551850036) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832836805) (lf 107763280150566) (lf 14832836805) (lf 14832836805)) (lf 1711436585662906428)) (node (node (lf 1543675923) (lf 6420169578360718196752) (lf 1543675923) (lf 1543675923)) (node (lf 3825524759) (lf 138005219229710) (lf 3825524759) (lf 3825524759)) (node (lf 2072797) (lf 9003056033251550101540) (lf 2072797) (lf 2072797)) (lf 3162407)) (node (node (lf 972878684850667668) (lf 8264925054926368129048) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12684992669) (lf 1130533261190987832) (lf 12684992669) (lf 12684992669)) (lf 15638257863) (lf 3195245))) (node (node (node (lf 1543577607) (lf 85767007789084) (lf 1543577607) (lf 1543577607)) (node (lf 128104447402149) (lf 8855220876281263800364) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874296258756) (lf 90169349013516) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 141303419363561)) (node (node (lf 81000834017446539126980612) (lf 107215269232704) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583686697) (lf 1080981565829988428) (lf 7583686697) (lf 7583686697)) (node (lf 135804250415303) (lf 134152767569976) (lf 135804250415303) (lf 135804250415303)) (lf 141304224555201)) (node (node (lf 10537312403) (lf 774698305845559312) (lf 10537312403) (lf 10537312403)) (node (lf 35737953542169) (lf 1130511268676403222) (lf 35737953542169) (lf 35737953542169)) (node (lf 17181712600) (lf 1153055657374416952) (lf 17181712600) (lf 17181712600)) (lf 3424567)) (node (node (lf 1228942) (lf 1134990677303197720) (lf 1228942) (lf 1228942)) (node (lf 1597507) (lf 1130522267014070342) (lf 1597507) (lf 1597507)) (lf 128108608430249) (lf 3375485))) (node (node (node (lf 13355901063) (lf 107213658619944) (lf 13355901063) (lf 13355901063)) (node (lf 3154468875) (lf 9298167914032467279916) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939109294114947084) (lf 747675608838094862) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7852679221)) (node (node (lf 1215997189231337478) (lf 117660831105100) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 1466419) (lf 1130522262853320712) (lf 1466419) (lf 1466419)) (node (lf 6510288921) (lf 16510402630) (lf 6510288921) (lf 6510288921)) (lf 3424517)) (node (node (lf 5838675991) (lf 864770298393133072) (lf 5838675991) (lf 5838675991)) (node (lf 417835) (lf 16846225512) (lf 417835) (lf 417835)) (node (lf 1990819) (lf 1153040265150922822) (lf 1990819) (lf 1990819)) (lf 3162439)) (node (node (lf 88255274378863047984037892) (lf 8264925057125391384604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490495621) (lf 1130534362850115672) (lf 13490495621) (lf 13490495621)) (lf 16040943787) (lf 734170311808974864))))) (node (node (node (node (node (lf 90117) (lf 783715955024183312) (lf 90117) (lf 90117)) (node (lf 125905692598437) (lf 8264952078723155656732) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027664485213765386246) (lf 1130537662458789992) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 68727060930605)) (node (node (lf 22541666230281) (lf 1134999476013858856) (lf 22541666230281) (lf 22541666230281)) (node (lf 15772000427) (lf 7379562416274619760686) (lf 15772000427) (lf 15772000427)) (node (lf 16040648847) (lf 135249460330510) (lf 16040648847) (lf 16040648847)) (lf 139104664576181)) (node (node (lf 9731956871) (lf 131954482479180) (lf 9731956871) (lf 9731956871)) (node (lf 16308920467) (lf 138005219180552) (lf 16308920467) (lf 16308920467)) (node (lf 123709622509769) (lf 15972810832) (lf 123709622509769) (lf 123709622509769)) (lf 3211529)) (node (node (lf 118207768879239) (lf 8855337954478412857360) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548459) (lf 2097403) (lf 1548459) (lf 1548459)) (node (lf 7047258181) (lf 140753863868496) (lf 7047258181) (lf 7047258181)) (lf 3391821))) (node (node (node (lf 1597587) (lf 774702703288090648) (lf 1597587) (lf 1597587)) (node (lf 1035923583082487970) (lf 774711499985092648) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 40136939708425) (lf 90169080578056) (lf 40136939708425) (lf 40136939708425)) (lf 1135039063399415980)) (node (node (lf 110511187435657) (lf 810743601377476654) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062952877763674276) (lf 8855301945472603127860) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12396716465226405969936) (lf 91270471270436) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 7047159865)) (node (node (lf 1140957193) (lf 6198790635077291409424) (lf 1140957193) (lf 1140957193)) (node (lf 101716973625493) (lf 138005219213324) (lf 101716973625493) (lf 101716973625493)) (node (lf 137453719142602) (lf 17181868148) (lf 137453719142602) (lf 137453719142602)) (lf 3375389)) (node (node (lf 84122774184073) (lf 8264898033328603856920) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107765) (lf 1130531060959739942) (lf 8389107765) (lf 8389107765)) (lf 16443547813) (lf 3514795))) (node (node (node (lf 11074084997) (lf 1134996726496591896) (lf 11074084997) (lf 11074084997)) (node (lf 2751766537) (lf 9298059825442386935848) (lf 2751766537) (lf 2751766537)) (node (lf 57730333745161) (lf 1107976776925364232) (lf 57730333745161) (lf 57730333745161)) (lf 62129856946257)) (node (node (lf 13624500363) (lf 107214463926324) (lf 13624500363) (lf 13624500363)) (node (lf 855780147877691534) (lf 1008911876090331200) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098999269854691524) (lf 130853024677926) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 9445872513900345131196)) (node (node (lf 945853788350218387) (lf 6346436645261274316816) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1515577) (lf 1130494775867523092) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 1153022670817132582) (lf 778327) (lf 778327)) (lf 3326247)) (node (node (lf 10478020865789331144716) (lf 8855247886883911794712) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564847) (lf 1130512371275055172) (lf 1564847) (lf 1564847)) (lf 16577781959) (lf 3285391))) (node (node (node (lf 2617434119) (lf 1008892084880957468) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160357) (lf 8855247897879028072492) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044953874296242312) (lf 129751768203276) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 140753663541480)) (node (node (lf 95117487743109) (lf 1135012670153392192) (lf 95117487743109) (lf 95117487743109)) (node (lf 3020234769) (lf 9298167937122211463254) (lf 3020234769) (lf 3020234769)) (node (lf 1108004270019068102) (lf 118760409858116) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1157563658807279808)) (node (node (lf 10268876933) (lf 7084333429808762830864) (lf 10268876933) (lf 10268876933)) (node (lf 4362543129) (lf 1130537656955863062) (lf 4362543129) (lf 4362543129)) (node (lf 1925349) (lf 1153030369411907652) (lf 1925349) (lf 1925349)) (lf 3375425)) (node (node (lf 303139) (lf 9298239960631389061144) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 138005219688518) (lf 1614019) (lf 1614019)) (lf 1080992019110461640) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 900827137522073616) (lf 1106053) (lf 1106053)) (node (lf 6641602578041397330052) (lf 900805692481929244) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503794375) (lf 1130537662727225452) (lf 15503794375) (lf 15503794375)) (lf 110016824881924623630630988)) (node (node (lf 79791760605864921497911300) (lf 900814494413422636) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 8855301942174068244526) (lf 1417261) (lf 1417261)) (node (lf 15973531790) (lf 129752305074196) (lf 15973531790) (lf 15973531790)) (lf 16980549813)) (node (node (lf 1171595) (lf 1008923970718318659) (lf 1171595) (lf 1171595)) (node (lf 64325255864371) (lf 16845471756) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564270233) (lf 130856380121176) (lf 14564270233) (lf 14564270233)) (lf 3457291)) (node (node (lf 1253401) (lf 1134986279256686608) (lf 1253401) (lf 1253401)) (node (lf 2056383) (lf 1130512369127571492) (lf 2056383) (lf 2056383)) (lf 7315693605) (lf 3211601))) (node (node (node (lf 1409359877) (lf 864774695835664408) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 783718699239850024) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 108860778528776) (lf 57730333745223) (lf 57730333745223)) (lf 7584210991)) (node (node (lf 7379382255801213173892) (lf 107214061273134) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062952877763625100) (lf 8855337974269622157364) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761491) (lf 11006509092) (lf 1761491) (lf 1761491)) (lf 1693417238545760312)) (node (node (lf 79724190736521) (lf 7084234350616960499728) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322458773) (lf 1130504671069667342) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321693) (lf 8781397866791225835556) (lf 6510321693) (lf 6510321693)) (lf 3490077)) (node (node (lf 119309428007063) (lf 774702703892070424) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559221) (lf 138005219426342) (lf 12953559221) (lf 12953559221)) (lf 7047274567) (lf 3309923))) (node (node (node (lf 13221601413) (lf 783715955829489692) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 8855446054063609479208) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906183) (lf 891787498379329544) (lf 128107668906183) (lf 128107668906183)) (lf 7584211025)) (node (node (lf 42333143932939) (lf 1008905279020490804) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071961176664227982) (lf 9298122889031309770816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269451923604) (lf 107764488110136) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 25636487262)) (node (node (lf 15944596496389) (lf 756683907336044560) (lf 15944596496389) (lf 15944596496389)) (node (lf 466997) (lf 137998642053140) (lf 466997) (lf 466997)) (node (lf 1585320401457348688) (lf 1153049059096592422) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244337)) (node (node (lf 103364630315148) (lf 8855301930079440338968) (lf 103364630315148) (lf 103364630315148)) (node (lf 141300197728441) (lf 1130531062973005892) (lf 141300197728441) (lf 141300197728441)) (lf 1908841) (lf 3252619))) (node (node (node (lf 10134560903) (lf 1134996726765027356) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468516) (lf 8265042159511796252716) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551710733) (lf 9002893890470824935436) (lf 59928551710733) (lf 59928551710733)) (lf 16443662515)) (node (node (lf 702640716170477700) (lf 1008916274136809539) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362412049) (lf 16845438984) (lf 4362412049) (lf 4362412049)) (node (lf 1108003719927611542) (lf 16510386244) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3187075)) (node (node (lf 12147990677) (lf 8855220860888101011472) (lf 12147990677) (lf 12147990677)) (node (lf 101716973658265) (lf 16845832248) (lf 101716973658265) (lf 101716973658265)) (node (lf 1925351) (lf 140750642348100) (lf 1925351) (lf 1925351)) (lf 3522881)) (node (node (lf 1368227) (lf 774704902915325980) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 138004547862608) (lf 1613893) (lf 1613893)) (lf 1080992018976014504) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 1008885487811190800) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1134992876326453276) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 138005220065396) (lf 15503909063) (lf 15503909063)) (lf 132507057873069)) (node (node (lf 110511187370119) (lf 963864889196724268) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315234853) (lf 1080959575597350958) (lf 7315234853) (lf 7315234853)) (node (lf 44535388905489) (lf 17181081620) (lf 44535388905489) (lf 44535388905489)) (lf 16577872102)) (node (node (lf 1433743) (lf 1080987066810892384) (lf 1433743) (lf 1433743)) (node (lf 64324987297813) (lf 1130511268005314572) (lf 64324987297813) (lf 64324987297813)) (node (lf 778267) (lf 16510681192) (lf 778267) (lf 778267)) (lf 3211535)) (node (node (lf 48929945346057) (lf 7084252369413516525592) (lf 48929945346057) (lf 48929945346057)) (node (lf 1126004373065187498) (lf 1130534359360454692) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 15906709733) (lf 3490135))) (node (node (node (lf 2483134469) (lf 83567984533528) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 7379508369780556333096) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 134149546344456) (lf 57729796874309) (lf 57729796874309)) (lf 16175194343)) (node (node (lf 7379454317793767399556) (lf 1080959579020197934) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3154436111) (lf 8855401024664405458996) (lf 3154436111) (lf 3154436111)) (node (lf 14430134419) (lf 16510124068) (lf 14430134419) (lf 14430134419)) (lf 2072701)) (node (node (lf 9731948684) (lf 8264825971336519286800) (lf 9731948684) (lf 9731948684)) (node (lf 9002839869819446395028) (lf 1130531059349127182) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843421) (lf 8560118002699601379364) (lf 1843421) (lf 1843421)) (lf 3227941)) (node (node (lf 119309428007049) (lf 7084333434206809341976) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058221) (lf 138001057972280) (lf 12685058221) (lf 12685058221)) (lf 6912794663) (lf 3228009))) (node (node (node (lf 7231862348606289805445) (lf 900805692213452828) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728185999369) (lf 7379481350381815316524) (lf 57728185999369) (lf 57728185999369)) (node (lf 119310502109321) (lf 1153040260990173192) (lf 119310502109321) (lf 119310502109321)) (lf 7584161873)) (node (node (lf 42334217707533) (lf 900825489529700416) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583686701) (lf 1135017065582264392) (lf 7583686701) (lf 7583686701)) (node (lf 12617996333166656897094) (lf 127555697705016) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 25636487262)) (node (node (lf 99516071190675) (lf 6641602564839673528336) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825541145) (lf 1130534358286712852) (lf 3825541145) (lf 3825541145)) (node (lf 15101296856) (lf 135252278902840) (lf 15101296856) (lf 15101296856)) (lf 3506485)) (node (node (lf 990895282651824268) (lf 9298059816646293913624) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 140750441922748) (lf 138005219672132) (lf 140750441922748) (lf 140750441922748)) (lf 108807456308923179341512744) (lf 3449251))) (node (node (node (lf 11208351879) (lf 864783498371137576) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962452104) (lf 1135001672419475500) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928820162573) (lf 130851414065166) (lf 59928820162573) (lf 59928820162573)) (lf 9224480056519836713138)) (node (node (lf 774704907479523460) (lf 1135017070347386952) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11216124825265393434640) (lf 1130511267736879112) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 5973401625) (lf 127556637229126) (lf 5973401625) (lf 5973401625)) (lf 3293443)) (node (node (lf 1677910035) (lf 8264952072126085890064) (lf 1677910035) (lf 1677910035)) (node (lf 101716906541208) (lf 655387) (lf 101716906541208) (lf 101716906541208)) (node (lf 1925315) (lf 1153040265016705092) (lf 1925315) (lf 1925315)) (lf 3227973)) (node (node (lf 29140078370853) (lf 9297933718055750565916) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 17181925456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906726091) (lf 105564055560256)))) (node (node (node (node (lf 1204363) (lf 1135014318145765392) (lf 1204363) (lf 1204363)) (node (lf 6912598055) (lf 6420241649148895789096) (lf 6912598055) (lf 6912598055)) (node (lf 1646665) (lf 78074452492296) (lf 1646665) (lf 1646665)) (lf 139104127590573)) (node (node (lf 92919001325701) (lf 1008900880973979692) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739125901) (lf 7379562419573154644020) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192777) (lf 1153055654958497812) (lf 62128917192777) (lf 62128917192777)) (lf 135805928259798)) (node (node (lf 44531361898509) (lf 1135030259721961539) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973740197) (lf 1130531059214909452) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056413) (lf 17181802604) (lf 2056413) (lf 2056413)) (lf 3277077)) (node (node (lf 10330428896601853558792) (lf 8855139800492854706200) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362575901) (lf 1130511269750145062) (lf 4362575901) (lf 4362575901)) (lf 16443613413) (lf 3375457))) (node (node (node (lf 4630814725) (lf 1008895936929988632) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 900812289551695912) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 1153011673687425032) (lf 57729259970569) (lf 57729259970569)) (lf 16040911023)) (node (node (lf 9597722763) (lf 900818892459933748) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 900825483691229248) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443449541) (lf 11140726822) (lf 16443449541) (lf 16443449541)) (lf 1711436585126035516)) (node (node (lf 5570207763) (lf 7379400270195359711248) (lf 5570207763) (lf 5570207763)) (node (lf 1396146674166186006) (lf 140754333843470) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 1810589) (lf 1108013062688669732) (lf 1810589) (lf 1810589)) (lf 3211559)) (node (node (lf 972878684850651272) (lf 8855220865286147522584) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 16980091053) (lf 1130534360702631992) (lf 16980091053) (lf 16980091053)) (lf 15638257831) (lf 3244397))) (node (node (node (lf 2617319431) (lf 107212853313564) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335497) (lf 9297942734051098345516) (lf 101716168335497) (lf 101716168335497)) (node (lf 972888033719779464) (lf 91268860657676) (lf 972888033719779464) (lf 972888033719779464)) (lf 141303419347177)) (node (node (lf 86321394720907) (lf 1008911880586788928) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362461201) (lf 1080987063388209228) (lf 4362461201) (lf 4362461201)) (node (lf 119311441649815) (lf 16510287928) (lf 119311441649815) (lf 119311441649815)) (lf 141303419248833)) (node (node (lf 12147925139) (lf 8264916043329066860560) (lf 12147925139) (lf 12147925139)) (node (lf 4362543157) (lf 1130512368188047382) (lf 4362543157) (lf 4362543157)) (node (lf 843877) (lf 140753998643256) (lf 843877) (lf 843877)) (lf 3359035)) (node (node (lf 1556630) (lf 8265105198911463276568) (lf 1556630) (lf 1556630)) (node (lf 565315) (lf 1130531063107223622) (lf 565315) (lf 565315)) (lf 132506789388489) (lf 3391869))) (node (node (node (lf 13356032135) (lf 1008898686447255592) (lf 13356032135) (lf 13356032135)) (node (lf 7181033515) (lf 7084360467899201519662) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939107644646129676) (lf 1153012773601722382) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8389566565)) (node (node (lf 9731956875) (lf 123156241842252) (lf 9731956875) (lf 9731956875)) (node (lf 434227) (lf 1130531058946473992) (lf 434227) (lf 434227)) (node (lf 5973286937) (lf 17181491270) (lf 5973286937) (lf 5973286937)) (lf 3449251)) (node (node (lf 10268893331) (lf 8265006115321614434320) (lf 10268893331) (lf 10268893331)) (node (lf 417819) (lf 16846258284) (lf 417819) (lf 417819)) (node (lf 8929278100447367282850) (lf 1044953867785797712) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211591)) (node (node (lf 88255274414891845003001860) (lf 8855220867485170778140) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907571875973) (lf 1130537661385048152) (lf 125907571875973) (lf 125907571875973)) (lf 9224444023324234301610) (lf 684626312694005776))))) (node (node (node (node (node (lf 90119) (lf 810737552788455440) (lf 90119) (lf 90119)) (node (lf 99517145063557) (lf 8855247889082935050268) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736542807803314182) (lf 138005219967080) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 62129722466349)) (node (node (lf 40133852274697) (lf 783720904101576748) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452171) (lf 864786791067549742) (lf 11745452171) (lf 11745452171)) (node (lf 15973564614) (lf 90169885884436) (lf 15973564614) (lf 15973564614)) (lf 16443662517)) (node (node (lf 11745239183) (lf 138549404860492) (lf 11745239183) (lf 11745239183)) (node (lf 1089970077883973778) (lf 140754333794312) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 119311441666201) (lf 2015312) (lf 119311441666201) (lf 119311441666201)) (lf 3227913)) (node (node (lf 14429642899) (lf 9298059812248247402512) (lf 14429642899) (lf 14429642899)) (node (lf 2056381) (lf 1130494776941264932) (lf 2056381) (lf 2056381)) (node (lf 7047258149) (lf 140753998905432) (lf 7047258149) (lf 7047258149)) (lf 3457357))) (node (node (node (lf 7158066364012550996100) (lf 783715955561054232) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 8264916056523206393896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852103) (lf 91268592222216) (lf 48933703852103) (lf 48933703852103)) (lf 1135037413930598572)) (node (node (lf 110512261177481) (lf 864786796906020910) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062944631225090188) (lf 9298023803242437673012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716473473078722576) (lf 101166076067876) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 206715971502136)) (node (node (lf 44531361882121) (lf 6346364587667236257808) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025317) (lf 16845488142) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810525) (lf 2097398) (lf 1810525) (lf 1810525)) (lf 3391773)) (node (node (lf 101715094462613) (lf 8855193843688383250456) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094009373) (lf 1130533259983028262) (lf 4094009373) (lf 4094009373)) (lf 15369543845) (lf 3539297))) (node (node (node (lf 13221568645) (lf 1134990677303123992) (lf 13221568645) (lf 13221568645)) (node (lf 7046766629) (lf 1008898681950797864) (lf 7046766629) (lf 7046766629)) (node (lf 119310502125765) (lf 7305793433487435923464) (lf 119310502125765) (lf 119310502125765)) (lf 7584211053)) (node (node (lf 909820592747806859) (lf 963869287243235380) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1071961176664260774) (lf 1080969471202000960) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 990910679371776148) (lf 134151559610406) (lf 990910679371776148) (lf 990910679371776148)) (lf 9445872513900345000124)) (node (node (lf 1220629) (lf 6420223621556246741008) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 1130504671472320532) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 7969876236634862157862) (lf 1843297) (lf 1843297)) (lf 3326251)) (node (node (lf 10478164998020038606868) (lf 7379562404179991855128) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581121) (lf 138001863278660) (lf 1581121) (lf 1581121)) (lf 16577781927) (lf 3309935))) (node (node (node (lf 4764917767) (lf 1008913529384468508) (lf 4764917767) (lf 4764917767)) (node (lf 128104447385737) (lf 864785691555921964) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925323) (lf 134149814779916) (lf 1925323) (lf 1925323)) (lf 140753663525096)) (node (node (lf 95118293082253) (lf 1135012667535679552) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362444817) (lf 9298240000213807661152) (lf 4362444817) (lf 4362444817)) (node (lf 972895731106496662) (lf 127556503011396) (lf 972895731106496662) (lf 972895731106496662)) (lf 141303352131776)) (node (node (lf 12147957909) (lf 7379481334988652527632) (lf 12147957909) (lf 12147957909)) (node (lf 3825541145) (lf 138005219295254) (lf 3825541145) (lf 3825541145)) (node (lf 1990885) (lf 972885277557784644) (lf 1990885) (lf 1990885)) (lf 3408193)) (node (node (lf 319523) (lf 8264898035527627112476) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 140754334302278) (lf 1630403) (lf 1630403)) (lf 1080992019110461608) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 89619861962768) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 8855337961075482624028) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512007) (lf 140754334613612) (lf 13490512007) (lf 13490512007)) (lf 110016824881924623630630956)) (node (node (lf 79791760605869319544422404) (lf 900827139401121836) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3020251173) (lf 9298023799943902789678) (lf 3020251173) (lf 3020251173)) (node (lf 130855441318030) (lf 130851816718356) (lf 130855441318030) (lf 130855441318030)) (lf 16443547829)) (node (node (lf 11745222795) (lf 1008923977362178134) (lf 11745222795) (lf 11745222795)) (node (lf 31339638464533) (lf 1130493675819008012) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008925627905540248) (lf 134154915053656) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3195149)) (node (node (lf 13745439023113) (lf 8855446040869469945872) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466539) (lf 1130522264732368932) (lf 1466539) (lf 1466539)) (lf 7852564549) (lf 3244369))) (node (node (node (lf 2483101701) (lf 900803493190197272) (lf 2483101701) (lf 2483101701)) (node (lf 2751782949) (lf 8264925063722461151272) (lf 2751782949) (lf 2751782949)) (node (lf 48933166964745) (lf 9127460872) (lf 48933166964745) (lf 48933166964745)) (lf 7449927727)) (node (node (lf 7379454313395251101828) (lf 1008901984982138926) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1433647) (lf 1008905279020564532) (lf 1433647) (lf 1433647)) (node (lf 1990867) (lf 127554355527716) (lf 1990867) (lf 1990867)) (lf 2072827)) (node (node (lf 79724123619464) (lf 7379382255796850196496) (lf 79724123619464) (lf 79724123619464)) (node (lf 6936804533563976614036) (lf 1130511268139532302) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8389369933) (lf 9002758795676143108132) (lf 8389369933) (lf 8389369933)) (lf 3522845)) (node (node (lf 101715094446217) (lf 8264916047727113371672) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 140754334040102) (lf 12953559213) (lf 12953559213)) (lf 7047274535) (lf 3342691))) (node (node (node (lf 11074183301) (lf 810737553593761820) (lf 11074183301) (lf 11074183301)) (node (lf 3825541129) (lf 9298167911833444024360) (lf 3825541129) (lf 3825541129)) (node (lf 119310502125705) (lf 7969885227341442498568) (lf 119310502125705) (lf 119310502125705)) (lf 62129722695761)) (node (node (lf 15944059559941) (lf 1008913530995081268) (lf 15944059559941) (lf 15944059559941)) (node (lf 3154485289) (lf 8855446067257749012544) (lf 3154485289) (lf 3154485289)) (node (lf 1098999269854576788) (lf 108863999754296) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 3129454)) (node (node (lf 29139004497941) (lf 8264898028930557345808) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543145) (lf 1130522263658627092) (lf 4362543145) (lf 4362543145)) (node (lf 1585320401457315920) (lf 1153055656166457382) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375413)) (node (node (lf 120956816359564) (lf 9298023787849274884120) (lf 120956816359564) (lf 120956816359564)) (node (lf 106115624304824) (lf 1130533261996294212) (lf 106115624304824) (lf 106115624304824)) (lf 7584161865) (lf 3375481))) (node (node (node (lf 11208302727) (lf 774711505823563816) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 8855337969871575646252) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 51132727140421) (lf 101164599672846) (lf 51132727140421) (lf 51132727140421)) (lf 16577880275)) (node (node (lf 774698310208405636) (lf 1008916280780783688) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583834153) (lf 1130493675550572552) (lf 7583834153) (lf 7583834153)) (node (lf 1777753) (lf 17181474884) (lf 1777753) (lf 1777753)) (lf 3195139)) (node (node (lf 12147925125) (lf 9297942718657935556624) (lf 12147925125) (lf 12147925125)) (node (lf 106115288604825) (lf 16845930564) (lf 106115288604825) (lf 106115288604825)) (node (lf 1990887) (lf 8560262135479863541828) (lf 1990887) (lf 1990887)) (lf 3547567)) (node (node (lf 1400995) (lf 7895981168451274506268) (lf 1400995) (lf 1400995)) (node (lf 42336097181701) (lf 138004682096720) (lf 42336097181701) (lf 42336097181701)) (lf 7449976939) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 1008913528579162128) (lf 1138823) (lf 1138823)) (node (lf 3154452519) (lf 8265105201110486532124) (lf 3154452519) (lf 3154452519)) (node (lf 14430036103) (lf 140754334679156) (lf 14430036103) (lf 14430036103)) (lf 139104396091621)) (node (node (lf 84122371432581) (lf 963864884029186092) (lf 84122371432581) (lf 84122371432581)) (node (lf 7315234829) (lf 1135002771931103278) (lf 7315234829) (lf 7315234829)) (node (lf 62128917192781) (lf 9002758786880050085908) (lf 62128917192781) (lf 62128917192781)) (lf 16577872086)) (node (node (lf 1187857) (lf 1080987063388209219) (lf 1187857) (lf 1187857)) (node (lf 93089501971846011145191444) (lf 1130512367516958732) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12765570287955020955674) (lf 17181769832) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3244303)) (node (node (lf 31337759285257) (lf 7379400274593406222360) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 1130537657895387172) (lf 1548349) (lf 1548349)) (lf 16443580645) (lf 3359067))) (node (node (node (lf 4630618117) (lf 107212584878104) (lf 4630618117) (lf 4630618117)) (node (lf 3825541159) (lf 8264952085320225423400) (lf 3825541159) (lf 3825541159)) (node (lf 44535120437257) (lf 16509894664) (lf 44535120437257) (lf 44535120437257)) (lf 132507192058031)) (node (node (lf 1138699) (lf 1135002774548742190) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 8855446060660679245876) (lf 7449468967) (lf 7449468967)) (node (lf 16309182611) (lf 17181212708) (lf 16309182611) (lf 16309182611)) (lf 1711436585663037532)) (node (node (lf 9731948680) (lf 8855121781696298680336) (lf 9731948680) (lf 9731948680)) (node (lf 9002857884217955877012) (lf 1130533258372415502) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16980386013) (lf 9002839860469435924516) (lf 16980386013) (lf 16980386013)) (lf 3309861)) (node (node (lf 828746454143238280) (lf 7379481339386699038744) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058205) (lf 1130522266074546232) (lf 12685058205) (lf 12685058205)) (lf 16040927463) (lf 3309929))) (node (node (node (lf 1105927) (lf 900827138327379996) (lf 1105927) (lf 1105927)) (node (lf 101716168335525) (lf 783720898263105580) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595131529) (lf 1108019657879486472) (lf 128106595131529) (lf 128106595131529)) (lf 132507192107241)) (node (node (lf 42334217805837) (lf 105564055633984) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362461225) (lf 9298167929425630068808) (lf 4362461225) (lf 4362461225)) (node (lf 12617996333166656798742) (lf 129754720993336) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 141304224686305)) (node (node (lf 10268876947) (lf 7084324422609508073488) (lf 10268876947) (lf 10268876947)) (node (lf 466985) (lf 1130537656821645332) (lf 466985) (lf 466985)) (node (lf 140752589652184) (lf 140749837041720) (lf 140752589652184) (lf 140752589652184)) (lf 3359031)) (node (node (lf 12819030159) (lf 1008889885857775640) (lf 12819030159) (lf 12819030159)) (node (lf 140750441922744) (lf 140754334285892) (lf 140750441922744) (lf 140750441922744)) (lf 132506789404873) (lf 3187075))) (node (node (node (lf 13355835527) (lf 900827139132686376) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 8265105209906579554348) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 16509943822) (lf 59928551661581) (lf 59928551661581)) (lf 2007157)) (node (node (lf 1171471) (lf 117658683621452) (lf 1171471) (lf 1171471)) (node (lf 11216124835161132302352) (lf 1130512367248523272) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 6510288969) (lf 129755660517446) (lf 6510288969) (lf 6510288969)) (lf 3326211)) (node (node (lf 1677910023) (lf 8855247882485865283600) (lf 1677910023) (lf 1677910023)) (node (lf 105565532782744) (lf 2056272) (lf 105565532782744) (lf 105565532782744)) (node (lf 1925283) (lf 972886377069412422) (lf 1925283) (lf 1925283)) (lf 3293509)) (node (node (lf 88253503491431971867082756) (lf 7084333436405832597532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940559313576148996) (lf 1130531064315183192) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15906726059) (lf 109964249595939)))) (node (node (node (node (lf 1335435) (lf 734172511369134104) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 6641602578033813061672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 81372987424776) (lf 44535120453701) (lf 44535120453701)) (lf 1135039063399416036)) (node (node (lf 110511187370117) (lf 1008913530458210348) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739076749) (lf 864790089602433076) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 16510009366) (lf 53331750363153) (lf 53331750363153)) (lf 7852597337)) (node (node (lf 1140973577) (lf 1135030264486920288) (lf 1140973577) (lf 1140973577)) (node (lf 101716973740181) (lf 1130533258238197772) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728715) (lf 16510730350) (lf 1728715) (lf 1728715)) (lf 3375385)) (node (node (lf 10330573028832560988180) (lf 6420223625954293252120) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8389140541) (lf 1130512369261789222) (lf 8389140541) (lf 8389140541)) (lf 15906676933) (lf 3408225))) (node (node (node (lf 78582687194285503361908741) (lf 1008889885857701912) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 57728185999399) (lf 7896107275837910876200) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333810761) (lf 7231871349203642138632) (lf 57730333810761) (lf 57730333810761)) (lf 1080995317913796782)) (node (node (lf 13624254603) (lf 900827139937992756) (lf 13624254603) (lf 13624254603)) (node (lf 105015105872015) (lf 8265042170506912530496) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564237461) (lf 118758396592166) (lf 14564237461) (lf 14564237461)) (lf 14020088509751603462204)) (node (node (lf 10134659219) (lf 702640711807500304) (lf 10134659219) (lf 10134659219)) (node (lf 170428060811302) (lf 1130485979774369812) (lf 170428060811302) (lf 170428060811302)) (node (lf 16980353181) (lf 1153055656032239652) (lf 16980353181) (lf 16980353181)) (lf 3227943)) (node (node (lf 237595) (lf 9297942723055982067736) (lf 237595) (lf 237595)) (node (lf 16980091037) (lf 1130537659237564472) (lf 16980091037) (lf 16980091037)) (lf 16577847527) (lf 3309933))) (node (node (node (lf 4764803079) (lf 963859940924637212) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160359) (lf 7084360466799689891884) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044945627757707400) (lf 101164465455116) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1153054011731837160)) (node (node (lf 95117487743115) (lf 1008911876090257472) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583834159) (lf 1135030259721961548) (lf 7583834159) (lf 7583834159)) (node (lf 135804250415255) (lf 17181376568) (lf 135804250415255) (lf 135804250415255)) (lf 141304157569248)) (node (node (lf 99516339658901) (lf 8855211853688846254096) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639465) (lf 137998776270870) (lf 3825639465) (lf 3825639465)) (node (lf 876647) (lf 891820483728162884) (lf 876647) (lf 876647)) (lf 3391803)) (node (node (lf 1556622) (lf 8855401009271242670104) (lf 1556622) (lf 1556622)) (node (lf 581699) (lf 1130533262130511942) (lf 581699) (lf 581699)) (lf 132506789388457) (lf 3416479))) (node (node (node (lf 1122313) (lf 1008898681950724136) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 8264952088618760306734) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040681671) (lf 828740402130911246) (lf 16040681671) (lf 16040681671)) (lf 8389566517)) (node (node (lf 96216999387275) (lf 123151745384515) (lf 96216999387275) (lf 96216999387275)) (node (lf 417811) (lf 1130533257969762312) (lf 417811) (lf 417811)) (node (lf 15101272279) (lf 14496235600) (lf 15101272279) (lf 15101272279)) (lf 3514795)) (node (node (lf 118207768879251) (lf 8855301925681393827856) (lf 118207768879251) (lf 118207768879251)) (node (lf 1414163271698956314) (lf 16846274670) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1876069) (lf 1071975465952673872) (lf 1876069) (lf 1876069)) (lf 3227975)) (node (node (lf 88255274414894044026257412) (lf 9297942725255005323292) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026930679425286276) (lf 138005219835992) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1941613) (lf 878287698908119056))))) (node (node (node (node (node (lf 548871) (lf 864780748316999696) (lf 548871) (lf 548871)) (node (lf 99517413499013) (lf 864776895462899740) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 140754334580840) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 68726792429645)) (node (node (lf 79790579942186610048679940) (lf 810742501865848876) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15772016811) (lf 7896071250339426730030) (lf 15772016811) (lf 15772016811)) (node (lf 13557612686) (lf 91269397528596) (lf 13557612686) (lf 13557612686)) (lf 16980549861)) (node (node (lf 1187983) (lf 138546787221571) (lf 1187983) (lf 1187983)) (node (lf 1482805) (lf 1130481581190922252) (lf 1482805) (lf 1482805)) (node (lf 15101272265) (lf 2097232) (lf 15101272265) (lf 15101272265)) (lf 3293449)) (node (node (lf 14429642887) (lf 1008885487811264528) (lf 14429642887) (lf 14429642887)) (node (lf 1564851) (lf 1130504672546062372) (lf 1564851) (lf 1564851)) (lf 7852630117) (lf 3490125))) (node (node (node (lf 1089541) (lf 810737553325326360) (lf 1089541) (lf 1089541)) (node (lf 1035920284480454790) (lf 7084333443002902364200) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729796874311) (lf 101164197019656) (lf 57729796874311) (lf 57729796874311)) (lf 1135039063399366828)) (node (node (lf 110512261243017) (lf 900815593925050414) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877763674252) (lf 900818886621462580) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839151123) (lf 107763145932836) (lf 5839151123) (lf 5839151123)) (lf 206715971371064)) (node (node (lf 5435957261) (lf 6420151563962208682000) (lf 5435957261) (lf 5435957261)) (node (lf 134702591025301) (lf 1130493675953225742) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510321741) (lf 6789149506826970382372) (lf 6510321741) (lf 6510321741)) (lf 3440925)) (node (node (lf 101715094462601) (lf 6420241640352802766872) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107757) (lf 1130534359494672422) (lf 8389107757) (lf 8389107757)) (lf 1892455) (lf 3162467))) (node (node (node (lf 10000375941) (lf 756694358065217564) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 1080956277062467624) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147973) (lf 882780299124572168) (lf 128106595147973) (lf 128106595147973)) (lf 62129856913489)) (node (node (lf 1155085) (lf 1008905279020367907) (lf 1155085) (lf 1155085)) (node (lf 1071952929991475342) (lf 1135012667535753280) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269854691476) (lf 16510140454) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 9445872513899808129212)) (node (node (lf 15944596496403) (lf 7084306408210998558736) (lf 15944596496403) (lf 15944596496403)) (node (lf 3825639465) (lf 1130511268542185492) (lf 3825639465) (lf 3825639465)) (node (lf 12986944728738600517712) (lf 1153040263003439142) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178801)) (node (node (lf 10478164998020038606860) (lf 864774696439644184) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 175926223011896) (lf 972885277557686299) (lf 175926223011896) (lf 175926223011896)) (lf 15503777959) (lf 3342703))) (node (node (node (lf 4765048839) (lf 1080953531236483100) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160329) (lf 8265006130714777223212) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663115) (lf 16509927436) (lf 1663115) (lf 1663115)) (lf 7852679251)) (node (node (lf 95118293049477) (lf 109964249628744) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583834157) (lf 1130480481410842632) (lf 7583834157) (lf 7583834157)) (node (lf 1108004270019068054) (lf 129755526299716) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1157563658807279808)) (node (node (lf 99516339626117) (lf 783705505100316688) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288703145) (lf 16845668388) (lf 106115288703145) (lf 106115288703145)) (node (lf 1876163) (lf 1044942872669454404) (lf 1876163) (lf 1876163)) (lf 3440961)) (node (node (lf 352291) (lf 6420241642551826022428) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 138003205521488) (lf 1663171) (lf 1663171)) (lf 1049465172316979368) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 107212048007184) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 1008892084881031196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 1130537662861443182) (lf 127008023060679) (lf 127008023060679)) (lf 110016382146554406048989228)) (node (node (lf 79791760605869320014209030) (lf 94568939356204) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3020251149) (lf 900815588086579246) (lf 3020251149) (lf 3020251149)) (node (lf 53331750395977) (lf 134150351650836) (lf 53331750395977) (lf 53331750395977)) (lf 1135041812513980596)) (node (node (lf 11745222791) (lf 1135024764781297750) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864357) (lf 1130494775330652172) (lf 64325255864357) (lf 64325255864357)) (node (lf 778333) (lf 16510550104) (lf 778333) (lf 778333)) (lf 3244301)) (node (node (lf 48929945346069) (lf 9298167898639304491024) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056371) (lf 1130531060825522212) (lf 2056371) (lf 2056371)) (lf 7852564517) (lf 3277139))) (node (node (node (lf 4630585349) (lf 900827138058944536) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174565) (lf 8855220874082240544808) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 118756383326216) (lf 57729259986953) (lf 57729259986953)) (lf 13503521126143666995246)) (node (node (lf 7379454317793297612932) (lf 1008901980485607470) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3154468903) (lf 1080962874132234292) (lf 3154468903) (lf 3154468903)) (node (lf 1728659) (lf 129753378816036) (lf 1728659) (lf 1728659)) (lf 2056435)) (node (node (lf 79724123619464) (lf 684626313297985552) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759972) (lf 1130512367651176462) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241755165) (lf 1107976778804412452) (lf 6241755165) (lf 6241755165)) (lf 3178789)) (node (node (lf 119307280490633) (lf 8855211858086892765208) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559197) (lf 1130511270958104632) (lf 12953559197) (lf 12953559197)) (lf 7449927751) (lf 3178857))) (node (node (node (lf 13221666949) (lf 864780749122306076) (lf 13221666949) (lf 13221666949)) (node (lf 7046897705) (lf 6641611587432091074604) (lf 7046897705) (lf 7046897705)) (node (lf 128106595147913) (lf 972852292208951304) (lf 128106595147913) (lf 128106595147913)) (lf 7584194665)) (node (node (lf 24740957921293) (lf 1080962877555081268) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362461229) (lf 9298167925027583557696) (lf 4362461229) (lf 4362461229)) (node (lf 1761367) (lf 12348686392) (lf 1761367) (lf 1761367)) (lf 3129438)) (node (node (lf 10182836929063844724740) (lf 8855193839290336739344) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4362543129) (lf 1130531059751780372) (lf 4362543129) (lf 4362543129)) (node (lf 1585320401323098192) (lf 1107994372332896312) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391797)) (node (node (lf 120958896808084) (lf 900803493458673688) (lf 120958896808084) (lf 120958896808084)) (node (lf 1153027620231151800) (lf 1130534361507938372) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7584161833) (lf 3408249))) (node (node (node (lf 13355786375) (lf 783718705078321192) (lf 13355786375) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 1008900880974053420) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928820162629) (lf 9530114062) (lf 59928820162629) (lf 59928820162629)) (lf 16577880243)) (node (node (lf 774704907479523466) (lf 1080973872671359048) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7583637521) (lf 1130494775062216712) (lf 7583637521) (lf 7583637521)) (node (lf 6510288983) (lf 13288210502) (lf 6510288983) (lf 6510288983)) (lf 3219847)) (node (node (lf 6641530511650192507012) (lf 7084360451406527102992) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105565532881064) (lf 13288128539) (lf 105565532881064) (lf 105565532881064)) (node (lf 1892547) (lf 8707836088069808390212) (lf 1892547) (lf 1892547)) (lf 3178821)) (node (node (lf 1466531) (lf 8264916049926136627228) (lf 1466531) (lf 1466531)) (node (lf 11953940561512800755778) (lf 138005084799056) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 7315742763) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 1080953530431176720) (lf 1335431) (lf 1335431)) (node (lf 56627600613383) (lf 8855446047466539712540) (lf 56627600613383) (lf 56627600613383)) (node (lf 15503777927) (lf 17181925622) (lf 15503777927) (lf 15503777927)) (lf 132507057823917)) (node (node (lf 92918464454789) (lf 1008900880973791267) (lf 92918464454789) (lf 92918464454789)) (node (lf 95119232770189) (lf 8855446057362144362542) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395921) (lf 8781478922788425629716) (lf 53331750395921) (lf 53331750395921)) (lf 135805928259798)) (node (node (lf 9346855575561) (lf 1080987068958376032) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593337364) (lf 137998105182220) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810643) (lf 134156257230956) (lf 1810643) (lf 1810643)) (lf 3178773)) (node (node (lf 48929945329673) (lf 702645109854011416) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575925) (lf 138005219409956) (lf 4362575925) (lf 4362575925)) (lf 15638241477) (lf 3391835))) (node (node (node (lf 2483200005) (lf 963853888912908312) (lf 2483200005) (lf 2483200005)) (node (lf 2751782921) (lf 7379562412976084877352) (lf 2751782921) (lf 2751782921)) (node (lf 57730333745221) (lf 17180983304) (lf 57730333745221) (lf 57730333745221)) (lf 16175194287)) (node (node (lf 1006739467) (lf 864790095440904244) (lf 1006739467) (lf 1006739467)) (node (lf 7449468943) (lf 9298167918430513791028) (lf 7449468943) (lf 7449468943)) (node (lf 14564352197) (lf 101166210285606) (lf 14564352197) (lf 14564352197)) (lf 1711436585663037500)) (node (node (lf 9731932296) (lf 9297843639466133225488) (lf 9731932296) (lf 9731932296)) (node (lf 9002857885867424645268) (lf 1130534357884059662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101304989) (lf 8707908128071660404772) (lf 15101304989) (lf 15101304989)) (lf 3326245)) (node (node (lf 972861642219094152) (lf 783709903146827800) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16980091061) (lf 1130531062167699512) (lf 16980091061) (lf 16980091061)) (lf 16577798375) (lf 3342697))) (node (node (node (lf 1006706695) (lf 89620667269148) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 8264925065921484406828) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906121) (lf 78074720927756) (lf 128107668906121) (lf 128107668906121)) (lf 141303419363565)) (node (node (lf 80999653353768227677749252) (lf 105558217089088) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154452497) (lf 1008923970718318668) (lf 3154452497) (lf 3154452497)) (node (lf 119311441748119) (lf 130854232637496) (lf 119311441748119) (lf 119311441748119)) (lf 141304224686273)) (node (node (lf 99516339626131) (lf 7379472327789397770256) (lf 99516339626131) (lf 99516339626131)) (node (lf 466969) (lf 138005219278868) (lf 466969) (lf 466969)) (node (lf 17181712604) (lf 1108019661100711992) (lf 17181712604) (lf 17181712604)) (lf 3408183)) (node (node (lf 12751913102) (lf 1080947480969445400) (lf 12751913102) (lf 12751913102)) (node (lf 140750441906360) (lf 138001997496390) (lf 140750441906360) (lf 140750441906360)) (lf 132506789404841) (lf 3219847))) (node (node (node (lf 11208417415) (lf 92369916100648) (lf 11208417415) (lf 11208417415)) (node (lf 3154485291) (lf 8855446056262632734764) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 17181032462) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8389566579)) (node (node (lf 9961448974183116652550) (lf 117653516156995) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11216124835160998084624) (lf 137997836746760) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 53332287234073) (lf 130855172161606) (lf 53332287234073) (lf 53332287234073)) (lf 3350935)) (node (node (lf 47830433718279) (lf 7379562399781945344016) (lf 47830433718279) (lf 47830433718279)) (node (lf 499739) (lf 16846094424) (lf 499739) (lf 499739)) (node (lf 1990851) (lf 140750776565830) (lf 1990851) (lf 1990851)) (lf 3342661)) (node (node (lf 88255274414894044227608610) (lf 783712102170083356) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15369576645) (lf 1130533263338471512) (lf 15369576645) (lf 15369576645)) (lf 16040943819) (lf 13086851107)))) (node (node (node (node (lf 1597579) (lf 702645109250031640) (lf 1597579) (lf 1597579)) (node (lf 127005338443943) (lf 7084324435803647606824) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964805) (lf 6124994647185017716744) (lf 48933166964805) (lf 48933166964805)) (lf 9298240007368016167084)) (node (node (lf 110512261111941) (lf 1080958479508570156) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304812884109) (lf 7896071253637961613364) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192721) (lf 7305658333195195957270) (lf 62128917192721) (lf 62128917192721)) (lf 7852597305)) (node (node (lf 44531361898505) (lf 1135039058432458864) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025331) (lf 1130534357749841932) (lf 134702591025331) (lf 134702591025331)) (node (lf 2056403) (lf 17181818990) (lf 2056403) (lf 2056403)) (lf 3408153)) (node (node (lf 10330573028832560988168) (lf 7084306412609045069848) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4094074925) (lf 137999850012710) (lf 4094074925) (lf 4094074925)) (lf 15906676901) (lf 3440993))) (node (node (node (lf 9463472261) (lf 1008913529116033048) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 8265042157312772997160) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852041) (lf 7305658325498614562824) (lf 48933703852041) (lf 48933703852041)) (lf 1974385)) (node (node (lf 11476787339) (lf 98966985867316) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746023) (lf 8855337980866691924032) (lf 131404458746023) (lf 131404458746023)) (node (lf 16443449493) (lf 127554489745446) (lf 16443449493) (lf 16443449493)) (lf 141304224719085)) (node (node (lf 12013723795) (lf 8264843985735028801552) (lf 12013723795) (lf 12013723795)) (node (lf 170428060811286) (lf 16845537300) (lf 170428060811286) (lf 170428060811286)) (node (lf 6510338135) (lf 8560118003799113007142) (lf 6510338135) (lf 6510338135)) (lf 3260711)) (node (node (lf 221195) (lf 7084360455804573614104) (lf 221195) (lf 221195)) (node (lf 12953575599) (lf 138005219573816) (lf 12953575599) (lf 12953575599)) (lf 16040911047) (lf 3342701))) (node (node (node (lf 2617368583) (lf 963856087936163868) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402121) (lf 7379508371979579588652) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 9395896332) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507124990184)) (node (node (lf 95118293049483) (lf 1008913531800387648) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583686673) (lf 1135039055815114828) (lf 7583686673) (lf 7583686673)) (node (lf 135804116164759) (lf 108864805060676) (lf 135804116164759) (lf 135804116164759)) (lf 141304157569216)) (node (node (lf 10537345173) (lf 9297933711458680799248) (lf 10537345173) (lf 10537345173)) (node (lf 3825639449) (lf 1130533258909286422) (lf 3825639449) (lf 3825639449)) (node (lf 106994141370981130044981282) (lf 7969885260326791331908) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522875)) (node (node (lf 12751913102) (lf 8855446045267516456984) (lf 12751913102) (lf 12751913102)) (node (lf 614467) (lf 1130534361642156102) (lf 614467) (lf 614467)) (lf 128108474212521) (lf 3441021))) (node (node (node (lf 22541666164743) (lf 1008913530189774888) (lf 22541666164743) (lf 22541666164743)) (node (lf 11745468587) (lf 8855247898978539700270) (lf 11745468587) (lf 11745468587)) (node (lf 13624729743) (lf 1107986672932814862) (lf 13624729743) (lf 13624729743)) (lf 7852564533)) (node (node (lf 9731956875) (lf 123158389325900) (lf 9731956875) (lf 9731956875)) (node (lf 12148170899) (lf 1130534357481406472) (lf 12148170899) (lf 12148170899)) (node (lf 14564384969) (lf 15570108496) (lf 14564384969) (lf 14564384969)) (lf 3547567)) (node (node (lf 10268893319) (lf 900799095412162576) (lf 10268893319) (lf 10268893319)) (node (lf 1564861) (lf 16846323828) (lf 1564861) (lf 1564861)) (node (lf 7315726437) (lf 135254426452048) (lf 7315726437) (lf 7315726437)) (lf 3293511)) (node (node (lf 99517413531813) (lf 7084360458003596869660) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1130533264412213352) (lf 1630279) (lf 1630279)) (lf 68726792478797) (lf 756694357259911184))))))
set_option maxRecDepth 524288 in
private def p26036 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17141114df783d637da76bc3dd1dad3b7e2e28dfa87eb0f6c1fa47798b561de276ec07704513b6e2d584049db300ac0cb808c821b04340124ed789a2101a743c1e51d0d3b561ed858307e902f605e85229da7160c2d486490ba53b46091808a9d9f17cc29147b78e121edc2e94ecd8f6e1c22765c64f0ba53b0e0d68ec29d9338fc0434e7380f239ca763c3e500f2138420c47b98fae1ee2388c7d50e211f063e587c09d8b0a542c484751d491ce639c82f29d8316cc03381e5056a3b023a3c1e50e8d06be0d78ec3808202ba760c5ed043a1f1e31787430ec21f1a75fc0b501ed1d6e3f4875b06f93a6e2dc8e9a9d23079411b8e909d7b164c2f886550c413aee2ad84049d731c243b0878108070f742014eb7835e01040554de383d6378a703c1a3015d13360f58e068993132428b84cc9d6b16dc6fd4eb3880a3ac607b87150ef93abe2db85e49d5b14742714747843a0bd439cc7470e713aae2d980671d053aa62dd825f012311540484ea787c6012c1fe4e8f9d1e0232752c5ed0c1d3a8e267856c9ce716e41f2844b1ce53a6e2cb8e9a9d4316bc2024e9f83d6089a74ec5b9088e02462cb85e6811f023c00080909d37111c2f14e99834a381274bc5b31c613a4e1ed8e929c73120c09a47719c721dc274ac02f1d093a4e01783f49c1b16ec7064e9185660872747c7090ec21e047224e8d895613aa745cde50ef53a0e74187429d13388c3d74e87856a0872742c3db0b1a0fd2741c7610f021012704c5011c113a063da8e7f811a1c1e3cc87069cfb06a403580ae9cf7170c03784189cf300fc09586989cef16542f34e1983c63862007c189001e041c0554e758e7a1c563e587149ce7136c20c4e7183ca08ec10e8e3f011939be133845701610cde102816d06670cdc1c083329cdb10242714de380f6378a273c18109cd39ae0af853b098d32b67358e6d195a091c6694e6d8496094c6524e6b9862309c1248c229867348c65a83131925307660e8c330626308a734c13d02dd189e29986238a0e154a2b1c6270ac6188a0e6c53b0399399e334868e9ccb19a42d0868e9cc7042c0124e618ac618f23dbc7610f6d1bae37587ae9cbf14ec0e84699817603b234ac6ad0dc115b634a856d0d3136c66d885229ca70564729422983d617141144ded877e37b272ec5190909396e29985528ebf1fc41be876d0ebd396619f8e578fda1d663e987589cab12d429d8159098d394e29d81ce9ca30a8c155828101d537ae1e18dea9c9f02ec0754e4d83da0a040124e3180ba38c2725cd9306da05ba3bcc7010dd71bac3bc84049c9312b43394e47802e15ea722c5b3080b0f742024e4387ba019c2034e4183d617042bd4e3f8ed61c0271ec25b0b8201b41124e3b81161cc63988e398fae1c0a3a5c7cb0e9538de2e9821d1c6b1dac3d747478faa1d1a719ce230f1138c61ee8405011638be3bc87d50e0138b6220842715e92d565de830d16a938ae03484868cdb15ec357866d0a4538a62cd86570d7e1872713c5b50bc938961cd83c68fa31f7c35386fb8df61f421f9c3db07e510061ee84009c471f543bc4e219c4232fc1168cac9c43091411c8ca283f3078c0fc4e1f80d602aa70ec31f0725386e1ed858308660fca387c70f0e6538661868585006e07ea62bcc57024e04646374c5798ae048462f4e178d161b12079c18103bd03be077800d01e5385634386810af51bbe1d386090d751b1e3d087a30ed10f5e35686c50d8e19a42cd857a87ab07a402185a3064a098410740b387ae0dfc1ea40b18166002c05846ed80121bbc3764e138a9638463688e0f8fce1e6a390c7d30e4138360f5825d044d382e2c281f89c1312ac2734e078b76089a702c13d0311380e1f181e900a2009238cc7d70e3138066fe87b09bff169402883fc8eeb1e643ba4dfd8fae1cc26fdc6690d2d1cde26c86968def1bdc39b49f181a2034c4f84df9840200926fbc5c5044d37d60f582288e5714dc3954df382260b226f8c3b91b1137be0b481590049058e0aa8163004937b613f82c89b1314ec6c44deb822607726f4c1eb0b8e08a2387c7cb0e1d37861d883d28e371f0c38d4007800e00042c483f31bc2182a3ddc7cb0f75379e35686c69bcb1f5c3b84de38b8e089a6f0c7bb0f961dca6efc7250f391e4e3d187928f231bec3c84ddd8eea1e6439a4ddb8ea21f4c3934dd58a7a37526ecc27f1b69375e3b887d70f6137561de81d09ba719f41d186b89ba3076c3f681710df61d6419f4dcf84fe0b126e6c67d1a4117ae2b086928bd317a42b085ea9b971bf43f14dc98b7a1a4a6d6c3a51b59371e3f387d89b8b1f6c6dd4dc3875a0f326ddc3a11b7537061b683cc9b230da46c84dbf83da07bc1c94dbd84fe0a9a6ddc5310cfa1ae26dccda7078d36de3b287258fba1c926dac1ff07660a826d9c10f03b936c60a081da8e9f1f743a74daf87ce0fa42914dad8a62180c35d4dab84fe0ecc1c94da9837a14c40e24da78fb61d926d2c3b51b4705740e74da185f60cfa6cfc5310d7136760b281ba9b371cbc3b5c7d50e711bfe37f876a8f4f1bac3d3855e9b3304f40124d978956131a3edc7dd0fb51f9e3f487e69b2b031c1534d9386ce36461d583cc9b1f0ecc1514d8d8fce1fa43b1472b8772074237ec6fd0e55362e1de853d1b13057c0e7454f814e06ea2a6c54f0a1e15326c3c4650909) (q (ReplayFast.packedGroup 6 0xb227eac2130589327e64f819a8f271e4c3f747618ec21f8a7e9c0e503a1327e392871e987f0a84141861c9843130c0278e16983f14dc0e84065993e30840338065183d308664f8c3f00c6308264fc05900b6017464f4e2f80b610b42d9808d1c5e08727e8c5911eed3f3e021820c8f87113c3e14fcd80ae04740434fcb832a3dd4398808e9b3301c46cc4fc98252023a7e3c5b303c93cb60398f2c9f8b048c0474fc38b5a16147e0c6530ba53efe2cc85e48fab01cc3ea4fbd8eb61d3418b4fb180563ec27ddc04904193ee618681f49f6f090c2c78313010e3ed639881fa9f3301347cc4f3b8b223cea7d9c00b041d3ec621c83f49f5f01342d1832b041d3eb62c28f769f13160c7c4808a9f571d941e34fa98b5610bc01685850f6d17e62fc82889f4f00bc0464fa58b0a16a43248f5f1eed3e8e12a8de29f43136c22287c88f6f1edc0454f9f8b2207e414586989f3b163c7bb44cd84b213327c1c5971f053e6e23f85229d0f16c47434f9984c616647cbc323041d3e562ca85e29f2716441f94f058b223c1239fc5af00520494718471b8e361cfa7c8c59708a2179a7c7c08b1f1b38fc0f24f8b9f120232225c5b90896179a7c4cef30e053e1e2dd85e69f0b01dc2664f83888e0ff27c0c5c704493dfe2d7805d005204942028e2f01113df632984270ba5387e0d48e1e9ef70fcc6eb85d29ef301a409581a901553dde019829103f13dd601c8f73861a07ea7b8c4570086099473e4f6f8b46083a6dec3b31b793db62cc844f1ed716e42f34f6982ca365a7b3c17d02853d9603581a7015d3d8e03684cc9ec316641064f5f9bfa1ec42e94f5d8956148a37bc03b0b220fd418687770dee07ea7adc03b0b223bca7acc0670b663a1a7abcf190e5d3d5678d85d29ea7091421b8f4e9ea312bc0a14ca98b6a32a27a7c59103f237741fa4f4d8b4a083a7a5c2cf12493d261c482a69e8f16941064f4580d6069c0544f4380de113c0564f41808a11540564ef59dea3a4279fc03b0b0a174c3d88dfd03f23cf61458e789e7700ec1fa4f1d8b5a3c7279cc1131bd13cde2d6823f03c93cd62a286e49e67016c11f8ed89e6316cc03382b50fb93cbe01c83f09a6716ac21384051c461ebc6994f2d858217046fa47d585821f52780cf011c6d3b5e0328ed69e5700d42388ebb89461e2c3c48de51c463aea758c0611d420adc7584287850e15ea794c14300493a2e7458ea09e4f0ffc2454f2587820f4a791cdeb13713c862da85930caa179278fc46f1c353c2678484a2926313e427789309e3b160c32985d30f5e1dac7624f1b8f5e3c667118e449e2f056c0a14e37806a38da78ac6691dd13c4e6eb83ee9a6734cc2e94f1185660792787c5b70bcd3c361d781ce9d0b00e47424d338afa0ff2693c2ff028532a632c85e28faf1f5c69982391a4d329e654841d194d3c2e745821c9e131d143b947c380de1f0a765c0451d953c1e6f283f09e0b11c41f94ebb9d760fca781c06b03113c066eb8e909dff3a442c180391deb1ec4779cde507e93b2e2cb83fc9d8b017c15985ad03c93a462c185d29ceb16fc20c4e718b56194c2028e339c66129207cc05f0566079473a80f89c6f11c470d4e2988e20fc2694c0611a511f763ee8e449c2f16741fe4d378ca6194469b4e0b8ce615ea6d9c51d090d368606d80249a5339142d982b30fb91fa636d80b28fbb1e043a181e48faf093c11a8d288fab170411247d380720fd23e5c5330aad1f262e384188f8716e420c47ad8b8a1a4a3d5c4491de9003e038800e8f53016c73847a38b5a38da3d0c57f1d951e662f88e288f2f1914762479580b63a420f1c1e31c151e3e3568e168f1b150c36541c5837a07120fbc1e303ed07f60f181fc83eb078c0fa41fb83c607ea0e3c1bd038d07260de81c8838706f40e143ef87b60fba1f8c3db07e1101e1a28da0843b0f7420341e583ca08723c3c3c31b651db621b8ef28e5b1db439647858f461e823b0c7a30f0d09f63b0827c8deb1d8437a47098ec21c22379c7990de51dfe3cc877e81731f2405c47838f921e1201ec7d300791d463e987508de31f74378437d8fba0df23aec7dd0f0514563f485148eab1fa43aa44a98f8612a23a2c7cb0f191c363eb870c8dd31f54374455f8f5a157a385c7ab0abd1be63d4855e8a2b1e5428a46f18f2e1452254c78f09510df63ae837c84fb1d1413e40b98e1602e201ec6f90079002637880088dd31ba400446f38de6002237ac6f500113a860308ea09dfb14dc2a94efb89fa396a737c1b31cdd38f60f58e3c9c931abc7244e4580ce391270cc2491c31370e1df8dc28ce71abc339428983da0a22112c1eb0449088e0f58222842307a4108420f83d2083a106c1e9041908860f582208bf71ac42fd46c58d5a1b12361c6ad0d8510661f28418860b07bc182420b83d2082a364c6ad0d91367e1d48d9e87fb0f8c1fe4ec78b863b1a706c0771c1937a603d8de89bff0f8c6ff4ef9804a15bc11242ab82f60092152c2a507060aaa77bc51909113bd602283e50b420ff2779c0391da938de11c8e369cf711341f284d91cf53bc602284589ddf14642434eed8b3a3a9a775c25b00da089e0f585c1044d1d0e3b087429d97093c7654ee98b7a1a4271bc1e5056a192471b4e359c6a174a773c04508a639f2741c5ab1d053b962a08e129dc714742754ee183d6) (ReplayFast.packedGroup 6 0x39c60908e70a14316b485b5073873a41ca849c05b2125424621690909ea700ec7a94f7d8b563df27c2c2591f093c062198f009e3b10cc78e41fb8b1e07ea844c2db2149402601690a09dc712ac7714fed805642227dcc3a11fd93ea61d990089e67110c7994fa5806e3ee27bfc2451f493d3e2148f7e8497092c7d44f0580663c12788c03b1e9d12a609f818884fb017c78841bf87c212a205cc1bf0171079e0f3827ca0f30e9483c50e38752438a7c9c03b1f2543362de90cc9f8f019c7e34e9588723a52816c3a720593f4e1dc8fd29fd314ec7f44edf89ba3b7a7d0c0791f413b1611c8ec4a2030f040ee462f8c8a16bc15b85ed0c5d08462cf82109e8f01447a350558a7a4152765c4551d951f2603d87c8a1ff0f0483150fd8a4e12542a550798a5e41e287dc52f078e36dc83c50f98a560e8427c85491bbe41c287bcdff1dda0a8287ac1d120de03b2879c1cf03a202ec6f750f182d2074a7ffc3a90a621c943ed81c51ffe367a84bc52f212d43be1e1811303bd43b62a085488c6b18d42bd86af060236aa31ac21f0c6a373a335c15d06d60ccc196866b05fe15ec31a8ff6a1d71f9c36650e9876a3622097c107025d378636b8de0a1cf041c0ee50e59c1e1b3a1c0c38d070207fc1514ff7858a0b2405d8ff6a1c714c40e350e180e608a284bc0d1038d0846024829d04213e2e2cd90969e1700bc2c18f8b0b5600bc2c184f31e160fd279bc05b1e6d437e2278ecaa1bb01ac09e81a30311436e26c856c83f70c4c0fd4ef380763bca71ace3503c943661b682689bbb16446ee50d7815602b40d9826a8fbb019c3ee4ddd8076377286ac03b0b2207e27bac2592189391e00c8e469bbb0fcc6ee81f89cff3dd40ca8e7f0e691f762d987dc9f9716447e54f758b223dd2869c11d0115434602d87a29dab379476a50cf8b060fca866c5f10cae18f2865c41b1bfd43263428672a18b012486250ab8b2642aa863c1a3015143162cf829d0419430e35f84caa1831a2c19a50bf8ee23b62225c263089542f62c8803b1c7738ec0fc50bb81ea121a85cc231011542de2bf823f0ba542d629883a90d753e0603d8f809ce3109c73850b39f5a41fe83f82f2a1633b343d0473f88521cfa39cc2b50e723a1a857c19309a238ba7e8c03b0b223f446ee83f29e133c2471b50ad87ca1212002c471000942ae32d85e4a14f25fc49d80d512ad3f0e78d8fc29d2f0c3c50e40d9846e3a5a002c41d006a128c795878b000a1c3406c50a1886a429c85050a98542158a764c05b1d923a1a853cddd1e0925ae4b590a512aa0b4c4be50a5859e0b744ae496b92a225ac1738962a14716bc718470f8e1e03626cdcd9b1d0d42861218fd0a13f0b0c31e509d81aa25427d4c05d1f513bd62c18ef4a137019c3d14eb1816e04647585099890604c2759c0611d653eb61228fac9cd3013c73450978be2390284ac3e307ca117a848c05d048e4242849c23b21230664046508f8b2619542f1508d8b2e11447c3508b8b46132a844c059031a021a843c045008213123dbc05d0c9e15fc128842f0b561eda842c3f321071dc404550818f7a1dd41f9507f9bfa1d2283ec2b702320bca83dc5bb04491f1e3e381e49ebf09147af81e28f1f14e41db878ea0f303540e3507787d20f9427250758b3a166c26150738a5236e435d47678eb21d9a2fbc6b10bee148a060c53b018202ec291838503a141c62958feca0df37540239048a0db06140c38024a0d715040de852b0de141a625584ff09890a1614282c88d131854308857a8d071a0c344857aa0cf150480f8e0f0a9141960c081d8a0c706040ed50618a56416282fc52b20b2377c2a4505d8a56416482dcddf0a9541362ea840f08b13b8e280904c891b3b8c2465059874a033c0e3505787821b92081c103082a122a82ac3bd0d8940ae29e902aa09314f4824505382ba0cca825c0a1026d0b2e29e904a858f0b2c1c482c6a0a3057c0e6503b876a40ea827c1090c6e0b22826c15f0989412e0ae9049877a073a385c5350e15411e2598142a08b0ec46f35043875e3622820c073044140fe6f1848a86330e7c0f9835d063140f623380c4a07705740e54fff828a3ffa6c8c3bf1b2140e629686ba8ebf0bec3af86ce851b0a3418a50378a6a1b642ab47d18fa2367a7ecc5331fb140d63f687df0d9e143c35d50338c561b32818c5bd0c7940be36b80b2a05b182429686bca0570ef46f346ef8a5a1bba814c63702121222385c6d50aad03fe23380fe8de71bcc38550278c2e184c2bd50258a861b3a811c109058540863f3901f8a821b3a80ac3bb2029406e071901aa03b18ac368501b81ba009207fc0ff01893fc613a8ff08ec31d8423b500f8746403a80ac535202940662e08222a0270ee48094ff98a6a3fe280bc6370589405636a8ff4a02714dc7e950118fb2374a807c3170ea21f7c35c500d875214c42fe86baa01707fc80486bf054540260ff832ea00f0eb47f0500589561392801c0e51ba94006209857a9fff19d41984ffd85f6085419e87590fda1b3a7fdc5331ff314242a94ff780e600927fac6191bcd3f761e18fdc9fe713bc2a64ff183e20a827f7c7e70d9d3fb60a681c49fd70cd41c682a29fd305ac0e74fe79b8e1ae27f2c6fb0fd93f8e6e386ce9fc30efc1e94fdf85f61d6a7eec10503b93f6e1b680b29fb313f42aa4fd7820a))) (q (q (ReplayFast.packedGroup 6 0x76c8a8887b0312077405d856a90f722c416b887e8ad70094025887b0ac215ac209861d0cb6195c2e484dd099121ee85590271c4221ec4f25165807e02a28b0c7bf03ad44c6578824f15f544be16f82d714950e0629883a9071a0e048b28db4a22f175c2bd4f039b964492637c4090909308e0798c2298db1b846884c2398da07fc6118f0304e616ec6fa80732301306e60d812918dd3c0e1d983cd18da308c46d88df00da44c40ed911703fe0ecc8bb8f03225e077288bc1ff0766010401f9116a25f41b4726912ea26331b41d983cd226131b61d983cd2265308e1d983cd1512308c0ff826b04d204548b089c906ae32dc16f82b3056a2b346368cd70caa1784034916d232700fc055516187660f345448c2303fe09a4898c09b11b6237c8b04c2387660f34898422f845e091c11d8ca2845f30941178c22a323464411e823b1861464665f82531849463e2b285e4993f0ea464f8da890f70ea40e091251b9621ea8c6c7550e45457e29883a90bfa1af48af8ac2a2c3076c8b081dca3170d5c4e451798eb20d026e1d17904fe03cc5678dc306ce29341778dab15c9462601f82a0a2f303cc5678dc306ce46226e1d17901e62b3c6e19189949a0b5c54c518787820f328c2c06d1d3d460e1109041230301dc0eb517f9b6a454606f9150a2f303cc56783c11b2503ce1e280f2a2cf09fc6d550b78c2e42da6d5c3c31b5544660b881daa22f36d41c6832ca033021427d81a09dc314ec88b4613a032184a4d1c52d08e61aea246cee1203237a4110904100ee1232489cdb309c918d67708de9044201dc27440f39fd203ca309cde92082122a079c2f101e6453488a911915ca285c13f8db50bfa0e748b340f385d60ecc8bf827f01e6246448e8a4d03fe0a8c30b86130c6903ce8bf827f05d60ecc079839d1346460415181ff122645e47d55181873a17f48a286bb0fca1bfc88649a3873a09fc1d98999134614c40ff8db50546459606385fd22c945fe16d80f313722a641a7839d22fb0f1c3b2872522ad45066d48d9f028a45028bdc179068145e61a7834d134545de17f813d065929161c6833482bb0e7435c40f3948a057482480f29be7144c3674ae1864a0a8a522ca4505ca27bc570917714dd36ae31b8df295c30e6c1cc89ee948b0bac522834306d627941cd83c70eca1c948924a4585e229148a68a1707362b6c84b87230fce40948b58ae0948b03cc17581151b562794522839b22ef425c392876522eb0d441e35173870e0bfc3df81dca2e314e4364516f8dca337215cc2b90d9903ce079916f06d60bac526516f8dc20d4466e51078766441c196516d83fe0a928b4d09715b945860bd87bea27b44f4272513f8812116a829c6e50f1d1e1e29c83b70f0d36ae1db81ff0c3239441c08da382c20cb248bc39b212d1e1e34586c881e743a40798343073a0f1c3b2836b0f0e244e1ce82eb227e45844f2478786d64482079cfe901e519ae88887f083cf102424540f38cd6079c17283c30f0e1c8c3f3902501e629d23c3c66b05ca27bc1ce909714dd1ade0f791428cd7079c33586b705e2244c48b878690f7292c81c8a448d6f19ac0f3827f073a45a2079c11301e519ae0f382eb22da057413f83b3073a21ec0ff8db50d6e414c151832d01ce1f642cd861303de0e1c3f3866b204a418c486487b90f621fc3c3c3b3078640ec6d180df01ce146c3c38dab004945b613f83b3073a45b40ff8db50546031c2fe86130c2e451435d87e30dfa438c43288610c6b0f0c31a516d873a27948b087eb204a29248b5c18121dd45a617891152232285c6da85fd22cf14c406391658d76458e6e590e2a2c31f6c392853121c61aec06385fd1b79457e3f186fd212d079e0f3914ca2bb1ac4141839283cf079c89c42ab82fe0aaa0f3cdf10c7e0b6c0f34f5180d202b235bc3b303fe1ada0f3c9f90a620e741a883c70eca079c8ae4e6b94ae442c4fc4e6382f63d423dfc1111cc51ade1968333070219d42fe86b68cf714042558e6a8bdf14c435d41e78eca1f6c39283b3051627e46cf90e3212e457c33d80c90bde079c3df860ea2bf1d943b181bd1ffe0be43ad42b986f20ae419e515d8fb61aea6d5c2ff1b55043e29883a922b60712086c10f0219456e6e58d9ea2b30594196515793f2425c5485155840e393a8a9cd872236122a8a8c0e70049089603b8224a29f41b40ed514d85b60bc454b514b82a600926d8c1db1b6206228a4c913122e15ea8a3c60314dd45162968531141d17ee23285faa2870bfc01251418cea0cd289fc2eb05ca289289ec51d090903b60e780ed03a144ee0ae8334850f36fc1438392a2730b6c1728a56a26f05c41098340a26b01cc74f40ed808e03b2899ca8922630b5c51c512f817636d2896c3010725382e0f483250412382a895d107066944a63dd8732a24f0e4c6df82830af542b61f390aca24b291484b89e4a247006c0c4512185d60b6c516511f80da088288ec171067d446e05f8288a2330ecc16d82f1222a2a5c0ff90a4a22f05ac0e9511585d60bc452550f38a7643ca889c36319b9444637f83c6a21f051433a84c8a21b0d8c1e34fe9876a3fa281cc6012071442e2989058a2133d1c106804308c5441e1c682a8a20b18c4319857aa2070ed40e750b787660824852c27f05453ede01b8fb69e5710747954f0b88423c2a764c2371d91) (ReplayFast.packedGroup 6 0xe840de82fb1b763f5615c87d89cd705e48e14ddb87820eb41e94dc5a3622a62526c5312311225e2b587628de719a43494613a1de44dc30940cd9bd60332353c27504260b0a33fcddb038519e62dc857a819b033489c428da12e2ab213dd0971585033614683b10782020c52689ef144a298452b81bd0742033436b83cf14de0d0c13cd0970e4605ce17d82b8819b295c4f7808314c20e840de889b112e29dc353834306da26b40a682fb20661fac3f6818f0e4a0df43ac86790cfe070c13c827b067a0cfc06681730de529361468a4d1b530f046f04a6b8a724112526c2d105d22a5a353c3b1230d0a363538a79051a0b9456746a7851a1a9c4f782e514111a9e04186a715420b9453046a787521a9c3e8cdc50eca13c61ad83c685770ea46d440bf857602fa146ca4d01060f04278912114322adc0de83a105f60d2c146836d13c205340e187230fce1d5415c875b0d9a0cf454c82750c523f52146cab70696465455b82fb074206f453c89e1029a070c39187270eb61d4414644f1949a1f448d984f08fa337ac04191c11bd639aa19dc7550eb609d4877811302e20b0c109833a89e3020c53082fb13de14c433e834b226643fc53a87d1201e13b427881450a9e29aa8e1ce5920491b2e31486caa367020c1a1836d226637ac8d991c185a229f28d9cdeb06860db48998e6b85a239aa899c08313de29844d683a12266053417d867d236529365268a24a37b167c8de478d8c521e328dfc599041d46f6021820ea3771cb43f28dd2a373382c6dd4e6b8cfa39aa8d8c531137246268d88dba9b531c943ed8da90622367a899c531237129365268083146a19f48c446a7a266299a0c7c2fb0fd61fb43a787590df60c5c19f818f0d4d46e67dc910b135946de64f8dcb207144ce33e91329e9b01447a651b58b2a1a3a8d9cddb062d46c63f186fd1f7144be298900e949314c41d48a4921c53dbe0248f6e90f744bc43d51af803a004407551ad8092011c19640839bd6020a8d5c3bf1bc146a6198804d065d368e1028da2a3334664021832ca3170d448c551a78dc233728d2c5631a35468e3048adaa343102448946138226184a81fd03f058d467e33586d0a33b07b40f582c4a33711947ae5199865a464410646398c7218ec2bd512d8d5e44b28cbc04700920cca8c4d19714993ea67d48a2505d2292a7d4c2e305de29da2fcc46701d9020e0418fa9231102fe05f85f89f533ea41b39138a32f44cc4f247938956132c26384ff1dd9134e3c984d2a00312242458465200123ee47d88ff00493eee8c88fbb0659465666d90ff0ad9464619685a30661460e03c8188a27344e48c15189810644e48c446f38436086437942b98fce1d5415c875aa31f056c19851898106457c8c1ca8905a2299a6d3cda71b3d46062378f92833f0d940cf517f8d1a1a1488251778b861a4a8b8c413090945a63f39032a2bf0eac8c3515b8e4645a2899d15b221529263968a489cd72a644fc915b1cd5448653c80cf1431445628f851b0989402e8c88c27196e08fc6694fa99f520b4416b8a249f5328b41718a5681e744740ed408381e6020c7d4861920a536de6db83c6870344541c08a389f53020c1d9868b22e12b86890913281e70ecc04180f306ce0f341b383b3070e0e2480580b281e737ac04180f3145a2b8436b912e95c31e3c04140f395c203ca14cc3b306360a62570cae11bc2020a570cfa901060e241e48ae10c3203ca570c3b315c21b0a8a8c3b3040e46221e8c3c107a145062e0863c9f530ecc8c34dc38dae1e3a18fc5b7231e1a4a079c2d7063d020e04183c301e5327e1d490968c2718dc163438185de2b32079cc9f070203cc309825b0dc230dc692811d21c231da079c3b301060e1c8a881ff065a0e246da804705463ea433a838101e6327c46d88df1b86457c504815701be00940399140a2a3184c1c0514180ee0762875c7bf03b13c0e1d48da8870303cc64f8a8905ae28e43708fe90701327e1e080828bf7409c2fd857a984714b456140839bd6308c0418c9f0dc2349414b8228993f0d9c8c14141810a13ec0cf408381e6020c54482d7052e05021c0c0f31512370c1c08a08828303cc0418a391e06020c0798a8911b6237c6e183b307022e0c6928a090ada050464f839303b60a048364381875207fc1d98cc907020ad487587230fb24502781c0830dc1327e1c682ff22fd29263f286bc85330a641c9487b945a0c7e1778a9681070a5c041431d81d60a8214bc1db00e20772041cfe9010505061d9816701ce072a041c1db02820ecc18e8c2306ce0da41a18dc302e20a5c51689b913f2388404185cb193e051419a86751b3e1f7c37d86a4852f050418e8c2306ce21ec1d983691b860a5c18f8dbf0726292416b89e5075205b419a91250cea456a524c28107663934836813d066a19d416b89e51492367c705c7d90ad71f9c8124297876604540548041066a19d416b89e507523c0c6cf414183b60c741d98c23022a0d9c1b482070152050451689b901062bac1c982971832049c6164141822a308c1b38369040e02a40f4831d10f60ecc0a0831f07260a04836912f0c6615b466382b51a390c7e575812916e90506103820903d20ecc8ae857b0d5e0e4c1408e4d20da05042b68e0a863b308c1b3887b07660f4c1b48dc303de0e3418082ff063a0c7c18d82a30542)) (q (ReplayFast.packedGroup 6 0x3fa4088810b0c7e197c0778c19127624c4617493ba15a12ac49d91ef090a138c8f58f0e9277175425584091cda454c896869280a742b47f48113068615143708695076e1e1c345865b0c2203bc88d8c1921f613b41ba920b03aa014c8ff8205197a149c49d8c2d19fe33bc21791d683ab044408587bf144e12bc0ea82fea1f703bc60c84ad214e32f427a91e7143625dc686c3a521f512b629c84611f36102c20484ad0d1224c40f58d0ca43b1b8490dc6190f0d4866407848f101544c6898824d04a22eda90bc3e90aee15bc34984e28e8f0ad43a352158a82152a909c39b038d48460f682a2a41f167c3125197a32e1a6249dc93b241e15042a4879d0e4a41e465e520f92b2123c4ab493b927a123c49d49e9a41e27a416d89e6a41f0b9416889f4a3a314f46ea80bb21e9342e24b849d09f2273a2cac5950b320cba65ed1d112f1294e16b82e314a530be67e8c2f1a1632f4094805b056a08dc3a3c5b10e8d343667e8c2f1a1632f46868d0900b611042c087a2a41b0d9c37051db80a2476a905c80d2413149c833520790da0b944395205876e1a0c3645203896a15ea900d0051dba138a78bc3231e2d014e1fc8052a3ff08146f4826c9ecf12bc7b351e583d247928fecdff0665014e0b6820500a5429e0778c2f19fa31846848c190882429a8fdd1f510060b3c40051f585ca0b6c44251ada35a03c278bcdff23e90bfe17f8f16a3f315a42ba86249f9f167c7e74f6785fe3d9a8f7c5b91d3a179c2b4868d099205b48f751f78d0a409a8fac3250995450e1919142a3e704740908c2ca3e314a429585271425262e2948527131547be0ad8024a3db118c1fb8624a3d7146428e868d229b165c2614967a3ba259a194c5190a3a1314261816d02b60ca48a651e9892e2aea893c3b3224d479e27c8994a297011c8a551e583d609a27f5c3b31fd5478e1a183c693e70e6c1cc839d13e53ca60d681a71e514786037804301593d460218f50a3bf05840a987bea3bb13e427a89a0a3b70ecc025804f2255441e1ba9106a3b316a42e94c199832317c0918c2c9833049c0948c18a3af340c67f8c5f1efe32aa522ce51054a0a8c0238a44a3ab060428284e492cf318467e8d0b197a049c15a8965091e259a8e8c967059e25628e5cde51d25286e27a895692ab286c4aa51439bfe0c942644ac78a52149c5634ad3893a2b4a661c3b5144f36fc8a18392943f0adc1598cc292ab289c4aa91d1143d289e5288a2705c6258a50dca1b23953f1e11c8fc694a7294c27b89a6a3a7127424b8a8ea3a30b341688946a39f1e142a651cba3962544170894494370b9416d82eb1435473616d82e5134d448e00a9122a3970b3c16a894292ab0b5c1668954a393041c832433b87860cea8e2c0a1026904fe09f81dea2af14e470a86c49cc3389c2da8e608bdf0ea439287db21c617bc0639156a07302cc1a191c72389371e80e8dc7207144be33e912e9fa714ec7e951c78782439a8e2c0cd12e6263417d83c103b637ac0b88969067e395c8194dfb8b461a3a334c6690d1e15846fd4ee38a763b8a73fc02f1cfd46ce046873103f104fe09f8392a29b36fc3df5139834e076a878c0430151404624184588cdf09ac13480a70bc504fe09f83058cde0c127fec221223e01dc0da4fe5a38240427d4d06306fe36226f9cfe50d5117e62fc8f5c90f70d1c7fe43818a760ee407390f0819b21ec066838090f737cc066900710f537ce7d480cd845603340418df305e22ad4535c39709e21d8c3aa8a6b080d37ce8a680cc85731f9c6f982b898470e7435d40f388de2b42066c0cd01e646cc0418deb1512308c81586192271308e8998aa1159e0e8c33e91c10fb2308a8e0c3a302e71f9c6f98172a36f14ec7ae466d8b8619b2611cc230d7146ce8a380cca3630b1c12e8662a3470e8c35e519586920c5a079c0cd228e37ac0798a88a28f0ebc79247678ece2b7453c860515c91d9e3b38601228d1d9e8d18a76867b0bec1e38767067946261dd83928fa30e843e851178bba445a8bec59f0c39456e1a4833ea2af17f41525137875246da338c67109660c12899c34b06a22a8225ac4b50ce5449662e8127199d3f56831856c9ba314c428940cd9bd60332535c17121dd0c561a48314851b0e5c278427b8c321b5c53540cd819a020c13d8dd114060e6c1a883c70eca1c941464dd1872e0b6c1a2917c84f7020c5048a89154206f41d082fb06960ae4391827a9b8b143c6e949e58d5a14e425585011f36139213cc3a904f1144e1ac8db71f710aee6e58c9e84f31fac3f882bb2221063e0f481eb04d503ce8a682df1599033604180cd13ca28d451681bd07420bec1a582b90e464492066c0cd0106063c0798a7d0a261b5c13c45138106144c53e827985be2ad2079c0cd031e03cc17d83c113f20d2c13c86d7142e3744819427984f2144e30c8a6a84f327e416f8a1681e703340c7834b07420f0413c91570e460bec3aa80f284f30e840de8ddb0dae0b7c13c8ada831f03341d68dc10782020c0c789c114062adc53e83a906ae2ab484b87230fce1d5436682b522320d020c7c0cd075a37046e28a1913f226641d1835f0cfa0bec0c786cf0a1e144c7ea8dd2a24300fc075500f8ac218f26e2c0cd075a37040de83a11b8a0d2c80782fb0572456a807c0cd075a37041a5900f1b8937061e08dc0a01f) (ReplayFast.packedGroup 6 0x138410e8bb0a2e708ac8a7876b1d0e388c59c8c11090639145f151558352095c8a78e2322aa10145ce515584ae09841158bd50f6237948aa8baaa1bb095c1f286b10d5e146c28f81e9228a15ec5cd85a317523a145a190dd09b6130a8aac3e50d62148428d81e90b8619b48a2859f0b462e6c5cf8ba50b0e2ea20d4c6af035245548afc5c309c21a6a8aac25722a906a612b81a91756019c5f1515596e2019c5b45153973e019c5eb41a984c206a45df800f0d462ff20d4c257229e1dac5b48ec51671003e22684db0352003a8a7c7af04c2095c132822b17aa2de28a2c6b10d5e07a41f185a50af5161e2c3846f07dd450e2d184c2a24f0f9435885210a3607a42d290fb8cda30125eac6b10a42146c0f48bd507ca449c2d2866d21f5449e8938b99175e16b4895ce910ca62eca893c3e50d621484357851b03d2449c336857b0b7e2f4c7698c10a24f167c2d191270b5a1a7c5d451278f4242e634f8c0a97ab42e489390cd17aa0ab48958b9d1736160c7be8b9ea2571f745e18e910ca62f5a5ead0cd17aa2ec45d785831efa2eca866c5ab0b5a2e725eac6b10f4244ac2de863d0c7e3a445e690cd17a944ae5e98be30b063df45f851278d621abc0f483e30b4a15ec2de90fba1f6446e3518bbea1f72efc34f90c997fa12ec60950b9a1722ec45ef8ed30d3e1a8c5e18be109762f6285cd0b917761a7c60790c9179e12ec3518bf8a193160c7be8beca17316ac3248ed30ba6160485c8f31173542e67988b9917521a8c25d8ba0a14f160c2c08bd0a12b01b412d80aca1230a4c0fc4e3580be08e41598e34a10310742378589080a00041f94e358b5a38d27b7c52920cd3a063158ee49c0f0f040ed4d818526090c8d94d77864a3dba129c02f04a616ac7408e909ae701ac0208e069ad7192c39c4d639ad635dc6b184311af135ae6b58d73083a36026b5c3ff084a35aa768c029046e3b4283dc02d217141d602d82370115390e2d98e42a0e30994862479788ea00d484087969ad735ac20f8d76994b329465b8231184d3ffe01d81fc9fef0d341a789a49f6714cc2614e5f875e397a4c4cfb31306123c4c44fb3893a125c56844818a8212026c1c49b093e25fa6aaccab1b060c3c6aa4f9f89f215327b3c3c1229d365e29984fd1b2d3c761d981ff22553b3e83a861d0d623b3a78bc2fb1cd53c2e1e391cf0ed11586039907a8447088c11085611f653be602e8f0a9ce301847384ee1805a4242731c2391e3905560aa8e629d7714a48a241fb806e07ea25ac3a120e10c0e18184b49d3300ec7cf4e51a33a3fda708c41d1d751ae61cd8e108bf7136c2fd43a7874e1ae270ec1eb1df138466db81c682a7054c7b34dcba0421e6a029c0531b63041c09a4d9d8a8238442a44d9589760cc2617cdcb0ddd308639290e3018e0ecc153838d1ffd306e7ff90e3071a3652529c3012191291618d9066944f47942f34a1b8a4212224b3c5452439251e32c848a8bf701e420c45f58b8e15ea256c94706c6248a0add1f31835014e0ad80530a8a12b2257c57b050617ea256d21b0959056e029854502b6195c3c384ac881b147428c896682b7014c8808053081a056c2a286e10f0e1a2c29c865b0912122c28e84af0bea05944b3d1fd099517d628684db03b112be244851d091614e478b8deb1bd209b44aa440d80a6056c2068545095b4404370440d8f0e1a2c29c865709121474610840c82b7014c2a2815a881b147428c84c682b7440437087870d1614e432b848909161474204840d02b6131c22284ca82b705940ad818903b11206872854a817f119c2434053817e0ecc25683c1079a014c25683c103b60da405f86570f0e3fa408884830902196435b8391143612bc1d9893b0bea259c8bf4a1b88c2117427f84b91b6117d68a185f492cf008c90b8188927707a490846b787660a8c8aa82a68beb0ecc52244a98a7a1b2205fc0530cae02fc8af84a8866f151437040bf895a0f241b483ab00a6195c05f87871fd2120c32c912d066d12b60298657095315142fa433781de30648f884ad08c2117427683e307ee482c882429b8a4212120eac3b303aa0cbc19981ef02da45ca0eac3b30222042c0f482070f7e1adc8c7405380a6457c08980530a8a1b8434a83b70f0e1a2c29c921b0c2236bc32d91972236306414d84ed0226482c4aa833703a90a6e345921b232e30643c38fe91b3a0a6c25490a68c2f0ed477045f58f0e1b822edc4ed20cd12be2768930895b419c194c4f506510bfe25782fe895313b427a829b065313e4496431b8a56149c49e429ba12a12b2029c5450226014c1b4836b0dc2486c4aa4053853613b4029921b12750a6e2a2805324361b841e481db06ce0ecc8568fe902160ca432d831b095203ac0238eed0536445470e84c88953450c08990411c42259a18dc61707660444230840b08120c6c0c48e99095200848fb833486530ecc85681110216197c2ed91ef228612141528e510a42012c19445db876617542ed831b054a39441518047071a0e447f58685224d0c6e1d9810b03d2081c18d832520da1efc8ae856d2405014e2fa84ed00a61b5c49dcfe9126347c483345f580a6044c1b3904107921b5c1d583c5215a0444085863f1262196c2fa8c2f23ba294c27a8a1b059a25922fac46323da0fe435885f5144d24c6029811306ce41041e483ab078a)))) (q (q (ReplayFast.packedGroup 6 0xe441c7851f008647841068be71cfa06bc0a18025203603fa198c1af03660cc21f5c699086610ec1f5841b0352168c57b8b5b17de010c03780af03661a7c5d9469996f216ce0f485990cf106a60d485b304aa09640f4832b0b462de45bf869f16d517d62e28be2835306a45b84587805e3c7a195c6b10d5e0f942fa4205a1722ee20d4c20503521a6457985870b66096457d85ab04aa2bc411586af0d5a1a7c5808b051bf60cac10e8ae90c7e3bfa34cc5b307fe1ac429086af07c6169472084848b0f16cc12c81a9040a2bec1ff90fa84a712f46ca4205840a16cc12c8b7884233ae404642058b6608148a285c504221a7c35190c8842316cc10291450b8a09545df4205885e16ac02e85b304aa08ac3758211175e2ef45a3820503fe44ac01787b50e0e022c08a8123023a2c4434c8b2a84231bac2d982550456084477c858717f6094c0c88b6318262cf626e8dc884a710bc02e82530c7e087460a458780ba16cc1158b4706562cf42c38703169b37947664b3d9df206540c88b4d167a3b7c5ab4b478d5e1ab46fd42118dd62f441088199032a2eec5e442118dd62f4421785ab00ba08ac20287810efe1c243da808d1f8a1e840158b13179a2d1c19582108dd716cc12a86eb0d3e2eba375c22b0b66095421785ab00ba1bac5af4dc98d5e37225afc5ab1d221a7c31f8b5e9b9317143484b37966e2e845d58ba98d5e1cda59bc3e50d62148428d81e9175619b42d18b3696a70f8c0f485a50a361ac4290866d17552cde34e8ba88b672da45a987af0ed606a42d98b371dae08ac59c8b010d3a2c0c57c86af21b6372457a8f5915fd2d4e0d485b3166e3b5c2d6822b0d62148428d81e916a62bcc1f185a51d062ce458085810ba62c0c33690fb9c5a2bda741c6b10d5a18fc327861d15f92d4e0d48b371dae2d4c580869d15f21abc5818e8308422bd439bc5c30e6d3a0e11586af1da6372457f4b53967216ca59bced7166e2d4c217805b1d0543763bf8eda96a72cdc3b587af0e821c1c39d8de51dae16b42d9822b0d5e1ab45a990dd214f16941f186b10a42146c0f48fc10b022f843368c1296a72ce48538b529d9b160c7664fc1a1f611047e050fb8d62148428d8bd7219f19b45f84b5396a6110421d8bc496a716b42e98b530ca62f125a9c5ad0ba6016c01790cf011612645eb87a3023a2d4c5f64ecd88763a4a59bc05b1dae08ac59b8441085e38167628e87181f2fb45eb8b5389062cc259bc5b30d5e1ab486e8ed7166e016c60787b11bca429c1158e871d262d4a607d0a70456016c74385ad0ba62d4c0178f3705be41d48e5870296a71abc5e98dc9179d2ce635786ad21b92cde02d8ed70b5a16cc1158e8716722fb43298129166e0c941918c0f16a616040158b618ba63b3483a4b3780b63a1c7628b370b4a0f8c35885210a3607a4608866d17be3a8c768808f163e084460490a10f5e388c721817916c201c47024ea38e02388c7518e429c0b016c10880bb1812380c850813d0f6a2d4c383802b01152ce676b8ec5228a08ac02d85b30b7a43ec3bc805b1da22ce45f88b230ca604a4045808f0056062c5ab83230422346485087af1c46390c267817916ca01c470250fba28a16f42df8be2a1bb0c946fd50cd8c8a1ce276bc5b304c62de273acf3118012a6e145914500b616fc6008a9b16360a745ff8be90c8a04a439c4a9ba28a16fc600828b00b6048c39c864b17d116ce73a8b790b66175c2db821d182d1ea61a8834b153516ce0f485990cf23b5c5b591450b661ea27d3c43517ad1ea6357869317c516ce7d3802f08463b1c1158bab0b661ea42f08b5d1e6230423d4c5e306ae1ea460b82b50cb230427d3c6af0d262f4a76bce7503522bec76b85b716053b5e5818ec78d5e1a4a33cc6b10d5e0f9433c4e758352172c1384bd58d62148428d8bd317860f943364bc1a28a16941f186b10a42146c0f4866d0b7e30443208d1896bf08745e04125805204940454b5d8d6218f415687dc96b311d41f9458788763e9a10ec38507161ab41e686de83531abc12b8261035208742c38b8122ee2d625adcb5d179210cc5f34b5996b2147c272856c96b339ec5ac84bb16b62d7c5d84b5b9cf62d6425d842717661a7c5d4833916c52d665ad842116b22e6c19c8bae977712fc5a34b5b97622e7419c8b5a976b2efc34f8c1296bf1a7c5f04b5d886e10f45e245878352106c035858716ba136c0078e7514352d760d4841b0b0e3b1c5fe85870352106c1308ec7223608722c3c1a90b0e087234dc69b084e10cc5e1469b97ae10845e2458796e2106c2108dff16d908761328b78835309940d4858717b6087473d8c048b0f06a4132914f04ae3c645d1421d84ca06a489383e50d62148428d81e921f6146c28f91428353453c711876b04c2095c1158bd50f6237940d4821d0b5a3b14866858700c60ce47438b2b17762ed476b84831761161e357851f16ca161c5ad84e500ce1a6c74385bd16c1161e35885210a3607a41f285c30cda45142cf85a316b22d7c5b1858716b943368668b651cf639145ad50cd86722efc73d8e451761087612b8b68835308ac12b826117aa1ec46f281a90b4e16b486e90cc835309848a7876b0d5e06a48aa8ec522e6457c711822b0ed63a1c8bf86af043a1a6c2de8e4517bd087626784dd043a1a8c5ec517f8d5e2eec2de869b099e) (q (ReplayFast.packedGroup 6 0xa9c3bb846f0aba2cec3ea83eb0c1e2c123bbc0130a362d943ea8ba5046e2bf4307c12b22ca3694727411b8d621ab432a861c80932db40d4804908de11c408d8bff218a2c6a08dcbd916da01242388b4e80932f645b6800507fe006c0d4811b17e601245ff820b01ea1f543288ba315a208d422c845d176e01a40d990f102562cac58d404982362fcc5ec8b6d07fe006c0d4820b0faa012471b876f0ee6388c3a281271c8a128c3268ba482372f640d4811b0c1e431458d877700922c1a307c11b0c7e2f645b6800507fe006c0d48b5f17fe2c6c2ae8b330faa2e8c11b823515f62edc034812b21e22d1c7a8455d8b12018409084a31c221e2c3c480030f7237947118711210203dc2ae82cd0c1d2d7e5ec811b169f0ffc2908487009300141ff81a90faa2d3c0248bad04a2093c5778b5f17312eb611c800496bf01a40958b5f21e12d3e11c8b0e8eef0ffc29090ba82371ddc5b6863f02362f6400d81a9024e3c24595c6af17fe2ccc2c48b590faa1dbc5d18e231c86133c7748c048eef2f6432b859f17b200140d48777175a08dc5d6800504722bec002801b035208e411a8bb707aa2a6c6018b4f1656301208dc06102363caa594cb3304722ca23bbc3ff0a421dda5f9c6b10d5a45f25ecc3ff05352d961ff820a96bf02b45a3c1b308b100160028b6c95d3018476d47778faa121a1fac5b505350fc632c829a800b006c0d486b10d5e07a40028b470b320fc42378a3b10f215ec2da85b70baa291c3218c1087e32d1c2cc80050b120fc401c8145003606a4574911507ea2ce43bb8bb30e122d7c57b84571e1e2fc25afc05d16bd2ba60a28ae8968f0fc40a2851b0a3e422c5a34b579e3e375c5ab4b47800a06a435886af03d22d1c5b28be908de21e4523857b0c862ef660085bd18092d962d5800507e2006c3278efe968f0fc400d863f168e18fc002858907e200e41ff801b03521abc0f48be908de28ec43c83f308ba1dcc02187bb041a0a2c7529105180100161f8801b0d621ab40028beb0b3e187431f8bd917d22d1e2d58efe800b0fc40a28005222928fe0d486b10d5e1ab40f490c50b3e2c6c2bd85d50c3900161f881450036146c28f84cb0b462d1c0f486af0a421ac40d4801b07fe168c00284ff09fa21d451d8a3f0af61254520863309092d2e720829a800b168c00d81a90d621ab45a590c50c3a189431f828b16ca2c8c093800496cb1abc75a8dc90d222e8c2de8e7496972ffc75a8d18968f1ac435685ab1dfe18fc323861d181a302436e8efb1e2a34621f8c01b0352146c28f8b4b1f5e130c5ba8b47006a11c451d887907e213fc6f287b117e62fec5de8f7d16c92fee35886af0d5a07a42cc857b0b6e175430e8d1897e7006c5ab8bf316cb15b46024b4796ea06a45a58faf0a3e146c261801b0d5e1ab45b28bbd168e17f42378a3b07de13fc2838de50f622d5c6038c050dba3ba432f4b578b5619347484b4783523ebc5b28bbd00362d5c54d859f17fe2d1c7be4b5783523ebc5fd8b65182a43145ab8b10982b2ee434f8bfe97f706a460590c516412ef62c1858d18052d960d48faf009a0ffc8df816517e62d945de8bfb218a16346054b658b32006c0d4851f08ae3dc44d08f0f09d628f40bc8b6497f7006c0d48bbd218a2bf402e802f1d2604a48414bf38b32006c0d486b10d5e1ab40f4846f147621e4283857b0b6e175436e8c16968f1ec43d78de51c462d1a5acc03516b12f6632d8bf297933cc46044bbd8b32006c35886ad15ce2c74017861d0caa04a48518b1e96af1a7c58d4b4b96962f2400d81a90a36147c26591150b462d5c59c8b4f177a2d125e4c1a908de11c45a890c516112d5e51d84ff1d6a2d5a5dec6b10d5a16ac5de8b091e0218fc326861d16a12ef62c1801b035243145a8846f1e261e825ddc51b0a3e130a5b1c05d00562d7e0ca808c968f0fd40008eda96572cac5e547ad8d5e1eb2595ce850ede388c76385c51c8a2e8a574c51b0a3e132a54dc04d1f2d1bae0d48faf22290fae11b8bac8037106c00d8dff07d610de21b842908462f1221bcaf7083a2bca1f5c01b083637fc1f58af51f4e2f0a198ce2d15ee10bc5eb401b803601a41f5820b8a42121a00dc04307d6106c0d480af00360f8c2b3856f041e106c1c2838f15d21a6c1988e7701fb2f6c5e5841d17d1006e20d81a9008602bc1c2838f00362cac54d8f4c803706a420d8043015a10dc00d80af07d60e141c781e915d206bc0d980fd20363eec10540fd8352010c20d80af07d614841c880ad086e2ba40d981af0d36045435886af070a1ab41c781e9018a03f437590412332464414582a70af6187431f8b4716da10745b84b4797d22ecc5cf91530b6a08d439c8bec886f06a4021841b071e147c0f48025086e2cae20d83eb1bfe2ba65748b2b17b210745f34b2b8862107c5eb4ae997862f142128bc88dd706a41c883850416083c2cf82a6886f39f40d7814287d70fac37584370d32432c5ad8e7b17a528be15a8a2e953712ec19846eb87d616cc3758bcb0e6f16cc0f485a506562e8c0d48f47046e2a6a375c3eb0882110c37583e503d2146c35885210b4a433a375c6af17921cdc5e946418bda1904307443783d20fac57985a507ca146c3588521082f19b458143eb87ca1ac435781e907d615ec20b83eb0d3210cc21b843b08362bdc0f483e50352) (ReplayFast.packedGroup 6 0x93402d8d6b17bd168e09483f5040a00148a285a7003606a42e591310b4643143268b15173a00a430782b517c616f45ef464d825200148a281a91e8e0a2c2d283e30d62148428d81e90cda16fc3298bab00b61ce460845a3835200147a3828b228a2f745d285bf1782016c39c8c0887eb0ffc358800507c61abc2d28b4b07e9118e2a286dc87eb006c002914508c60fd409482050b4e06a432685b50b7a2ffc5d190c5046e168c718464d840a00140d4877717462e945d3864d218a09345878b991e9e3e645a1819717421de62288dfe8eef00148a2801b046e3cc460085b718210fd61ff83f515f5118e00d84630eee2bbc57f82391e611dde2e583ff000a45142e482050352006c02e82510c9a3a8c094808b00521ddc8628bc88eef3cc458f464d840a06a45d28ba7218a1cfc5874463800a45142de8463175600148a285bd040a1bac02e801b0252193483a46eb8352168c8628d188c9b006c3bc45a380522c8a231c005228a16f45814205800a45142d385a5003606a429081e90bfa081423185a315f619342bf86eb15ea12142e08aef04723d52375cafb07220e2c19585bf15de197c57f82c5047228ba2d1c1a9000a3d1c2fe8391070a0a9c2d1800503523d3402883e30a420e3c28f81e9090e01a409580bb0152380c8ef82ab0285168e0028587889237fa231c005228a16cc1fa43eb8b7a0a6a102c20500fa00148a283eb0e6e0fd423081508817016c094823721990fae0a885cb040a01f400291450816118217aca9b098d081609482050c9a00140d4815104a20bd4222820b020e253a102c005228a08142de815108a2301217ac005040a16941f186af03d24412102c00502a2111414d41519bfe001658280050352378a08dc4f91edd00160028b050b66054408d801b040a19342bf82f5173638d402d8b2d0f46120c5e742f58236001400d8151160a16cc102864d0b0e37943d890a1166d08165e58ba3005e162423781290eee0fca002cb050b66054408d801b000a2f345ff802f0b0608145d2823f847e16b4094865316c1081600281e90d5e1ac458283e507d630242df857b0b46302c0a88bcd005e16cc5ff811b003606a47c087d5055a1bac59a81290ca6015c04587030e0a37943a58e951d0a0bd45fb8b51078a08140d8837487d7001458285b317fe054408d81a907220e2c314864707d62e947c086eb0cbe0b240948109129d0fae0028bcd160a16cc5ff858302a2006c868400588c62c142d983e502a2046c00d81a90d5e07a4862859f17e60fac813832b0b7e00142388b1b163e2c3c2c190d0800b07a42cf800517a9118e58281a907220e2c0f48463179a1e242cf862906561bac1628b9b056a28aa231c7bd160a16cc1f2815100361abc0f4802f08c62ffc2cf8bf307d6409c51f832b0b4e16fc5d18c010abb0ad4307446382a200bc03e8b050b66046c3de84630036160c70d8de50f621bac2ae8bf3148e18fc8ec455d8aba2c123dec01b035228ec375cb050b660f940a886af03d2094411b8bff17462fcc1f585c7204d054608d800503d205442cc85b317861bac3de8bdd08de0a6c35886af0b6a15ec481865917c91ef600285b317e6196c5f246eb800a05442d9811b0c7e19445f98bdc82a300140a88b708c8314847154151823606a40f481510c821bac57e8af3218a167c5f98a4715ce0cac31f85a90f7a2bba523c3e5023606a435886af03d243142cf8bf3065615ec31f85a70b7e2c7c5d387bd84723c023c4c3e50d621abc0f48bcd179e167c2df857a8dd71e241f286af03d21bac3de869d1816304c5f983eb0b86409a3dec3e50d62148428d81e917ee167c3368bfc8f1339ec5c0464182a20f9408d801b03521ac41c886af0716146c28f81e917fe2f2c57d90c50b3e2c6c195857b08e22e8c2df8c01058a0ad45478a2b089a08d45db8b39098505460a8878916f22db40d48de30c811e5e0d980ae8c832df408d846f16d207a435786b107ca16fc2bd85a3003606a428d851f0f2e08f43208a3a8f2f07a435786b107ca16fc2bd85a300de010c0d48bbb089a02bc0d98b6a8f1305441f286b10d5e07a457d8aff0b7e15ec2d186439602083634e8b0317522be20a8c11b02a22bcc23786430c5217f40d4839107161e2432f8a93148e0b1403a8df71605054608d86430c5217f41f2801b03520e1428d81e9008601bc595857f0cbe1ef4237879715a211345238151041a2c642d1869d1641291e523862907220e2c1648f8115260adc59447bd8afe01bc321862907ca0e441c2838b0a361ef40a882c9165a3e0471a8b9a82a304ac05d8e4f015200940a881ce8f7b17f41c88385054e2c4c239829514e1190622684c2841b00140f48bd5008606a4106828b07ca07a428d86b10a4219b42bf811b08de19043de87751c6e2c8a595c11b0c8617f45e5846f0c52006c28d851f0cbe2b44226914300362b4431481a9071607a419591091746373c15a8a92960f01ac8634b05800a2dc23dcc2b51e6d1e2615682b51f022bba3bbc77120e9183e11b812300b63e3a2aecba91a31046e0028bd70b662fa408d800517ae0f9435885210a3607a42d190ce87d71ac4356920e82372fbc024c69d17e22ea45f3400596ea2db4002801b03521ac435781e917b201242cc85b51c8e15ec0098f61041e046c713801307220e1428d863f0cb2))) (q (q (ReplayFast.packedGroup 6 0x1544291417787ca0684033832480cb05441f28cfb033e107c0328d1082a3066c1f283e316da33b466f84250cce338a004c3e302ee3384004817700ce05442108cfe82a305dc1f28cee80cf0f946778d070336108c20d856f0ace179c2f18ca90456196c6818c2d1a02099c132825f0b12333c6558cbb0076019c6cd815082ef002420d856f0ace0f640bb85e6834310c420e8cf082ef00241ec819f07ca0f8c0d0863f0cb2196c2358435042e107467a8c2b19ee16241338265199a329c01d829302ee0542235c22b07b20f941f18cdf19d2339c21485af0bda30a412f8cb900ce0ad43e343d987ca0f8c1ec8cdf084e33921ecc41d086633ca0d0c1470011067e1f283e319da107467d4147883615bc2b385e2827704ec1f283e3028d05de8948ea4828f051c6228425188d051e218841f189504ee21c866c80ff30bc83c406596ea199c6834009801201fc283806480ff1a940098023003e006403f88fb02761fac367814700fe002427f85070a8624320a3c07f00ca0d940d040c98146116a03fc07f0d4a03243ce813b8e4a1f6c87184752169032609d8531242901fe09d80090d321a94004853107c61e743cf87250fb61c8478190e31b3e42d401c84170cea17f4253807f0ede13b428584ff1ba620d447c88c3019211ac40740c99e06051c87180c7028a1fdc1ec910b019222443748f1d024605dc0cf88788d4b04ec0cd469987ca0fa42a68ff309f223e48ea8834834314c435985670aee0f8c40a850d0106374c34787e309921bf40a28f0283370f8c670413b8012066c0d0813b11fd199e2a88dae827704ec0d081bf09fe1fac283902512190d961f283e706c9068609d84ed0a6206840df879d21d90d960838486834304ec29883650f3a06821b2c13b0a620f940d0879b09fe01fc3f388f90f1a39720d0c4ed21d9066e283813b80ca0f8c1f284590cce178409d86eb0f9e1c7c2e5845b00fa07043598567004600640098577003e21fc47d8217033620fc05188150a1a03ac06880830cfa1a3c635419b86ca1a640a2819b034205c4279907712191a661f184c90cea1a92333c13b07c60f9422c845b03821acc2b785670046004c2bb85e5014e0294032881501061a3c0b784c88a1b205404188cc82770f8c2a0850d027614c42a483e507c6116c29fc4ef09f223e441c8497014620420dfc3a90e4a1f6c4d190e282770f8c25387eb07ce1b2c6374009837e23b409d880b0012125c4734009837e23b4004853107ca199c2a6854b0a7e23a4802818109f220ba333c00907c614363ce84a78e4a1f6c34c413b80120f8c1f4846b0276130a235c3e5020e3bba10bc47108de1cda0dfc00900cb0f8c1f4853300ca04ee262810f8cea0514087406587c60fa47d9400980ca0024299807f0fd6409203fc3e307d21c943ed8f031b3e051433a84ca80cb002426784ed11ce1ddc3fa8531037a0f941ec80230032004c00f88ed0a921e7439287db1e06438c83c8d9f216a051401880c708d6032c44686750bfa1bc4253850d031619f445e814f1e3a30846de87171c3a06cc0d580650dd1002627688e70eee1fd429881bd07b2008c00c801307c6007c47484fd11da15243ce87250fb63c0c87190791b3e42d40a28031018e11ac065888d0cea17f423a86070bfe1bc4333813b037e1be40048501105e3ee445e8f1d1b7a21d470e80af00fe085c61e47778a8623a427e854111d91cde8b190b48dd71f6c39283e30d33367c8878f028cdb0f941f1843f085a3572326c58b1b01045e0368ec2810f045c04345c580b21712307c05d005a38ea2fac5850ba517160168191048e02322d9d1e510e5168e02d8ed10ee2105a2aec4711fa1134632f82a514d9105e2c48b58864b0c946848cfd084e33c21faccf909a232721f5c06d02563a7c2e085c709150c961928cff085633ba192c43d084a33ca129c24516f108162c282451ef906a62f8900f0c390546149824103f1006e00d815117ce00148a281a91e9a094c5d9832517de1a7410242538d4608165f885b717d1006e00d81a9000a3d341c2838f04a5006e0a88005228a006c2e28bf08037006c0a88bf0803706a40028f4d064a00148a285bd0b6e170c0a8801b17ae2fbc5cf8be917da160484d4151800a08140a884531bfd0546002914502a2170c1f542f5875236e485a415182a20bd488d8bfc85eb081400285a50352146c28f82f482a3081400281a90b4a146c28f815108a60fd417ac3d505e90fd6102800502a2115434c8bdb228a16941f1801b0d621abc5db83f516962e8a1fac2351e622ef2102c205000a16940d483f5082e2a6c2d185b30e6e00148a285a7003606a45ee8bdb169243142da85bb00562c545ef855d173916ce2d181a9000a169420b8a9b1e9a0c941fa8205228a169c7a3828b07c6006c35886af03d216cc5ee8be1169243142c0802b162a04a41288653047e3f045ce87b31c821d2c5ef82f320fa0ab48208b2e8b6707a400285a506562d4c002914503523d342d181e90b4a094409483e30a361ac4290866d082e0c941fa82050b4e006c02d86eb01161c1c3da90a68b4706a40028f4d082e0c941fa8af5160216cc1068afa882f0fd400285a507c61ac4290851b03d2168c20b8af48b470fd400291450b46171c2fa45a382520fd40d480051e8e0a2c8a285a30e6e2f6c5d88b9d0b6a) (ReplayFast.packedGroup 6 0xd8c35c40098026002431485410da21fbc3c28f9f0c2d004e009850d1b160d1a009c0090a8218a4709400986ca18a42a0800907ce203c36887ef0f0a149c876866707ca006400983e307d213b422c845b0bc202a48ea853e80130f9c24b86371156002416d88d88013125c1f386290a821b443f587db0cce0f9400983e300120c641d7850d12120f040ed857707a6196422e8f451ba60d9c46140098c52150424b83e70da21fac392866707ca004c1f1801f068e03ac42d800920c2188c6ce889107621b5c2768619054a019c22d83c107aa0f3a333d219092e127447346239036125c4844617906a149c7724573852637722b7c47108de318a1f3c56f0ae60f9c31e45d180360a8a2e7c01b07220e1415143e787ca0f9c08984868aef0ebc1e645679d5e38822acc989092a360a292c6c7078d1436294852712110d8669e822d1a990d1e295852710b50c6636b9146845f09942f3419f8a7a0ef418c902a80cf0eec30c86c28047067c011886500ce0d4446f40c987763fd2011c19f10ca032403388df0736004c011801f003223ec29781c59b6e07120cfc22f033d0c6630c90f4833f067c48e80090ab106c61ad839d0361067e48e819f11be0e7401180190026007c1ad88fb0a5a06c66dc8dd2833f067c466891d0ade159c2bb86930d1e3732033c5770ace15bc2b9806722920d1c1a183191162067c46683a1038203240d8836105f60c5c8b4874c836315dc2b3856f0ae645244588023002605bc1b682d910fd019e1a3819f03820f94011801307c614340b781ad0362019c22d88ec8a1b14341a383191162067c46680c90ade00646fa82fb0a4a0db42e7887f06c2085464a45cf8ace15dc13d868e8a4b0d1c1a1819f119a0e84064852506c20c5a292c7510fbe1d4c37e883f033e233406483610b9e17447818fb9123a149482245d1868e0d0c0cf88cd01921b5c897891c8b9f14340cf88cd074217f430c891d0a621af2286c34706860c64458819f119a0e840e081bd0192008c009889d04ee14341b6816f05f63ef41b0c3e307d219d433e83611239143644e88b1059a21fa1a3c009123a40bc2bb85670ade15cc8a48009123a0ec418c88b1033e23340e080c90046004c31e862b05b221fc6e0883f02de0d7c64b4319868e067c46681c10192159c01180130aee143448e868f0cfa36ec64d87df02de1d44803889d06323f6c43f450d868e0efc0cf8de1207111ae30c90a4868f159c009819f08d6083c43f88cd019215cc2b780190aee3a7c17d83470d2644bc48e86d7229217942e78d49045a34ea235c19f077e0704064856f0046004c2bb869308d6392c648446b879a0ec4235419f860e471c28640c9819220fc0a2819f028a0fa41f1853b0996159c2bb8fe920921a3a2acc8651fd223320cfc865029a067c46641d3877a074a285c0e50c2d067e0cf83e307d2107e34583618a72132a064c623083e237c064866706c2142c476436186c20f941f183510ab10d862b7856701460284476887f0bce17441b08cd28cdb3334613842f19a5199e33380c88c47032431186678366142c47685010ade0f942bb83e30d2e30d4675842319f1188e286841f11be0d6c5b586230a7236ba311c3070ace15dc48e868f0cfa33622accc271996108c66644f1872e225c27845518dca033220fc41f0aa203221aac355042a35022a8c56f0aee15442ac869308d60eac6e0455990fe15bc00c85770d263a7c1aa846b1a82364410a88b08aa324742b785670032004c2bb81b306d20db4466868f10fe3a7c107867d094e1a4c1218c54894f34b411b8c38883f107c064856f0ace006400985770dae46ac4588df51fb60f64059887f041e1a4c0d982151a5e090c621446b923a159c2bb88cd0d1e19f41a58d56884b1b04861441f8aee159c2b7857322920324285850111da178c34885cd1a250f661b480b28193019c47680c9102a05142b3857707c6020c264868f07c60fa4129c539098908be356853d1b5d085e1ce910c834330dc1188cc882ef08bc6524147892e152a064c3e507c6032209dc5350a6e23cc004885480cf04ec0d0842502ee019c0a341a187c605dc1f28cde833f002448e419b8b1642420a3c3e507c6051c6b0843d1ab9051e21584251acd04ee09d83e507c606841158217033e097c1298d45028e358c31f819f0cb2196c0cd8ec11add0c961488a4884a7085c20e856f0aee1a4c6bf414784a6051c6844253842e10841f18ce2842f0f9467841a187ca33c420d856f0ace179c1f1819f833e35942108d7a833f109c20e8d6c833735f420e8d70827704ec1f283e303363124626841d189d066e1f283e3033610a421a8d5e83370f941f18d65084635d20a8c33919b5001600486b30ae6159c1f283e302a2066c002819f0aa214dc30e885b08b621a43008ce71a0211c424c8c630ffa04ac777419f801205440cd8623000b019442a8537000a0f945b886670aa5001603285730ade0f941f383e307d2148c0028b670536121c31e82c116d208b45ae419b80ca0f9c1f48b830ab2141c42a85370a450546299855702a200240cd81510cce0f941f184590cb242b20cdc66700ca3bf442a415180ca0f941f383e3000a2db45c18b7116ce2dd4242803b0cb2195c5bc825316ae2dea032c15100ca0f945b88421083a019c5bc406580ca05441f383e902ee)) (q (ReplayFast.packedGroup 6 0x2f6c094858b04860a6e214860e841b002435886ad0b3a187c32b829a8417002400d86b10d5a082c2ce8eed0c3e18fc32b820d19562e3c5768b8b161a2e4c128873e841b0a4458d8b1715ce2c54094824a8417006c00c827d0252082c5c88bff17ba194c125420b84fa0fac025801b052619445c78b8b04a2017469941a9809203cc5c1801b0352082c13e820d171e0a4c5ff427d80362bb41498afc841b2e0c07980490352082c5bd801908820944329801b0afe0a4c106826d170a290471a865f09062c9a106c01b0f5a2e5a00cc01917d5082e1ff801b041a09f46558af7048a00b410581e284fb08340d4800915d6194c220812914da255c71c865e841b08340d4801b171e2fa45ff8afb0ca2162c0948243005a07e439987350e961c1c17b82f3078a00140258009070a0ff42b4827d166601d405d90f301e109f600d8b8f005a090c09480570566022c5d1843f0f922fd427e8694841b06a400483eb041a2fa45ff8afb16361944239812914e2256484c865e841b06a41f5800900360834205824504fa2bf45738473086e288c44785a1065609b213ec653088204a413e44378ca60fac00d812704fa1104321440b80362e445768b0d08e6110453443eb80360fac21b8b9087d70a4c1488b1c84fb134484c8956841b0ffc00d8cab15ee2c5c1228fad04171cbc3b5864500b638120d4c0090d621ab42ce86248013006c1c8838505423bb4004404981e62de413e8b83003608346558bc50b2209140d48bed0816006c655824503522fb4105869b0d621ab40248bef0b361892105c649003632ac1228bc500760e441c2828b0542078c3998dfd0e961ec4769869b16b610ec57b803f00de06cc23a80ab173e045415a82f283532f14356865704162bdc0d4828b0ac506a632b801b195600ec35681e30e5e06a43b582ad1e6e1912105c3eb0d621ab410584858ad218721f5c01b07220e1435690a8841b09f45c1801b07220e14356865316da10cc10684850cae23bc854820b8bba0e441c583eb0c82082c16185c704b63a7a320c005007e0e3c28f812b01763ca405545dd80de1902242cb7d0d9616a42198653048a1772106c005170603cc13e8b6d08661ac429086af090a1b0c3688aff0cae3e2c8a08b010582083424346d180362bb4122858308151b0e13e8b6d0d861b2e00d8b668d8704a45c180f3090a10cc32986b10d86260c3659141058204d2365c521020e1222361c2510866160c32b8b7d0817102c7694485803609b45b484330b06194c00d8391071608e45208657058a28a415a8b9315fe00ec11f4475800a00fc1c7851f03d6096c08b806d212a3d940a1901a87d71ab40d4427d96da03cc242801b07220e1415183eb04fa16b423a864508de29a41498b970f5a2e12322cbf10f5a2e7a23ac4330d362d6c5d48bf087d7006c1c88385054603cc1c58b8f17d20a4c237865114d229c420e865f17b6120c0ee427d8b12006c1c883850546193c1f5842108661a6c5ad843b1956006457b803b048a078c03781b30e5e1ccc3b587bb0c8a11d458b8e79007e2cc4057827d04b62e7a322c01914463a9412d8c0f04fa2e7a1f5c64f0b12006c3228cab08de29a414a8b0d0d8608ac12882e304722bb44bf83eb17091b0e78985d28c8b193c2c4803b05263d7a242c01b17d62e445ff86530b22091421984850b5a34643d68ba48bbb1644242ce9108173bcc3d840f3800a2e0c00d86b107221abc1c280f303d616ec12e857b0bd242ac73b85970546102c2b0848516da2dec00d8b6705262884534824308de11d457b8e79162d1216039801b0bba2e245e68293090a006c5c48bc50a422bcc12181292052250a2eec7ad17e210d40398aeb090b146c28f8ec3099510de14a8b0c88172e0c079825d0bd2196450d40f397061ac41c8838b086e03cc2dc84830cb2427a079c5b90a36147c37586c30dd6006c3588391070a0e2c35682670d960b1415180f315fe2fe45f68c090da210fc328888b0de229b2079c01b090a03cc5c68ba115f2102c5fb4485803632ac5cf8beb05260ad4322848481e7006c32580f315de2bb457e82b50526121652c88850de103ce115801b087e04a40798ba517220ad42d8805b1f1a41ea079c64b0df219e42cb85dd01e6121237cc01b1116229c14982b517091bc62ee86788dd72ea45c0448580362f145cd8bcd15e62e245e7840b8526102a21bcb830dd20fc4133822b16e21ac42908485195216d42cb863d086e0ab43ee8b688dd30fc42f446d180362e4c1498c088d97164c32d861c8d8f046434846c39d3a39dc26146bd808201ac0d180aa8d570014837906c8d4b12ac27e84c28d33001415382a3017637e234bc38d07060cb2348c245052242ca333c6ad0dbd188e00280e11b41000e75980031c61185e30b8c31046e32fa30bc251047230922e8c4ef20cd15de37f8557873645d229fc371199d14363c7921b0dc9141e27c83e986c60f9e29590ed0d8e38921f2c39706b20f1a1f1c3c31fad0f3e1238e7e86cb150480e4347877e373a18cc0e50541051e2a08146834313e4833413b86be1aaa033c1a1196901963eb8241048a08b469f40238d26349200fc5411b96151a00cc01b052632aa004c3910ba1001685680090046001400c80650276155a00cc0090c4e008a002c0090046396c1f386d500ca001428388f28027) (ReplayFast.packedGroup 6 0xeac4238871110614c442a872d0fca19f48d14855a0f221da177c2ef1b7d1e7e0f581e921b10bbe42a82ee8ea715d442d42ef875e0eac1778011003a045407487530f3d216e059820b10b521561d78011003a045407483ab23f221540c7885b8af207a46318cd5195e1ddc8da8887061e345a42ac3af0756004401081e906da392c6318c8b0eee1e8241fc67d10d520e60f681ef075a0e4a41ac8cf0cfa247a417c8c90cfa2462413c8190cfa201240dc3c1102b0ec46df4811848608b4620480f875a00440f681e9003a0c72405c17123851ff61a287ce8fef187449d47f585ca0bc444f47dd90d6180c42447d7814247923e7c5ef1f551f2642480d310ad1f1e1d085128f871ab41de8dbe8f7f31641878c5c8f7b234430188ce8f6f287c63b47ad910e19f445047a9904e19f442147a1910e20840a688488f3f21c444185690af21a3c33e8c648f1b21c433e88828f13210430188428eef0a541488cae8ee3210c468835911c50bbe17181eb03da0bac16b82ef1112221444f83bf202d1d4e43680cf108d1cfe17d915a8e2f1a2c7b446f98106260200ac015001603aa378c52f01a21ae2375c10703b11ba61e1810503ad00161e180048da30adc772469b875e14dc60f869b039d1b2e0ee829706611b0e1b190250d5f3634712469b9c0e18e48804695881213920e2c39b03891a262638e6909851a0e2558e6c8cf30e5c6e8400583ba00140ed4667886a0492322c09d01260092321c2371d0d1906017843500b6421231cc0bb008e00120e8c1dd06fe0742312c68b0f261e1a307c535077a073c60f906f03ba076c05d80048bbb16f46f385f1043d175e02f8e8686270c4c2f886810c4916fe02b90d28b2b3b1471f8fcc810f17c42df821c8053015c01480868af7341463a811f186914862148fc8800b00146cc451b800a3d9a257c005095d1426002920483ab00140ea44d1800a477a23ac005198510de0029156881700148a542ab800a0aaa1f8c00521d50fae002863887af00148004391800a44121c7c00522c10e1600287be821b00140864287800a0a1a198c00521e50cae0028e50862700147c54311800a41b20b1c00502c50b26002868884fb00143414273800a37ba137c005203508f60028e4c8467001470a421f800a0f5a10ec0050af500960028024841b10d48c040fd884e38cc574407b808a11241fe4049823e38c200cd0bf1f6100265c18009003209f4024807b175203f425d8bf108662f4a07ec07b17522ed203dc3850b9603f425d838b079a1a545da8efb0ad90126024838b03b901260048019009208cc2e5801b00f609bc13e838b15d62dac5c08fd513421a7c0ca8b7f097e2cfa03dc00900320124119827d0b96006c1c886af070a1ab41c7806904d606bc1968a33041a1a3c2cd82a3144239e41f5404984e6087c139821d1706002400c827d00920e2c0ed4049800a01ec00d86b1072214843578385167a012472091410cae0a8c243832b07d629a4591801b047a2ecc6558bd717d63eb42d58e010f4108f600d8385071e11c4239823d17722e441978c0b061e297a024cb3d00f6012411582c90622304432483130f621b2c6fe832b1efe2c4470c8b091eb612f4589432b807e3de2164c31116fa192418982c916e10c4e00d85f5172d0b263d78e231d422c92024c5cb1cfa00fc02442739706002400c82c904f908765c18009003209f403d821d0662087410fc0190b96002400d827322622e0c13e838507160f3434a8a370a1226841b18b6a843b2e0c004827d0032087431f807b00360e141c5838f00da0b241e6869506263adc19685090d5e02c410f86930f522efa189c545055a006c08a8b7116ce2dd43488e71161604ac59242c980f62dc42138b7480f70c4c03d838b1bc637a42e5840b03d60cac1f8859d00360e4428d851f04e60b240848eb70995102e0f5832b0b360c4c1f8c65f04390c4e6f4863704390c462d48c108493048407b423d8b42166c5e64233803608f41198b86847b006c124823d170909f600c800916ee1a8c5b54233849208cc5cc401996f200245c1801b0d620e4435783850d5a0c441f891b50626087432d82a3086e102c13e8019041a12f423a8cab17660c3c5f7447588ea134421a8baf061e2f42268c6ad1486288433e8293181511d600d8b89172210d42378a3a8033006c1c88385054628cc50e8019086a10a423a829317123a745c54475979a3a745ee4437800a479488b427d8816006c5788aed04fa3a5c580440b8036102c578824115d9102e00d8243049a2e1a189cb830012147c35686af07e246d428d914d000a006c35886af06250fc6002801b0d621abc1c2838f0b2a0c4e18986790af616ec1f882690bd10fc62eb86e8862715c4513431196f22e0c004838b070a0f3433386ad0dc20fc477d87c2841b006c1068b87172a0c445a0420d96aa0c3c1898b448417164c32d861e824b3c143b881248353016c83d40fd8d3603f2079c5310d7101263658b7d16f23dfc5854009809200240798045071644e487380aa81e71774004c049001203cc5c1801b0352082c106840b195634dc5c78b9115da2e2c094825100ba1edc0138d328817006c2058331048a288413684370f621ebc6fe8e2303c600040168edb15e910de122843717d62f5c32785ab0be910de10287ad17c5102e5f48bff15f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3a41de853d022a007407682a98c3224ea074c1150f521e8401181e905521b5438581150022007407487530f7a0b9446a849718bd1ef6424888f11121eb62978497122e150482d470b91b60b9444c46d5877611aa154c115235e0aa43d086d505a247d445246d5910a0b6c44442a983da07a41dd861905510efe1df883888fb147423e84e28bcb0bc43d6455380a6020a177c3a1212d0b8e90382eb05c62222011c115003a14d438583bd0046405487a40238e16008c36a8fe905dd140e281855285df0f1408a83710bca189c17745e58ae215a40f581e90bca019417888808dab362c385402380461b6436a88e10e161f0c1e187ad85be2292193c32706e1008e2b8857900451d4e3a987c8865b045419647a98022007407587a88f3f3634819470b822a1e7c38587a88c57238431588a48f5307b40f487a903e60eec15047a983da07a41d882a101211e86356881a8f3f04548d7478d916e0f4c46486030f13155c3bbd0210ec50f2e33a83ca8ebf38940e2835d0ec50f4e77d83d28ea7033c068888e8e8f07b40f78b7d0725043e1d9810e865f0bc43fc432d852a47ea087c1ef03d20cbc087832c8cd707bc0f4915887a7180c1cd81ef03d20d4471287630eca1f9c39287db204a243c1e98f0321c636ec33a8145118a0cd41d988f501aa224a301c86b073a143c40e83630c062174332c66b2049180e77d886b0a1e207408d88608a1f21ac1ce850f10ba225c8ba450f830215c42bc86931c1112d629481b0894f0a447a943d39b4e0f1a1e5c1451b2d0eae0f581ed0786408a1d3c3970732221a1b0c857106212d445f435d8a1e3fba195c45b04ce1162177c5710ad207ac008801703d202ac2f1826c852b07ac0f69016841714ac83341d38a7a074a0f9c1f30fea2004173881683e7201c47082e9111106b60d68885114a0b9c45941ad835a222416e889e835b0b3c16988e082770adc15a8c7a81230f0404885790ae21a4c5c04091902a15a42bc820b05de04ec1ae8dbf07560ebc1e581f30d1e06b414a80910bfa19943c48c9b0f7a05343ee8866852b06b42fe87a9052a180c41a8665012315c42b482670bce024422b84c883e70bbc09d8dbf075e0eac0d683cb06ba082c2b8856903d615e40f481b306da1a3c0f9878d0992024471041f38ad215e434785fd0ae200440f4801d07a603a405185e70cca0cac301888103e6233a195c8d1110607ce0f9832a86bb07b40f7835d07560e4a1aec13b05de07b40f783930ad215e41d783cb0d1e1eb40d6835d10da0db43a941ad802200840d6816e86bb07ac0f483608277082c1e6813b11420d7444f8601111d0d761d5888711420ebc42487e9113236ec81087d882770bbc1e683af07560e5410581eb03da15e40f4813b00ca02cc8da83a70fd21964162835d059a22d21aec35d059a228a1aec1e903d6019411585710ad2179c008801d06ba028c074867d07a50d760f981e906ba1d7c41f8d34874f07a40f58065045615c42b485e4852b07a446887a110d504ee177820b0ad215e40f4839507560ebc05987470276211c43885310d1e1e346dd84a707a504ee3018579031e46d409d85710ad200440f4801d106a178c1e980a501d104ee2bc818f236a172c0f5801103da07a400e85e10fd219641628295109a2184428883f09ea14a41e983a701d21f7c05086fb0276207214ac5310eee232445d84f50a820a542a48ddf21c51dde00881e9003a1d7c3eb80e907a6209c06787be8ebf0044010816f0ebe20bc41d835f029a32623afc1e90f4215040de882504ee1d7a3a3c8d110d6220c0c787470bc21fa4478891909ea150482f90f9103202844214747923e181448243d3852a0a4c63442ef84161d1c1e980b3075e0eac3bb879f05dd1e860a687a085df15a40f5857903d21a3c177886d052634f23cfc1eb03d21eb43c68293187608dc69847778ad20044010857903d21e7c725868f0eee1eb41498cb48eef07a469e877719351e861498c8487a71d1c1e9477785261e823a3c20b03da07bc3a383928ea71e84647474787961d1c0f481eb02ed1d1e1e591e5110621b43048876894f031c3f186fd038d0bbe40884a6841736fc177820a865707ac0f4832a8c3f10cc7bd432b9a7208e4696420b8756082c11585710ad207ac0f681e91c42179430f8887065632bc32a82cd058a228a195c88703d207ac710801103da00841168291059a330462d88a30caa0caa30fc1e903d6388411585710ad207b42bc868f0bca0c9433e87ad03e632bc32a82cd058a22d2192c1eb03d233141168cb084170ebc1d585690af207a430f820b108e21c4441886d0d1e19f4192420b875e0eac2b48011004215e410583cb1c961d1c3478864841715d40f5801103da15e40f4801d031e02cc3a991b5041603a40958cd5195e330468b82c318e20c3c15988a28e8f0ebc1d5801100420f2c725874711a2221c39b81e923f21dda192c32519611d1e2b485790d1e07a4619461f875e0eac1e2856903d60044010857903d21d1c443886d109209a4136879f1c961a3c30f88208e8f0ebc1d583c50ad207ac00880210af207a442a826904da1e7c1e58e4b0d1e219442d8747100a187c3fc486583d230cc426485b878a1cdc421861f11a11d1e06381368c3f15d42b481eb03d230740a68c871916016c30f86550c7e1d1c6464855875e) (q (ReplayFast.packedGroup 6 0x7be228845719d630d42378589005e0174094908483db0ef425440a1872e02820f0c5010e2d06b629c8624831f0d2478b416f80b6190a0a4c041160d045e3e1860e81d314cc35240e584b6045a065c42715d1029e2c88ffe81430d1419e4091872212ba00dc01b053102161238fca80470dac6d14021895613fc34a401d8a4a152200bc37f21cd004604881ed03de03a400883ad1276005c30c81ad021d005e1d6893b002e00742ba85690c3a17f401088b5114622a41d1852d0d761f643f391470db6407c45640218782032a00ecfe9002f471c407401181d202440f681e9002224ec1528d8f072a0eec1dc80c70f1a00744718017109d00763c680c70c060f4c00e82db05aa008417183430046220c3eb8770804706f406381eb03d2438c391872d0fca367c185830f0eb60abc65140218c062064298835b0d71007630188b5002f14c48dd90e2802303a4048802300420dfc00881ad01c900460f681e90542031c2fe81eb0022005c30c801d010a22d44548803073a14b435d82eb0fca21bc37f83c7068609a40c785e106b602ac33588a2810b07ac008801703d20b6c16a8819101a1ffc1ce852d0d7602143f286ff078e0d0c13480ab06b619ac402401d83da07a40f9801d0c060d9439b8343116a0b5444187d702dd00862fe81ed03de07a408780e5014207cc00e860307a614bc01088b5115a1cdc06382a1076612d43c6402183de07b408781e903e6180c1cd82d50196008444183b3053e1e34289904b108502862fe81ef03da043c07280a105b6032c40c83b9004102860f781ed021e22a405080a707260ee442540e581ca052445985e51005052616d82dd102d043e356918881cb07a40f681f30daa180c1d9878d01ca0b74196891e81cb07a40f681f30c060cb445a40218c32180c1cd81bd0bfa07ac0f490b505ea1f643f183430dfa043c781878d06120c343ad82af056234c432b8d2a803b07a40f681f307a6180c00880170042007448288a911f61cdc85a82d520e6031c3f1887706861bf46da87d706c1029e45a880301a21cda050c009010a22d4401839d0a5a0bac35d886f0fca178437f91e3031d021616d82d510321ffc1ce852d0bc21aec0c787e506864442011c5fd01d202442ba85690046031c05080a711c61cdc42788d50c3a039404240cb9b7e07ac5b48b83056a195c3a340858022005c4148807114a0b5c4398085015614b40f5862711b6125c65d82b51dc9029e14f81ed03de029a050c29f03da07bc05080a78d5a18641d340a1853e031c45285fd0aea15a44718737109e235430e80e50a5a201c15d82d70fb221cc050834306d6470445b40a190e615a42bc81e90b66063c33580a70cb622dc34788d309263552011c09103da07a415080910772213c2fe83bb11c61cdc07483b3116e42d43f186fd1e0614c47dc882911aa032c01185750ad218740a48031114a15e4347867d064a201c31f87f303d607840f4887305ee028413687490cb61bb410c8d4c81d302440748287075607ac00881ed03d20a5449d82a506fe0ee472782c2852b201c0f68dab05290aee0f781e90d761ad41d18675227622da011c02311c614b41ca83b90d760aec4274295804615d42424287812207ac1a383bf0b9e1ab41d684750da902160f581e904da178432d88d3010a124c62840e981220a54074416f86c6210a074c3ab03d203a40e0816f077611ac3d4416f81d207041d5801103da07a400e816f06fe0c720b7c0e903820eac1e281eb03da07a41628637063214c40b785fd216a1f8c37e90e3018e0a841d9878d1f720cbc420416f83da07041e283d3002200840f482a51b1e031c0b7878d21c61cb43f28d9f0cea1b8c61940e9875615d42b8856903d607b42bc81ef01d2180c1dc893b0c3a0f0c162828708eb195c5c140e983d20eec23580e8874f06b41c9429581220eac14a42e38022005c010801d0d720d9429588fa852b0b8c0f48df1052a1ea4287839b06320e9c1a187ce874f15c42b481eb03d20e9c178866f0ffd0e9e2b8856903d607a43378880865b0e6c3fe431990320bc448f429583d207b48d782a106fe0a52171c1ed05da0bac1d58dab102d07ce1dc83188123024444481f310da0b8c16a8801075622120f9c70b0e1e07cc0488371065a024444491fb110a15c40f585790d26331c159810718e90cb604888890ae200440f680170af207bc00e869307862e04692839308ea0edc1e986e083e70244444836b074e221c0f98091111245d43b182fb0e160eac15c888483e70244444880123f607cc1e1832c8e1f15c42bc869319b51c2e048835111111b562ba85690fed18ae019870f03f106b63d080e907561d4c315835103820dfc0f681e9035a0a84063870b0da918ae2ba857101d20eac31e87a103d622943158a1f020e31ca3a9c0e907561e843de8753109d1ef607483ab0f7a212c16e88668f7b03a41d587a10ea7400c0d6470b85ba219c1b289008dab22a41b2c52f0d710aa611682451a9503a63d487a10046201c3e1881707860b74401402380461e8415488db01d21f0c38587eb078622941b286d511c11c2e3ae87a1055203a41de853d022a007436a88d501da24ec01187a10552236c29388e1093e03a46ea80c70bfa11e428890e521f90aa607487c305b60bc415483c311650aa607483bd0f860aa41e191f48dab) (ReplayFast.packedGroup 6 0x95402ac1f31a1d01266ff841b04a23f343808e2300ae3b6a014cc9100aa31d40248cf90052331c00781e5196500a686f8c35023a00ac02b8f8303ca012c6598c6704860a4405b802901ee0ab47c0825d19b604647d287311f9900a605b802b0e261c543868dfd0e0a035c0fa814d00510126682805518ea01842cb8c91024201d42da8137009201c4663800f045e32ca038c59700e10126648805518ea0184090813700ea16d461a8135005610a406c8cc7032e06ec66d824d02322d8c024892d0e06156c0da8dfd024d06ee12e8f90832f015409a8c3518ea04846488d0f032e06ec4968cb31f0a06da09bc3ff083611542288c351a1e00ac06c8197198e022438187011bfa388c20284030ab60fd4093c0771c1a133466d8cb304823dca03ac0551e4d01c612f8f86809310a402440559922049c038806900ea01cc64e8c3519f2331c0078cb3005604e40c68055001608dc8578d0f0672336c1318f91237e16d41838d1d029e1c6c7434127824e32cc09b87791a1d07e63cb8cda826f049c65981e5026e33e20f2c0511f0504de0938cb31d9630d42668cc7046e32440cb802b00b610b474741279a0a32440078cc7024e04dc6878ea9186a04a4846825d19b6046425d8c9119b60c3461a81f11a420ccc7db892900ba06d47398cf8826f32440078cc7024e04dc0dd8c3504be011405641bb89da01f41218129087e065c4a4892d04ba06ea09bc4ed1922049c01b841b08aa111c61a8cf9048604a40cb805d0a42428c32687031a3a34646fe87d50582195412e854f19b6249c49a82d31f49049e2dd81eb006e165c08a81271a1e04dc20d8455088e30d467c8243032e0174851864d1f6e347468c8d210be21954119861c826f049c6878137186a097c0848560826f045401b807d048610fc0cb8137011e3bb43818d191bfa066a093c11508a23aa461a81370486012c7768f831a3233e42c58293053504660cc81951a1e12f464840f58066336a031cd0f097600ce34f8d20802312dc7cd400f806633e40f28c35001e33ac86f8d131a0a194c0088c750906347415a8063022a04ac3488c6680c7003c67581e5186a00cc67c801118ea120c68e8d0521be344c022844900de07c410990d7056210f4687401183ca30d40198cf9001e33ac86f8d131a0a194c224822d05663b1436381210e7a319c3a58eed05e60a4c68c400f9a0a004463a803319f2017c0088c7503ca30d40198cf9045a16c4325800f0aba319c01f812b1e7e344c22782ba801f192c007801118ea00cc67c81e5186a08b420d84330862344c68785b90bf63274031873905160a4473c8c66801f004463a81e5186a08b408a8d05024e319c01f800f1d31021e2418cf8801f004463a803319f21cbc3b5800f00bf120c68e400f9a0a004463a81e5186a00cc67c822d05c63a1c21880631a1e003c64e401180220484682401183ca30d408c8c67007e017c159803319f201bc1168d051cc6344c2dc844f01ea07e486a872f0e661c443a5824905e602d431f86511a3200442c98f95010e0c0c01241f9806633e40f28c35089e16e4149908f1a3103d6682805f01ea08b468e84890c96119439c828b052634642c986210cb6349208cc591045a0a4408c80b70c5611c468241e583ca33ac18e81f91a260794675859100b608b46828129055e190485e8d1d08de0a2c75e8d1883f307946758591005a10ec11f41e580b600cc67c822d03ca344c2d681f91d0e3b1468e832f890631d20fcc02d0e761dac6fe81f91f5a066c20d8c671dda34620f2c02d00b600cc67c822d088e0cbc19e8c75056616fc38187011bfa1dac0cd81e51a32156c7768f7718cd0cf60198cf9090634141578d1c865f00cc67c84470b72016c116832f18ea120c6828d1d025210fc7438d0f0e8212f42fd870719223fb464e432f865e343c21f8d04865f04740198cf9088e16e4016822d097a17ec6488c9d1fda06343818ec91bfa347474d819b0caa346218ec4351a0900ce019831d186a10a4682431d80660c74196cceb083a341218ececb063900ce196803318690cb6682802d064b04a406c431d9a26161418e8325186a00b411fc23f1a090c9618e80338066341218ecd13084e34120fcc02d0b0a1c0439787af011607e417485d286333cec6754033845a00cc7e18d1286173c6c7be4033845a34a463a80690066319c01f8f1902561cbc74c8ceb08aa3bb47a08d1904ce162c0cd829319b600dc0fb8c91061e0bde2608d20806708b47988d1d0aba33ac22a8f57006616d40cd8f9d1a32348432a8f9485871cd43ba8f3a857708b416182f700d602b4055826703460aec66d42f7845a0bdc1338e6f1a1e0c2627483f514790bde0a88c9c858708b403782c285c708b47988cf9055e30d4037864b0b620454090812718ea319c01f82b119d63cfc689844f05873d0c055826719b60b0c162c33919390b0e0d182bb8dee3242158c06f03e2084c86f84491a2602b405585850f4609ac0d3806319390abe09481a9053f38fc0b74299825211048518f3919f10a561158257053a331c73c85d718e90a1e2d48647045610cc74887b11bca160c30f8f93000200bc6598c3504ae1e8c66342698d3e336a10cc46f0c8e16a4219858307de17b43b787731c461eec3a284010c16128429485d083e71a8c66d4125824a0f3c63386391921))) (q (q (ReplayFast.packedGroup 6 0x22c38087111a0a31d40188cb31ce601e4687804d192200642ad8794809b07a40088cc7009a04f401280b50566092202ec05119f20044663848302de3472028c031196607a40088cc70476016c0018ceb005e0ce464e805d0f021c24028808b1922013409e8385023a31d202ec011011d00ce6f2803280b3391467c403380060c62018c0330023000c675801104be30d418e800319d6004412c8cb300620164648800319d6004412f8c35005e097466d8259196608ac0f585bf0b8a31d464e86391a0a15746334059800633ac008825f186a097466d82591966341402e8435010901462118b6280233d8c61a800319d600446488d05086a017402c8cdb010a32cc0288073099901466828f6300ba016466d8c35049a0044648800319d610d40428cb300a204d44918f85036901766828129186901667b18c351c1a327402c800319d610d40288011192200e404487031bca3a14690805d18ce35dc79d8cb280bb000c7148cea80a33d8c61a8011192206540c68cdb1c1a3272008c5bb0022461461a40119a0a000c675807d005e10d40288c9d00b200446598f99099a3ebc66d80731a4206442bd858d01121c0c6f283f308de11c468c8f7518cd00461218d0500a2327402c85bb0022000c6758435005e16ec08f808b0e0637941068d1921563492028cd050b7607ac0018ceb027a383403b822519b61334156824d1966014467c8e731a1e066402e8c750c724024633405d800633ac21a802f00ae047c333808d18ce1c0402387111d7e0092028c077099a32cc7068cdb049a000c6758d05086a00bc03e81eb00ba04942bd808b00633d6c3814011a26a31d2001c031186a004468980031d52331a001c0030022344c0188c3508aa01446b98c9d001e32cc043cf9902a101460088d13006230d4027c2650093003c65940318006004468984bd006232cc7cc8d0f19b6130401bc6a11a4100c6001804f0022344c0188f8319f100c61218003097a343c216805d07fe00b40188c9d07ea064c1084031801e331c00180111a2612f46878e0d19b600c417b4033801e331a018c58f005a3b8418782471f69004600184c11a420044014c69d1a1d004625e8003809233e40148d131a0a194c21380291a2600cc65980510022000c63a8069006e114c02a84bb1a4216040248cf90b5600c42e940558456093c0fc4031806632cc2d28011006e114c0018c7500d2014464887b10f5e1c6402a820f015e02b47738307031604ac64e8c67027200c40a74055802200cc6598049010e33e201bc0291a2600446878033196601541ea8036811f3914663405580aa344a043c2571e32331a024c0110066161c65940378d3a3482008c00318ea00a46898c91170230d40158037009233e404384431a1e12e40084087986a331c02d8d1304a23414094808b0e021dac3dc805e809330d401b8cc70052344c648802b085e0c9468240378052344c02480371a3901260248d190052344c0198cb3000631d464887d504aa336c0438251085e16ac8588b62809300cc659800318ea00a468980491a3a1f5412a8cdb0d3e01ee69280718f323482024c0291a2600de1288c91005600cc65985a90c9200dc38387b51a0a110409490a30ba633e42c08de31a42095466d86a30976343a01bc0291a2600cc6598c911a0a094401584410252428c0478cf9032a3e8c66d4033800631d40148d13192200dc0078245198e00cc61a80711a32167402487b11bfa078c0fd828b1a420c4c682806385323472024cd1300f630d4689824500c6120c0244071986a003c6638d13048a00dc327819b1bfa1ec403185f50b523cb468e406388823412019c00f198e344c2c280330e6637f43dd87b100c63464327829300e201ee67c82051a0901c668c80730b8e120c22484191a3a17b432f860d0d66349477d86dc80c709142c2859d1a0a3df403d8cf8806709147d681e31e7a319a001c0291a26000c6598585048a00cc0318c35089233e468280cb1d123df2031c0330836000c659800f198e00a46898245192200dc08e85bf016e1c0c3838d191bfa1ed42ce81e303f60a2c6908313009334742d486490be900ce0018cb3001e331c0148d13048a324401b8049055a0adc68e80711a32193c0cd8dfd0f6200cc61a811d016d00ce0148d131c7a336c0318cf90f5600ca031c5ab0bea10ac03140b78052344c0018cb3048a324401b819b0e6a1c1c327800f198e16fc7f6824b0886327467c8fa11a1d01c60018cb3001e331c0148d13192200dc02482b71a3a1704156859d07fa002c6fa4049809230d408e80711a323bb463386c700eb194c6824071848a193c0cd829320fd012602280710092319a038c6c70c9e385c68c4049808a003c66382451dda3464327819b05261ccc3a582f3022a3a9c84a85a101e9000e0148d131922000c00080310056319c61a804904ae01b46f190c51d3e33e468c85c11a3a18bc6ff87c508364372001c0291a26000c61a807104ae01b46f18e9f19f217040308d1d1bfe106c76d8eb10efa319c3e090c50c5e3462038c003186a00a46898049998e3b143a0877f0b0e33e40658d048007169402880291a26324408e8251009206540c68cdb193a000c6638ec50e821c1c83a841b07f9000e12a8fa300ee088474f8cf9055a169c2178002809309442ca8cc71bfe012467c8de3088a) (ReplayFast.packedGroup 6 0x20c4c7405b85fe016a092cad315b904862968146823f3ee48c6873e823b0e5c0a68db7038504661a88357069626fa087cccb19a61084666410d873a36e40ae40f58a6a1b22072c5b70de5035e1ce8f6f0a520f1c3508fe7203d032e1de91d0816f1be455440af82564592056c59b0be600c200cc0190c71024600c8644811f00642ee400580320012046c0190d95022e00c869a81130064355408780321a62042c0190c4501f600c851a80f7006404840798032142203bc01909a101d600c843680e70064205407180320aaa036c01907e1018e00c83ea80bf00641eb405d80320e4202dc019071d016600c838480af0064086405580320cc2028c0190621013e00c8162809b00641644049803209f201dc01904e500de00c826e806b006411940338032087a018c0190439009600c8024805f041c8e240298eee0f1a00cc5710af21a4c00040118786043a007c2032149000e81284f31be500060088d13000633ac00084331a0900060188001186a000c675802f00521ed438385bf18ea003c66380190022344c682845d0906018a014c0111a2601d401880111a26000c6758ed31a3a000461a802f0b06174c2d58cf91a0a04a47c48057065d003e0018ceb000230d401780111a26160c11f40019a0a000468c8029198e003c65980111a2616b4018800319d6194c7808e6318ce31d414e8e78800300446898029198e16b4018800319d6160c32785d31c6a1ec43d78c751bca3c6467c8d051e3e00043d1805e805300c40018ceb00da00a42d38d050066346423785731966095c74f40338022344c00c80290b5633e42268d0f0b5234740088d130d3a01ea014c0111a2601d40018ceb006200446898ef50022344c0018ceb006a00e401d8c67192232cc12b8faf218a348468c802904d100c60198031186900ce00882511a2500c60088d13009a00c468c8037198e01b40198d1d0456004468990c50b3e010c7e78c67041e3a7c12785c719b633e400d8eb1223e0af463a4037802208e468940338022344c1288239049e30d46638eeb19b500c60088d1304a208e4122824f186a331c6598cdb00530f5469080190022344c7758d1d006233e42268028806334140088d13000608646754019803230d40018ceb0022344c5a687b10e06000c6758019186a00bc0088d130b06094476985bf1a3a31d42418cf91efa341200cc00319d600446898031198e01b4024801900661ec476982271a3900ce0018ceb006600c4663806d003206bc648803900223b546894019806600c466380111a26095c659825b19b61a7c6908019097e3242019c0111a2600c46638d0f0066096c0f940339a1e00dc02480111a2600cc1848f6503e501260088d13009201361228cb2809300c4663806d0022344c0018043049e015466d83d501ca1322019c031198e01b40088d13009200cc1228055008632ca019c031198e378c02484ed0062331c0088d13000633ac12b825b1966336c0268c671a0a194c0278d1d090631d409080330f16128c237869f1a4a01c468c404f8022344c329800319d616a476982871e7e1ecc2368c750e8a048483384a4809b000c675855d1a09012668780490062331c12d8cdb00221a8c68940498062378c66340378022344c0018ceb007e010c63384a7196500c60088d13047200c467c8d050022344c0018ceb0b060c2a018c00f1966004468985ad000633ac0268c75090600c468e80490c9200da026c00319d600446898e631a0900c60078cb3006234640088d130b5a000c67584831a3a192476987af0ed60a5401bcc671e023412018c00f1966010c0f480111a2616b40018ceb0b0600c42e987b10f5e37943b5841718ce00dc67c804904c2336c762833918ea327409586391c3e32443b68d0e80930044689800319d647840958d051cc631d201bc00319d6004468985ad0b063d54018c0110c9e344a00cc0111a26000c67582c31c3100460088cc7009200c40268019186a000c675859900863db467c80371a1e115c0278c9100a206cc1ea80af0bce348403485b51d0a31d47458d1c80a3006461a80371a1e3dc464e801102a2331a027c019186a00dc6878f71193a00440438cc6806f013c6488f99006d013e6828019186a01347b68cf900620044663800319d639143bd8de51e5e11bc2388d1920e2319a01bccdb009a3ebc01b40318062013600c8c350022013c6634031883600c46598599009a3dac67c404d80060cb200cc011198e000c675804d19b60064211843919f2343c0078cb30b32112a00cc011198e08dc0268cdb000633ac0088cc700a201cc64880771966098c02c805b0032162402e407780b61644118801880e7013466d8011198e3e64024405d9e42346202cc011198e08dc68e8051009a336c0088cc700b600c46598f9919220a7c76c40518022331c0248051193a013466d8011198e016c0018ceb005e3e641318c91031a08dc04687030e0237943b58e8502de348468e8d771e42319c2d18d1880a3013466d8d0f0022331c7398cf900a200c4659859904c608dc0b78d1d0b6a3c842f38d1903de3412028cd0f1ce633e40088eab198d01360088cc700b6000c675802f0476014402687410e0e1dfc849808d1a1e064464e8e7300b10146001831d19d501360088cc7058a0044663805b0476000c675802f00ba01f40288cf90af6)) (q (ReplayFast.packedGroup 6 0xdc408c916e821f19b4022810e805b0c1c145857d041232d40fe80a7005a33b42298c36848b0dc408c8cd08483081c8b69106847f156467e423b823214fa11bc2db05e226ea119c49f092e2b12118c4f9125d08be10b8345125108b6194898b20cd089e0c38051047a0312073c0df01cd0896379833481cf039c0284221893a47a210fc519018908466d98210843b12c433942118bb613920c1c183042108661c48297047908460be8024841b08341dc820f82220152106c381017905568318387030205540364205a03e383c7cf41178786045a101c4cd058d07ee2a0815c83e745e43f641eb8f0a48520e7c7251835071e0ff8d8e800b14dc002401d803a1bd20d9c01d0abd057e00e87a682bb0e743678d8d22e9051e2a2905281831fac80f401d8182150400e83e107be41ac0af4075876201d2060c19511fa06540d9815d039e20f446e801d0a5e24543e388cb0182414c48d40c1832a073c41e815d11ba007429787c7119618040a380c7018106ce00e852f032a057446e81cf107a0e6c0de81eb123601fc33c889b11960ecc041881303e61d8c3b281b30e4a1f6c2f7890b038e1aec10380c70bfa041c1538389050204aa0f9c195039e20f400e815d027223720f5c01d0a5e06540ae88dd039e20f40f587250eca07cc44d801381aa004a0f9c19502ba23740e7883d24360f9446541eb803a14bc0ca81cf107a3ee483c8202839f06540ae88dd039e150c48591c922d6204c16d88ae839f06540ae88dd003a0d4435786ce833743fc0b1415da38e065400e881302ba14bc47e415d87be0f840ca801d037a057428a87230106232c17788fc82bb065400e8543121643fc41e808311963ee40a687270e420d7c80c88eb024313fc204900502e2047a060c19505ce0b74176889b115e376443e40ad840e3faa00ec121032a218c00e83dd03360304356853d077a4154815878f1b121a04465883d06be13cc27d890b11d612ac0f78523015a103c1b88d50818304840ca891b10c60074060890b09e6150c41e8d8907720ed444d88cb0d9e19f43f588fd0fb640b2060c121032a066c431801d09da023446e8fa9107a13ec1b188eb1f520234255853b1fd203040ae84c506e239946ad419b832a0484431819b12360ef400e84ed1b1220f427984fb1216064c475419b8242065443186b3011a1b8200cc3c100324402095c05103bd0486090819b003a13d4277885310be04ac25591d48337048400e84f9103d053e20a84e48243048400e84ed029e066c27c88450cf63b8c2558fe91cca139a0cdcd8b003a13e427a8121029e13b44168193818241220a7c14f09f213bc6c58836829f13bc4884121803a04840a74017802e36220a7c4ef09f220dc0a788f682433ea400e84f90241057e3f586ce818312ac0ac8169017a030402880250822401205ec4ab0a7607640ee81d100a20e2c05e41219066057c09088230c12066a090c1211fa61fea0afc83302421fec2a0852907c20f741ef848f105a10245b785150fb21bbc0af41218a8214a41f083df1066125c090879b16e6145200ec1fb1ede00720afcfd31045057629d84ab03d5053e2948df120a2031c0a78894803b05740fd801d241223da00ec1cf011a057c0fd85410326239442289070a4e00720c9c15f03f6073c10281930a820f6c1f083df041a07cc29385470f361e7428a875d08ee17f40f684c1097e2f1a0f9c8330a9a1e940f986ff07ca2302106c20d106607cc460877707c908362938497041a07a43fd420d8a8200761b1801c8327057c102814503f615040e7882b11ae08340f988b906be064a106c49703d220220c9c52707b60f841ef85470f361e7428a874f0eba0ddc1bd847703260c5a102d049039d057e10681cf02ba08140af904921fe2392106c3c5039e0574102815f209206542808c6c840b362c48841fb839e05740ca890b03f608148218357107908160ca890b03f623741a28fe91195080e465921b113507ee0ca8203040a37540fd819512360e741e387630eca1f9c3ed816b119637143674205878a07ec1ed8205041a05ac0af84bd06e2332a106c195078a31b2102c1fb078a0f6c1ee820519e2338c6888195008e1b9400085c30982138434981ed03b2395430c80fb0195081625e83db07ba337c26c800083f706540fd8203811a23720fdc3c5032a4124370820303f620f2101c5011a2107ee1e2853b0316444c881837083f313fc73641d383a614f43c981ec83e705ac0d681d283df44041e08dd52092006600c81da83d713fc26341e98a7a041c0ec81d120de036c0284157896606140ab8d26839f065443181cf032a419c43141e5873a45d20a3c3db07be051c61141e381f607620a7c3db07be053a07dc10101f6009200ec3e107be152400e879b06ee14520e7c52710b1073601d81cc837736e4377408d875e0f0404641b5842a0d020d9c3e107be150c28a41af89ba00020cdc3db07be14b43b086ee833314d436c8554832f1f6c3928f030796367a0cac1951cb500161dc872b01be073c0738004832b13f40b141938bfa19d40f64191830227920c6c3f920d105be1b186f082c715b4000415d87c20f74812854309a5054620484e5227a244c25884b30cb2404402e83fb00b1053e3778609028f1f843c1847a82730d8c712413788ce0092095c40910bd04a630090b4824f) (ReplayFast.packedGroup 6 0x13fc19541f58d7e1b0410e84dd0d1106be00c8329035e08fa0ebc4ed1b39006600c81519bb6001a0a4c6630cc2122c2c984090826179a05dc59b066902be35685391eb901f6255825280d3075c0c2812b08ce089a00cc0190176001c1d6814902a201f403490ff015e43c415281d50cb606a627f805e82a3001c87f815082b716dc7564151829201f403480bb000e0eb42a280af015243c402082a5054207541c683350d7e1b7203ec007003213fc03e41498032102405d8007034a315c0ad81511e1a05240104019800e07d405d81a9075a30640ea8019035907d62a28007017606a436e8553075a07561e090ff06e60f320d8c5650bd506a687f80b08323102427f81908177001c1d680bb230d01be035806f200903ae15380eb0c3906962048eee8323122c2438ead08ca40c205dc0bb000e0f240d781da82a3121c23391208177001c1e480bb000e069436b820d07920644003836d23e2054467e816504560a2c10081a8834b001c1e480bb000e0f240d2822b051605941008559047e06a665581a904ce011467f8f5319c106a660c8c2d0096338421c8f10834b0834003819186da00520b2c1db030a016205dc3ad2202076c0c2816500fb440460c80bb00fa012c89f417d896608f406b4165813e098410c805101760a820a8cd0b20cd04de8808006824b30fc152401582b6315c00a919281ef17dc31e40eb854e167c15040d78a3e19c41c940b58a52149c54a40a7a016088c6564063896219c48ae803080c3141434a402b85f605348ca4007841a018418d802b000e419c27684f901ae24aa030c20d024a001c3c791f10056018424b822109fe419c06b84f9138d01860928d0680af125474040398a720782016c459008a1182015c10f005a001c092827f0056133c31b80390836102467d86630916092c2f0877b026e37f40a980b500ad00e6016820d000e043c092863700c2186401590b704fe0ecc87b822d0a0212ac01c816509921314379851922e1018613f83b31b7a0a8c35b865d002a080a016c007024a1e3c10680070056043c0928249055a09fc2048cfb099e106c125877d0e2a018401684ab09fe3974767402d899e106c2048cfb04961e0438487430ef637f413f82ad076600b489682bf1992029c7e38f211a2900b631d84cf0836102467d824b0ef637f43498063005a1a0a05ac3070516009c1039151196a30dc12181f480c30ecc15182a70d6e081c0758c77016a018407b4125800e151490e8f34821f043c280810f09fe00ac00381250f1e08b2092c545000e48740878f3509fe0922087c00701ae00ac003810f1a220ca4092841b0956102434a8cfb1dba3324722877b0f0237f438480a7026f0dd466e834d09590496015810f1a221a0c194410f800e259c255802b000e133c2a286e50492106c2048e6d0d2a33ec1258edd0ef61e046648dfd0e12029c1ba810f19b9029e183828b045607fc65a80a703ee06a46768585186e3b2c68a410f846a12b202fc40900a63bc404840398956138c2098a5300f500ae003802b243600e427684ff00be151424b8f6f0249017e6e5854c8073151490d86e10956344406b803908121a547368185030e043c34686850de6017402f904d07f20162087c3b31a461a7468a85d50bc21a4c1ba830103aa46a409b848681af12ac1d9816502a6060483184e700da40141c382070b86089201cc5450dc234446858d06805737ac10680070a8a1b943c791f10956092420d84ff08121a547368cfb1dba332480f82f100561fc424b86ff01ae2b7a015cee505d63cc2008cd871cba01e2004c27f0021001e106802b000e0024006c4ff095610248ea818304760dc408c8245012208c400683f9227e116466591210cb615ba004c00709fe12ac20484e30d2a00ac20d916723aa3b740c1823b06e2046465b8091092e3334722802707f21dec7838cca800f00ac1068007001224c430c853907761b24343868100f60174209848b032209140a88371023212ec1108cd5199611bc4bc4009800e002401591670956083427680390c3214e41dd86c90a461a1c340846700f6017420984e3200a3b742db805103020dc408c8cd3021e333466a8cd7196e15fc84d41518916064411d4039849e47c41108480800f0544015863f041a069435986190a720eec36486870d0201ec02e84130916064411d824506e204640be84bf0976333466a8cd71912332c2f6841d08de00e40038e10834b0544106893082a313b400484ab02a20ca40c09005082610541268151041a0c6c27a8985036225c20a8c4ed0056054430c853907761b24343868100f6104c802818106e206920a8c02b041a459c0a8424f89ea25da0d2cd0b0232333a0c1c371023233720bec497093a282c553835b07cd05468f885410d9e1fbc3c2854b05b6474a05fccef19fe10842178ce1008a30b2048c40902a2014408580be8057133c2558f35049e1404124841b081239b434a817d1706344467d824b0ef63794128802b1a461bcc73385b70a72148c233809103060fe422f402b83161a8434e8cdd1a2a069c0d2836f04ba30dc649822b199200ac7174251883615f41fb8ced1d261f4c61b81a31925093629c824d0a45093e2a281fc849b14e42328467006a013c263424b880639142008061199216bc63b8f2d1a3d09262ac8d06848f2594740898283fb)))) (q (q (q (ReplayFast.packedGroup 6 0x1e244ca4045808a149c0038497006215040238927020e07a40f389910c520e6c1a8919e808f011c00c8f4a808f102408381a503ce084431486310c66061c055804900b60dc408c8091190101160038495092e00c42a289351376011c37389e3008a02143b281bf1335011e4dd803103d21ddc04440318062011c04989c7157613dc56390668127001c0188047158e123c0d089c4806300c40238ac7000e151437080850342271c24b892a8063011c2a280b10dc213fc04940278812041c24384671b66106c6bc91a1006201446a380270132036462940b1808e001c4e389cd132606fc06040578c66015a023c047138e2a1427c80b1003225e41688a64816307a41058a06808f001c023848f092e02c405ac527034101261db80490d8902c6293892b138a041c0f481a503ce264c31480ab019226a483c90210e4502ae0eb802c808f001c1198047158a25e424d8abb014f041c0c84047891e12542938abf12fa041c204804703ce121c2de85db08f9027e3008c22812713e468840678a56149c4fb403b8076074a02bc0350cae07b2022c2dd03ca278a00dc3b30bde029c00d4007800e02ac0338019008a015c1ce809f0125015e4b682e514b50116058852900ce00640558007008a015c0f5876880af0b3c02b40b18156019c00c8007008a0276167895e80cf02ac0338007016a07ec04e40a783fe0dd204ec9bd069e15042a587a50dfe389405380150139019e083800700de47c403340ab800e2b1c24040078156001c0588019008a25444938399013d02c60f480b109f20fa490489f6816326442958480815702ac00c80450902149c65e40ab820e07a410280ab0082265a055c52b00cf3b9431482b5056e122c6f48c78800f001c0208a84800f001c022804112f1001e0f4800700ce001c27c820a800f001c4e389a90a4e15042a5879d0e4a41e44c981e9008a24aa003c00700fa041c05580b1017a019e503852700cd02f61b881190a561b4463e40b1a436051a055c041138d02a60068182814f0f9410b8a80813f13e41b18f0a813b085c4fe4093a39a249a048c2b31a8502262ab82dd1335021600a818280fb400c003401582ae005407080db01f601440ec401582ae01f40f1805101f6005203ec3b502ce072a016c409020e02444a3802c80df439c3758389030a061c042903d0399019e27c801e80cb41bc05e40458082011410289c6808b006402240618f1e060a02fc2d11365015e4af82171249011617282db14aa01062938480802b07741c4821f03a10046178908905ca2962006c00d002a10242a28f350dc206a432c865b0baa0042006c371023200542a280190082011437080cb01de4494006404580820dc408c80150a8a00643739057019603bc62e816512d6255404f8123184d01060ec8015081215143728947090e119c02884ff0059005679a8545002a011402986e1076e076408880ab0086010402f81da808b005479a801902320dc403080450cb60cdc02b80ef047631748928cd508e632f202bc1ed015e147423f80e509d501160308111002a0064022805721c23a32030c01503b1011600c8de9082a015a00acf350a8a061400a805900c2014c37086bd008a01f426b841e80c30dc408c80150216006419b808901de44941948a44802b061c79a8545002a014c37080ab0d7a010c1db81dd00bf0e1c86040158a8a3cd437081870032016c02b8659128e122477b84db08ce017c12280150651017e1de80ec80b737a46fa86330915015e1b8895504d609c402180aa803337ac00c40319bd2480200cc00721fe00640a8401b8fb602fa00cc019000e006c029803109fe015a018c3c1016207fc1b3803100b6061c05540578956014c02f80910812196406b4019800e0eb40ea8057000e00640468a4480af001c1e09101003213b41948165013e0fe489f403180821a5c8a8401b8036018401885010c6a015c1248cc900ce08e468a40578062006402b4061803600c400c80070a8a140424686dd0a72078402b806f0042019c03080a700ca068c7a6807c80c30eb41e4836900c101be2f4855900dd018630b8093013a069c0be806080cf006c282840900623984033831f09c5019e28e8c6e803700c424684ab003600c400c8007075a133c02b8cc90492106c20484ff004239b467d8d111c861dec3c08de50e12019c1e88373040e08241918f451d5e324c61b8f331a29019e20d8cb500ce0aa479d845519d9006e018848d003501be67f82391975006e0188019000e151436e84ab0a72015c03783c901ee13fc73683730f0e186c00d856680df12ac09b84ff1cda05dc03780a882ef402c0bb85b71f7d04de2f480b1201503de2f480b10c2d035e72e90868153421c05440bfa01a073a02bc94f128a252c29380568063001c1d680311e49021e358919a80c737fc87b82a2808f10240f381a51b6603da018c00707820eb41e68137000e0f040b28007075a04dc1e081db030a0a5c018808706ce035c2a282010542011c02584250db900c600383c103b6061487f80190432118c0f7831b0062027c133832900c6136c11f40318032001c23181ef06360f040ed818504320a5c018822904ba37a403184ab03f1018e2ac80bf048d00c6003846303de43fc1c683ad0782076c0c2821904020a0c1b3826d035e10242ef85d900c600c40fa82a50096) (ReplayFast.packedGroup 6 0x186480189990a5e0e6c8c5917506ca07143b180c7028a1f9c15c82a7204a0bec1c489db1382041c1208068803727241ce91750eca006c2858998805b2724007c2cf137100160028f23000a003c49982df13bd003e8e38005001e1544499400f800a27244ef802d001e400c4cc8deb13721e7c2ab400f800a277c17389ac800b00b481b802d000a003c4e589af13ae00fc4cd83511a1900fe00789cb135e045c16789ba801f003c01f89a905a626ca01fc00f05ce0b744d3400f801e26a47ee82e91255003e7ee82e705e22492002c005001e00fc4dd89cb05aa269201fc00f000a0112007c005005a003c4eb803f0e564124837802701be2774028815900d900fe4e589bb133614bc16d8935007e1d943929213018e015e0838132801f00140078057138d003e002802d00c2003c809805e801f017c00780a51b6100167ee806713ae272c49a83510de200144cd4067800a3f740338075138d01f601b813080cf00b40308627001f003c03384910b9a33fc03e85b7000101f61dd85e31f2a186c07a400f877609fc0318fdd010a01f467085cd19fe17a40078ca90bc616ec2dc823b058e33bc6da8e4f08464544616400f8776186c007408589221264496407d938a0bc4496406180c200b2033c9c505ba26d2022c045133a0bb44d9405f80be26cc11b892680bf0b7416f892a808b0b7416c899e805b00b402286dc805b01144ea89e113be18048d28ddb005901160168067008a275c4d5805f05d224ba02fc9d705a63f744db4045805a019c022805f135e01fc045899a80cf471c03389d7125e37ac16f89b680cf471c022805f011624d4296899b193e0344391872d0e6e1f9c3f285fd1b3e19d41e09101204a374c4ee89c302ca476c074405f811601148e38deb00be0b7c490812922d21f6202fc927226e2642022c9e3238e24dc6f582df13790106092838d017500b6020806700be278402289d92026158c016808480bf019c020807d010e27244958089135237ac02f4089800a0b7c4d9408780fa019c02082f105ce24cc49282dd000a249a03ec067008201f44e489c7202618042b1808480fb019c03e8040810b1b7c68d407d85ce0b747ee89b92026269a033c0411396277c033893505ca26bc00282db1375019e80989af059e3f744dd40418082275c4e3806700eb0bc449740679fba015e16e89b68083015c03380450082180429682f1013e0b9c49087e5124a0b74176873705ea1bfc4938923018e37641174067939624d44f1899b05b60b9406886f1137626bc39b8ff7068a09fc2fe81c71385015e02b8067139a3f7416e89bc80cf015c03389931fba0b744c8406782521f643f380671fba40cc4d94067825215dc3f240579396278c4ef899b1fba01fc4dd89af1df6277481287eb04f20b544e185ef03fe2692022c9cd05e224da020c92b226e264a003c1631bd6001a01fc9cb0aae266a01dc1090c6e40fa01ac1090c6e46c40848637029100c60998135007e03c2014c3530369006629c80af010e0112003c007003200d404680668033001c0148031006a00ec00380290062006401a804105a214a40f78a72808314ac00c82d113d500ee295898b03de24f201ac029006200640d0892f000e26ac01a808d132d00d62a090591fde1c8a014c031006a010424b80290a4e00ec0d08936807715047f186ee806b010424b8527006200640d08924805b180430289b08053001c01486d707621ab490484ed0a72379c36286110c2a1a0403a8f5d00ba104c0ad8662805300a4293802d0902123c24a84f913a100b601480310ab2001c01681ef0a9a1e74392801901de015c03e402d805200c42ac80190a4e001c74081ef005900ce35691b708ce14e40438413082a00d401d402d81de00b462f4029800e0ec401486d7241213b429c84ab1bce39b4308808f0066175433140298a4e001c01880190a8200a424a8497126a13e42a4879d0e4a07bc03e402980620064003808509da00a2042c0310032001c0f780ef011200b404240898062006400381ef01de149c2a0854b0f3a1c94740807d13e2021627f8c6080fb250483c895c80af27c462f4029895639b4010853907621ab41e08185015e021c233828900a20e4c1fc8029060a0c842614031a38e001a016c02d01a2034c4f3402da13a24e2014c5390319001e0168031000e015c2a286e1010a01f4087802d0062001c0448363005102261cc839d14e501f60fd89d880af015c0038031005a141c08d8a1280af001c0168541006205744ec404b8c62015a024c4ff0325011e1ac811c80570e840154027899e058a008c01902c500361dd86190d91001e0038031005a003400886ad004e14f41de807d03d217e2013c0270a0e27dc167901f13d61fc490d86ff07ca2802013c9cf093a13d449781e9132e0d441f34011800e00b4006801109f2156401881e906c6009c24d83e71421009e2838a0a8023273c24d89d6801b011c0088027015200343c74027822a009a008c02d0062029c00c80111979011e018802d136e011c00c82cf1355011e0f480470a56265a022c0c3051100b605a8044804f13e427f802d004d01162938007092e123c01880450a820124023815d13a5012600c8925059e249a023c409020e079c24382110c52119c0288d9d013213b422d804b026101160038497091e00c4022892d03d2)) (q (ReplayFast.packedGroup 6 0x1ce0038a9680e3001c544406d800e2b6a034c007142d019e0038ad480c7001c7fd8ab480c3001c5518ab500c23bec5594061800e2ad47ee8a7f1ff6270c36182cf140a3f4c5314031800e2b3c036803109fa2b2a018c061139a01a4267806d09da019c5608543204a1fb437590e7020e1e4437d817122460dfc1c4856d09aa0d5c3548421084e00c40318d6880db001c72d8ace80d3001c5678ffb139a3fa45528069031e2b2a034c0071df62b3a033c0070c4e2b3a030c0071ff62b3a02fc007140617bc55b405d86fe3d2202bc00713f228640228a02807f001c01f8ffb001a017c558403f9ff6015c01f8fdd000e003402e8007059e46e454c403f800e003455b803f1559017600380a080af015c7fd805d000e13c402fca150fa22b8a02ec007006e298202bc0071ff20032029c00712e625a47f2898e809b001c0414039869605ca017c0070aa1004e81c80078026001a011c2771fbd00460088a7c803f037403040138336058c28084ab0302053c00990650216013c0db81b902aa026c1b7401783e64092009c3071bd6004601c8017000e004401191c7006e294480f87eb0fb6004c54686ef1509004e01789f50a56472454384ef003e15b4026901f0fd61c9452883a5076e2a1406a848f03922a0c08390e70dd6004c0a280a3238a0e1c0298fbb03563612026d01f0fd61f6c528802f13ea151454586e51b5a1e3c5464011802e00e40038011033629ea008c19b002215044b18a85092e294482e90e913e9008e8e38a7a802f01340038037009a471c0268007004600e452e801713fe14ac1d28a9d01aa472454f90250fd61c940e48145020e47142b68a3106de3ff41aa404d8022013400380230072066c4b7404d800e066c011803905a22972011c00700d2001c0cd801102c6054c0c0906300da0e1c1bf802312a9004e87383890dd604bc07f8012807300e40348006805f369481d80e101b600ba01cc04d007225841728011149d00e601c8057009a07ec4b64057809a015c008805d0596001a02ec3c513d20b943d68a5480af013400882e503f6296a026c2db009a0b3c0088952809b013401cc0070072058a026c2db03f6004404e400da38e0032007c08900ce0212006c00d0f1e003a006c00d0dc9003e8e38057001b003c29c800d0d0e013430c810700f6017432f85b90915015e03a818b03f9013629c8681001900be038851703b607641c3810101f601cc0a14013812a01c2007c00f011e370c009804d14ce023c0078363031629bc356802f13de14bc3618365038a29d406381450a721a2c3c384ab0996131c291861509fe10341fe8375012e04ba026c01314de003c0478005009a024c533404d8dae0f62009c00f0026370c0474013801e1e3c009808f001e01d40c58ac32316013400a8a09074a017c0548145035a015a02fc00f002a2824297805f0e461ca439387e70f061bec36786cd0a2218a408381e709123bdc2458abd08ca104c27d80790d5217f423c843308f501360c5918b0ada2b242a184f31cd605e4812800305f21fb42e5868b0f0e39243ac87910cae01348bd84d504260ffc2e4401380ea062c8c58399078e1d8c3aa808f005e0b3c3098012805f029c00740139522004c4fc400f811e36a4017800f0316299c0498a6e805f003c047802f010e1b5c1d88fe11fb629f41668a34810f00bc550800f0316024c556402f811e36a40078d8b2266026450481bd05f60e7c043802f15121ba40b8809f067d00be043887b005e28e204cc00f2266062c04982fb059e02648b586e910162b5a04cca8901322a42007c08f1b5202c40078a67135a27bc530828d0ec60d743e3400f8162003c55089c114060d3c6868aac801f003c4e480b1016a3f7454440b5941205340de82fb073e09dc3ad872301522b0a023c52f023d003e058800f06b2011c08283c305f60a343b18755223a077a023c2fb008e028616789f8801f266417d81bd073e0a340078763014204141e186a70eb502c60f4816281570b841678a2c8153282402f852f0391023e8e39053011d029e00a8162811f029c8e38371011e2724550835f22dd029e0c58074808f06f41cc8139008e1d8c147875a811f023c0538ada811f023c053c3c500ea062c8c580a714ee1b9405580a8814f0f1403a818b23160b9c37280a7015741540f490490ada0c9c6ad40a9942e004e2978012814f27bc29787c70f1e2982052c52f0f8d024e6f58092813f1d5c3ac837d0fda09d4369862907c5024e00280930133295c1a88d8b1a1a27e2049c005059e0b540178a248123013c0db4037806e041c07180950259023e1738a6e811328e454482d91599021e2a191c91591021652582d5152d00de87386eb071205ec0bf8071006e03fa03ac00500d347240b1406785da0b745164061850203fa02fca6701aa2822022c34b1fc900fe70586ee805b0ea42a18dc680370ae43b14005832a006c01689d5000a27848e38933010627041e0852d1ba61f643f187e70dfa409464f89db1332076c0738e5e805b006c01689c10106471c499402d935a006c4ea800513c219f481687e30dfa41e40468998800b006c6d48004803700b44e4800513aa006c499808314d62702016c9d5000a006c49989c905b626e200dcfdd005a26b401f89e10a5a27248c5801b021a19f44e0403f805a26b44e489b90776) (ReplayFast.packedGroup 6 0x471c0058007002e02fc0028679011d005600791c700160e740838007001a005c296800500260054044834f221a009435c82f50eca030406385fd00be007c098805d008604aa00ac017000a003c8e3800b000e003405280130a5a37ac02b4013820e01ba007c0d9000e02f400b8083001e036c006807b06b214b46f58052801f003403d808d010e005c0418007149a02f2006c00d0036004c36b80e50762001c05e80170106005404380d9001e0bec297814d074206f401c90330e461d343f581c905a603fc1be80c71fe2028a00dc007001a02f400b8083002a021c06d80a501b1004e00680170106001c05e8015010e05341d083b100260364297827b0a72028c36280d50cea07243938751005500561de8015030e01540324015801a023406d8007017a0e5c00b808321de038c076400f9bd603b2003c01b001e005c002801b238e02c400d91c7022a002c00a8007001a009c034811701ea0bd2013c0270036471c08a800b005200ec05580e88053006c08381330036009c8e3811500160054083800d018e00a41e1904f0c6e0a141c68383235a483401a402980ea03cc07340278036471c08a800b004e0b3c0504027802e001400d91c7022a002c00a8107001a27cc01387650fb63aec35d80f5001a009c3b187e7055a1b34314810300b61b843db4027859e018a00dc04d00360f0400b8083220237ac0ed816501da05c4013807b1b2637840144027811a021c1e080268053021416c80e4804f0ea46c9808500521d5c3ac87db206a05b46cf82cd0bfa19d405680a2803737ac00d4025873206ea00dc01701e2006c0a2804d01b600943af8086804b05ac00dc04d002e03c406d80ed0106036416780a30766143407e801b05aa0be401280848037085c1ce801a804b036c16780a303fe143419a807b0cea14b408640178a023fec832810b0222013c831838720ca009400b818121fe06e4823836f01360162012c111021606040484017802e06048328077036d005e8328153239245ac02c809b21fe03bc06d80ed05aa0212005c0db020e01bc06d8107000e03248e4800d0dc203c4005863721de00d424584e11ab5002e00380c9001a00c404981070dc201c400b809d01161f643f3800b0d99005e00680310a6201c4022800f0169002e314813b0206016a003c007238e37ac08240079bd6005c8e38fd3000e0094005803f004e0012012c007002e3f4c75d91c71bd600dc0028027019602d40498129074605343f186fd0392439c37580c7020e007c1bf838900a204b4150805d012e46f2003c007001f007c08390e70dd60e240c2818700a2454403e4007a38e005c6f58fd3001618fc00380c700c2012439b400b80e2032c06b802d0125001e8e3863f1bd61bac006800b001e07fc003400f87660a9402082a080170ecc006813d001e002c0b08188801f03ec007812d00d60092013c63f00da009c024c2dd009101b616e8074804f14c41ce86bb0fca1bfc09c40179bd6471c0068108801f0a0406e80c508d203aa001c003004e2b62001c003158a003c002806d01ee2b7c703808d02e228441ab8533238e03940cb871f0282005a07bc0f700da000c0cc8ac481ef13f403640039bd62a4c00182db01c9038e1f280390ec5005e2818ad0800701b400b80f7001e001408a800301c503de007800500da1b0c071c4fd15b1005e72d806c801f3fec036400381ca133c0c580e3021e3f742b6834f02f203dc00784f30a864094313801700061fb4506821b042a1e4426a80f9084e041c64140f782f20d3c0c584f3077a039483784cf0ada0f147f48e5300020dc407d8407194231fc3aa91830f9a354c6a780f70d51043e1e286df0f96038e0c584cf078a01a400680b10dce3fa4071800106e219f40874117801a038a087cd5b0cd23562072c19501c90416082809d05ba03a2084c0d305ba039a082c2d305ce01c2050c04d014200340514095812a009c4f640959df60252080c14d0cfe03fe17d814d062902c60c580f081171bbc06540638142085c04e406180ea0b74034404980e6180403c400f93f61b0c4dd40018162000455c800f206e2a8a007c3c500022ae4058806313860d8c0078975004e2acc03084fb1556012455786f11409018627e8244801f0f14030400180c6270c058800f140a022c5518363073a00043328ab2801f003c551800115660ea455791c712ea425c2b58722801f018c4e180010d862aca000c0b11fb21acc0588001140a022c36f40018382018c35980b1001e2a8c70380010362399c26e84df0a661a22007c063138602c409c81970ec9001e003800e8157001c055400d800e0032002c007000903f60038126816f001c05b40f7800e03f2066c007019903d6003876681e3001c8c540ef800e2b82076c00712d103a60038a5681cf001c54c40e5800e2632071c00715c903860038adc81bf001c50c40db800e25ea06cc007130d035e0038ac881a7001c56740cb800e2b0a064c0071599030e00388c68183001c53040bf800e2ab205ec00712e502ee00389c0816b001c55040b1800e2ad2054c007156d029e00389e08147001c4ad40a1800e29e204fc00714dd02760038a668133001c53b4095800e27ba049c0071411023e0038a0e8113001c5014087800e24fa042c0071299020e003893280f7001c4c74079800e2a4203ac00713f1))) (q (q (ReplayFast.packedGroup 4 0x27c00b8005074a06f40048007017e05340e1872305f60d243ad833b04ee01e2004c00d0012004c00580071bd6005404c82df01d100560de83a520f21c8c174807304ee3f7c00040138012003403480951bd60b4c03a4009801a00240098113002a00bc00540158016005c00283c1223200540238074802b0d2417d801507420bbc15c8722802b01a48198e570e7d004e006800b220200ba007c4ed08fa02ba004c00d000e02a40058007002e00140078357002643bc0898ded001205c431482f91cb21b32009c00105be0042007c0070112005c002800b02de02d2006c00b000e0034054800f22ce004413d82db0169003e003800b0182003c17280b4801f0ec436b83c1000e022406090790e461d541d286ad037a02cc1a1800f0eb60be41c986130031003e13a82771b560042006c017000a002c006800f0742425c29787270e4200540098deb00160e8484b8723037a36a40388023013900560058017000a003c1d090970e4603440de800d002a034c1dd861902023f7c0f88275054500560058017000a003c1d090970e4e1c84297827b00270d240a690190242019a007c00d012636a406f400d802e00140058deb001a0b6c03a400d86b21bc2005c007002e003400791c70016005405380a90026037c05280e0802b003c0098015001e) (ReplayFast.packedGroup 3 0x40018ebb0d66001c1568056800b37ac03a4001802e00140008a4d0005000600380bf0006001c04483a90016005c05d90970e5a1f9439187550fce1c9c39480d10186045489b807f0e6e367c00080c10c0e17fc8b3801105ae0d5c367867705721444366837905fa0adc31682b50172057c0d983410e5e05c40ba81f70042007405b808107da052c01e40038012023c004800b001a004c070800304f60332001c6d70006001c05f8017000a0d7c1d086ad029a0eb41e081bd00160bec16f807921de044c13f8ded067605c409f871d001e0672009c009001637ac06582db00f10036004800b001a033c04f400d8012)) (q (ReplayFast.packedGroup 1 0x415c025848a801300048248002800f000400183bd041d001600180af08ce00040058115033e0332001c001011a001c00b837101e2469a000c001000a) (ReplayFast.packedGroup 0 0x6540b18001000602bc0198467000a001c00481690256))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26036 : (runProg 6 (evenMask 217) (s26036,get4 s26036 0) p26036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h27 h60 h63 h64 h79 h80 h88 h91 h102 h103 h104 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u63 (R u60 (R u27 Z3006 27) 60) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s26036 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3990,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,(R Z5118 u102 102),Z921,Z921⟩,⟨(R Z1786 u39 39),Z6660,(R Z1786 u39 39),(R Z1786 u39 39)⟩,Z2748⟩,⟨⟨Z154,Z4298,Z154,Z154⟩,⟨(R u93 Z1076 93),Z5519,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2019 103),(R Z7127 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u106 Z2978 106)⟩,⟨⟨(R u79 Z331 79),(R Z4606 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u93 Z1287 93),Z6020,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2272 106),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3351⟩,⟨⟨(R u79 Z545 79),Z4863,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u93 Z1485 93),(R (R (R Z6344 u16 16) u59 59) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2524 49),(R (R Z7802 u64 64) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z983 u91 91),Z5317,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1821,Z6770,Z1821,Z1821⟩,(R Z2783 u102 102)⟩,⟨⟨Z184,Z4362,Z184,Z184⟩,⟨(R Z1142 u88 88),Z5603,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2051 u39 39),(R Z7351 u59 59),(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u24 Z363 24),Z4733,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1343,Z6092,Z1343,Z1343⟩,⟨(R u109 Z2325 109),(R (R (R Z7486 u16 16) u59 59) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3434⟩,⟨⟨(R Z591 u16 16),Z4942,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1506 29),Z6424,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2556 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4106,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1000 24),Z5378,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1837,Z6815,Z1837,Z1837⟩,Z2841⟩,⟨⟨(R u65 Z233 65),(R Z4435 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1193,Z5715,Z1193,Z1193⟩,⟨(R u106 Z2182 106),(R (R Z7418 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3198⟩,⟨⟨(R u65 Z447 65),Z4764,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R u27 Z1385 27) u31 31) u59 59),Z6180,(R (R (R u27 Z1385 27) u31 31) u59 59),(R (R (R u27 Z1385 27) u31 31) u59 59)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7586 u59 59),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3505⟩,⟨⟨Z671,Z4986,Z671,Z671⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z6532 u64 64),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,(R u113 Z2614 113),Z3821⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4170,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1029,Z5438,Z1029,Z1029⟩,⟨(R Z1869 u104 104),(R (R Z6939 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z284,Z4538,Z284,Z284⟩,⟨(R u24 Z1212 24),Z5853,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2235,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2235,Z2235⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z499,Z4813,Z499,Z499⟩,⟨(R u60 Z1431 60),Z6280,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u113 Z2506 113),Z7735,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3613⟩,⟨⟨Z830,Z5049,Z830,Z830⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6592,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2673,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4007,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z927,Z5143,Z927,Z927⟩,⟨(R u103 Z1796 103),Z6676,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2754⟩,⟨⟨Z163,Z4326,Z163,Z163⟩,⟨Z1091,Z5537,Z1091,Z1091⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R Z7191 u16 16) u80 80),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,Z2990⟩,⟨⟨(R u103 Z336 103),(R Z4616 u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1310,Z6036,Z1310,Z1310⟩,⟨(R u106 Z2281 106),(R (R Z7468 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3359⟩,⟨⟨(R Z562 u91 91),(R Z4872 u102 102),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1490 93),Z6364,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2528 49),Z3689⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4078,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z988 u91 91),Z5330,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1825,(R (R Z6783 u16 16) u80 80),Z1825,Z1825⟩,Z2787⟩,⟨⟨Z188,(R Z4386 u102 102),Z188,Z188⟩,⟨Z1146,Z5612,Z1146,Z1146⟩,⟨(R Z2107 u42 42),(R (R Z7402 u16 16) u80 80),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨(R u24 Z372 24),Z4738,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1352,Z6120,Z1352,Z1352⟩,⟨(R u45 Z2332 45),Z7495,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3455⟩,⟨⟨Z600,Z4955,Z600,Z600⟩,⟨(R u29 Z1510 29),Z6440,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2576 49),Z3771⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4130,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1004,Z5403,Z1004,Z1004⟩,⟨Z1848,Z6841,Z1848,Z1848⟩,(R u24 Z2847 24)⟩,⟨⟨Z249,Z4450,Z249,Z249⟩,⟨(R Z1198 u88 88),Z5738,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2186 106),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3209⟩,⟨⟨Z465,Z4789,Z465,Z465⟩,⟨(R u27 Z1416 27),Z6200,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7621 u59 59),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3546⟩,⟨⟨Z696,Z5007,Z696,Z696⟩,⟨Z1639,Z6544,Z1639,Z1639⟩,Z2626,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4176,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1036 u88 88),(R Z5464 u102 102),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1917 109),Z6956,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z294,Z4568,Z294,Z294⟩,⟨(R u24 Z1217 24),Z5964,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R Z2240 u111 111),(R (R Z7449 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3317⟩,⟨⟨(R u106 Z503 106),Z4821,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1451,(R (R Z6300 u16 16) u80 80),Z1451,Z1451⟩,⟨(R u113 Z2510 113),(R (R Z7746 u59 59) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5091,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6608 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2679 u124 124),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4028,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,(R Z5161 u102 102),Z934,Z934⟩,⟨Z1800,(R Z6696 u59 59),Z1800,Z1800⟩,Z2762⟩,⟨⟨Z167,(R Z4336 u102 102),Z167,Z167⟩,⟨(R u24 Z1107 24),(R Z5554 u102 102),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2042,(R (R (R Z7200 u16 16) u59 59) u80 80),Z2042,Z2042⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4687,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1323,Z6060,Z1323,Z1323⟩,⟨(R u45 Z2303 45),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3382⟩,⟨⟨Z573,Z4907,Z573,Z573⟩,⟨(R u93 Z1497 93),Z6384,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2532 49),Z3719⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4086 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z992,Z5341,Z992,Z992⟩,⟨Z1829,(R (R Z6787 u16 16) u80 80),Z1829,Z1829⟩,(R u103 Z2816 103)⟩,⟨⟨Z192,Z4404,Z192,Z192⟩,⟨(R u24 Z1152 24),Z5638,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z2121 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4745,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1356,(R Z6140 u104 104),Z1356,Z1356⟩,⟨(R u45 Z2339 45),(R Z7500 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3489⟩,⟨⟨Z607,Z4964,Z607,Z607⟩,⟨(R u93 Z1530 93),Z6500,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2588 49),Z3794⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4150,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1008 24),Z5420,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1858,(R (R Z6862 u64 64) u104 104),Z1858,Z1858⟩,(R u24 Z2856 24)⟩,⟨⟨Z262,Z4462,Z262,Z262⟩,⟨(R u24 Z1204 24),(R Z5757 u102 102),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2198,(R (R Z7437 u16 16) u80 80),Z2198,Z2198⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z486,Z4799,Z486,Z486⟩,⟨(R u60 (R u27 Z1420 27) 60),Z6216,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨Z2473,(R Z7704 u64 64),Z2473,Z2473⟩,Z3566⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5017,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R Z1655 u80 80),Z6560,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u60 Z2648 60),Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4262,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1040 u88 88),(R Z5477 u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1937,(R (R Z7077 u16 16) u80 80),Z1937,Z1937⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z298 u102 102),Z4582,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1221 24),Z5988,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u60 Z2250 60),(R (R Z7454 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3323⟩,⟨⟨Z512,Z4828,Z512,Z512⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z6316 u16 16) u80 80),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u113 Z2514 113),Z7750,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3633⟩,⟨⟨Z883,Z5098,Z883,Z883⟩,⟨(R Z1734 u42 42),(R (R Z6624 u59 59) u104 104),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u113 Z2708 113),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z953 27),Z5185,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1815,(R (R Z6716 u16 16) u80 80),Z1815,Z1815⟩,Z2775⟩,⟨⟨Z180,Z4350,Z180,Z180⟩,⟨Z1128,Z5579,Z1128,Z1128⟩,⟨Z2046,Z7245,Z2046,Z2046⟩,(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,⟨⟨(R u24 Z356 24),Z4702,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1333,Z6076,Z1333,Z1333⟩,⟨(R u109 Z2315 109),(R (R (R Z7481 u16 16) u59 59) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3413⟩,⟨⟨Z585,Z4916,Z585,Z585⟩,⟨(R u29 Z1502 29),Z6408,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2552 113),Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4100,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z996 24),Z5368,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1833,Z6803,Z1833,Z1833⟩,(R u103 Z2829 103)⟩,⟨⟨Z218,Z4427,Z218,Z218⟩,⟨Z1161,Z5648,Z1161,Z1161⟩,⟨(R u106 Z2173 106),(R (R Z7413 u16 16) u80 80),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4754,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1368 27),(R Z6164 u59 59),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z7554,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3498⟩,⟨⟨(R Z614 u80 80),Z4974,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1534 93),Z6516,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2604 113),Z3811⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4155 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1019,Z5427,Z1019,Z1019⟩,⟨(R Z1865 u104 104),(R (R Z6932 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2871⟩,⟨⟨Z270,(R Z4520 u102 102),Z270,Z270⟩,⟨(R u24 Z1208 24),(R Z5803 u102 102),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2223,(R (R Z7441 u16 16) u80 80),Z2223,Z2223⟩,Z3306⟩,⟨⟨(R u106 Z492 106),(R Z4804 u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1425,Z6256,Z1425,Z1425⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),(R Z7731 u64 64),(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,Z3575⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R Z5027 u102 102),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨Z1659,Z6576,Z1659,Z1659⟩,Z2664,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4280 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1056 29),Z5501,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1948,(R Z7099 u104 104),Z1948,Z1948⟩,(R u60 Z2950 60)⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R Z4600 u102 102),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1254,Z6004,Z1254,Z1254⟩,⟨(R u60 Z2261 60),(R (R (R Z7459 u16 16) u59 59) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3332⟩,⟨⟨(R u27 Z522 27),(R Z4850 u102 102),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u29 Z1477 29),(R (R Z6328 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2519 113),(R Z7781 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3642⟩,⟨⟨Z906,Z5110,Z906,Z906⟩,⟨(R u106 Z1753 106),Z6640,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2720 113),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3994,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,Z5122,Z922,Z922⟩,⟨(R Z1787 u39 39),Z6664,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2749⟩,⟨⟨Z158,Z4306,Z158,Z158⟩,⟨(R u93 Z1077 93),Z5532,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2022 103),(R (R Z7150 u59 59) u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2979⟩,⟨⟨(R u103 Z333 103),(R Z4608 u102 102),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1299 93),(R Z6024 u59 59),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2273,(R (R (R Z7464 u16 16) u80 80) u104 104),Z2273,Z2273⟩,Z3352⟩,⟨⟨Z547,Z4864,Z547,Z547⟩,⟨(R u93 Z1486 93),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2525 49),(R (R Z7816 u64 64) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4063,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z984 u91 91),(R Z5318 u102 102),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1822,(R (R Z6779 u16 16) u80 80),Z1822,Z1822⟩,(R Z2784 u102 102)⟩,⟨⟨Z185,Z4370,Z185,Z185⟩,⟨(R Z1143 u88 88),Z5604,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2053 u39 39),(R (R Z7398 u16 16) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u24 Z365 24),Z4735,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1347,(R Z6096 u59 59),Z1347,Z1347⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3451⟩,⟨⟨Z593,Z4947,Z593,Z593⟩,⟨(R u29 Z1507 29),Z6428,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2557 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4114,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1001 24),Z5380,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1838,(R Z6816 u59 59),Z1838,Z1838⟩,Z2843⟩,⟨⟨(R u65 Z239 65),(R Z4436 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1195 u88 88),(R Z5720 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 Z2183 106),(R (R Z7419 u16 16) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3206⟩,⟨⟨(R Z455 u77 77),Z4784,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1413,Z6184,Z1413,Z1413⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7587 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3506⟩,⟨⟨(R Z692 u16 16),Z4987,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6536,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u113 Z2615 113),Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4171,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1030,Z5439,Z1030,Z1030⟩,⟨(R Z1870 u104 104),(R (R Z6941 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z285,Z4546,Z285,Z285⟩,⟨(R u24 Z1213 24),Z5855,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z2236 u111 111),(R (R Z7446 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3314 u127 127)⟩,⟨⟨(R u106 Z500 106),Z4815,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u60 Z1432 60),Z6284,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u113 Z2507 113),(R Z7740 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5052,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6596 u59 59),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2675 u124 124),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z930,(R Z5148 u102 102),Z930,Z930⟩,⟨(R u103 Z1797 103),Z6680,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2755⟩,⟨⟨Z164,Z4330,Z164,Z164⟩,⟨Z1095,Z5538,Z1095,Z1095⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R Z7197 u16 16) u80 80),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,(R u106 Z2991 106)⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4675,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1311,(R (R Z6044 u16 16) u80 80),Z1311,Z1311⟩,⟨(R u106 Z2283 106),(R (R Z7470 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3366⟩,⟨⟨Z565,(R Z4874 u102 102),Z565,Z565⟩,⟨(R u93 Z1492 93),Z6368,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2529 49),Z3690⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4079,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,(R Z5331 u102 102),Z989,Z989⟩,⟨Z1826,(R (R Z6784 u16 16) u80 80),Z1826,Z1826⟩,(R u63 Z2796 63)⟩,⟨⟨Z189,(R Z4388 u102 102),Z189,Z189⟩,⟨(R Z1147 u88 88),Z5613,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z380,Z4740,Z380,Z380⟩,⟨Z1353,Z6128,Z1353,Z1353⟩,⟨(R u45 Z2333 45),Z7497,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3456⟩,⟨⟨Z601,(R Z4957 u102 102),Z601,Z601⟩,⟨(R u93 Z1527 93),(R Z6444 u59 59),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2578 49),Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4134,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1005,Z5408,Z1005,Z1005⟩,⟨Z1852,(R Z6848 u104 104),Z1852,Z1852⟩,(R u24 Z2850 24)⟩,⟨⟨Z256,Z4451,Z256,Z256⟩,⟨(R Z1199 u88 88),Z5741,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2187 106),(R (R Z7434 u16 16) u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z470,(R Z4790 u102 102),Z470,Z470⟩,⟨(R u60 (R u27 Z1417 27) 60),(R Z6204 u104 104),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7622 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3547⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5008,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1645,Z6548,Z1645,Z1645⟩,Z2628,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4182,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1037 u88 88),Z5468,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1934,Z6998,Z1934,Z1934⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z295 u102 102),Z4571,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1218 24),(R (R Z5972 u16 16) u80 80),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R Z2241 u111 111),(R (R (R Z7451 u16 16) u59 59) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3318⟩,⟨⟨(R u106 Z504 106),Z4822,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1453,(R (R Z6308 u16 16) u80 80),Z1453,Z1453⟩,⟨(R u113 Z2511 113),(R (R Z7747 u64 64) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5093 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,(R Z6612 u104 104),Z1712,Z1712⟩,(R Z2680 u124 124),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4031,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,(R Z5163 u102 102),Z936,Z936⟩,⟨(R u103 Z1808 103),(R Z6704 u59 59),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2764⟩,⟨⟨Z176,Z4346,Z176,Z176⟩,⟨(R u24 Z1108 24),(R Z5555 u102 102),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2043,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2043,Z2043⟩,(R (R (R Z3047 u91 91) u124 124) u127 127)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4694,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1327,Z6064,Z1327,Z1327⟩,⟨(R u45 Z2305 45),(R (R (R Z7477 u16 16) u59 59) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3384⟩,⟨⟨Z574,Z4910,Z574,Z574⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6388,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u113 Z2549 113),Z3722⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4087 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z993,Z5342,Z993,Z993⟩,⟨Z1830,(R (R Z6790 u16 16) u80 80),Z1830,Z1830⟩,(R u103 Z2819 103)⟩,⟨⟨Z193,Z4406,Z193,Z193⟩,⟨(R u24 Z1154 24),Z5639,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2122 109),(R (R (R Z7409 u16 16) u59 59) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3158⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4746,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1357,Z6148,Z1357,Z1357⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7516,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3491⟩,⟨⟨Z611,Z4968,Z611,Z611⟩,⟨(R u93 Z1531 93),(R Z6504 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2591 49),Z3795⟩⟩,⟨⟨⟨Z87,Z4151,Z87,Z87⟩,⟨Z1009,Z5421,Z1009,Z1009⟩,⟨Z1859,(R Z6868 u64 64),Z1859,Z1859⟩,(R u24 Z2859 24)⟩,⟨⟨Z263,Z4514,Z263,Z263⟩,⟨(R u24 Z1205 24),(R Z5759 u102 102),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2210 u59 59),(R (R Z7438 u16 16) u80 80),(R Z2210 u59 59),(R Z2210 u59 59)⟩,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩,⟨⟨Z488,Z4800,Z488,Z488⟩,⟨(R u27 Z1421 27),Z6220,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R Z7710 u59 59) u104 104),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,Z3569⟩,⟨⟨(R Z722 u77 77),Z5019,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6564 u59 59),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2651,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4270,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1041 u88 88),(R Z5479 u102 102),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1940,(R (R Z7078 u16 16) u80 80),Z1940,Z1940⟩,Z2942⟩,⟨⟨(R Z299 u102 102),Z4584,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 Z1224 24),Z5992,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u60 Z2252 60),(R (R Z7455 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3325⟩,⟨⟨(R u27 Z515 27),Z4833,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R (R Z6317 u16 16) u80 80) u104 104),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u113 Z2516 113),(R Z7753 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3635⟩,⟨⟨Z894,Z5100,Z894,Z894⟩,⟨Z1735,(R (R Z6628 u64 64) u104 104),Z1735,Z1735⟩,(R u113 Z2713 113),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4044,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z954 27),Z5313,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1818,(R (R Z6733 u16 16) u80 80),Z1818,Z1818⟩,Z2778⟩,⟨⟨Z181,Z4351,Z181,Z181⟩,⟨Z1131,Z5598,Z1131,Z1131⟩,⟨Z2047,(R Z7291 u64 64),Z2047,Z2047⟩,(R (R Z3051 u91 91) u127 127)⟩,⟨⟨Z357,Z4703,Z357,Z357⟩,⟨Z1335,Z6080,Z1335,Z1335⟩,⟨(R u109 Z2316 109),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3417⟩,⟨⟨(R Z586 u16 16),Z4917,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1503 29),Z6412,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2553 113),Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z997,(R Z5373 u102 102),Z997,Z997⟩,⟨Z1834,(R Z6805 u64 64),Z1834,Z1834⟩,(R u103 Z2832 103)⟩,⟨⟨(R u65 Z221 65),Z4430,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1190,(R Z5708 u102 102),Z1190,Z1190⟩,⟨(R u106 Z2176 106),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u1 Z415 1),Z4758,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u27 Z1381 27) u31 31),(R Z6168 u64 64),(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z7555 u59 59),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3500⟩,⟨⟨(R Z617 u80 80),Z4975,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1535 93),Z6520,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2605 113),Z3813⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4156 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,Z5429,Z1023,Z1023⟩,⟨(R Z1866 u104 104),(R (R Z6933 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2877⟩,⟨⟨Z275,Z4534,Z275,Z275⟩,⟨(R u24 Z1209 24),(R Z5807 u102 102),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2224,(R (R (R Z7442 u16 16) u59 59) u80 80),Z2224,Z2224⟩,Z3310⟩,⟨⟨(R u106 Z495 106),Z4808,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u60 Z1426 60),Z6260,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u49 Z2490 49),(R (R Z7732 u59 59) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3589⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z5042,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6580,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2666,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4294,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1057 29),Z5510,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1949,(R Z7106 u64 64),Z1949,Z1949⟩,(R u60 Z2957 60)⟩,⟨⟨(R u79 Z328 79),(R Z4602 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z6008,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u60 Z2262 60),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3333⟩,⟨⟨(R u79 Z539 79),Z4854,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u29 Z1478 29),(R (R Z6332 u16 16) u80 80),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u113 Z2521 113),(R Z7797 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3644⟩,⟨⟨Z907,Z5111,Z907,Z907⟩,⟨Z1754,Z6644,Z1754,Z1754⟩,Z2731,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3998,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z923,Z5123,Z923,Z923⟩,⟨(R Z1788 u39 39),(R Z6668 u59 59),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2750⟩,⟨⟨Z159,Z4314,Z159,Z159⟩,⟨(R u93 Z1082 93),(R Z5533 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R Z7188 u16 16) u80 80),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,(R u106 Z2982 106)⟩,⟨⟨(R u79 Z334 79),(R Z4614 u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1304 u91 91),(R Z6028 u64 64),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2277,(R (R (R (R Z7466 u16 16) u59 59) u80 80) u104 104),Z2277,Z2277⟩,Z3353⟩,⟨⟨(R u79 Z551 79),Z4866,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1488 93),Z6352,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2526 49),(R (R Z7832 u59 59) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4066,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z985,Z5322,Z985,Z985⟩,⟨Z1823,(R (R Z6780 u16 16) u80 80),Z1823,Z1823⟩,(R Z2785 u102 102)⟩,⟨⟨Z186,Z4378,Z186,Z186⟩,⟨(R Z1144 u88 88),Z5606,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2055 u39 39),(R (R Z7400 u16 16) u80 80),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨Z366,Z4736,Z366,Z366⟩,⟨Z1348,(R (R Z6112 u16 16) u80 80),Z1348,Z1348⟩,⟨Z2329,(R (R (R (R Z7488 u16 16) u59 59) u64 64) u80 80),Z2329,Z2329⟩,Z3452⟩,⟨⟨Z594,Z4948,Z594,Z594⟩,⟨(R u29 Z1508 29),Z6432,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2558 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4115,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1002 24),(R Z5385 u102 102),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1846,Z6839,Z1846,Z1846⟩,(R u24 Z2844 24)⟩,⟨⟨(R Z244 u77 77),Z4446,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1196 u88 88),(R Z5721 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 Z2184 106),(R (R Z7420 u16 16) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3207⟩,⟨⟨Z459,Z4785,Z459,Z459⟩,⟨(R u27 Z1414 27),Z6192,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2435,Z7590,Z2435,Z2435⟩,Z3525⟩,⟨⟨(R Z694 u16 16),Z5002,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1606,(R Z6540 u104 104),Z1606,Z1606⟩,(R u113 Z2616 113),Z3824⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4172,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1031,(R Z5455 u102 102),Z1031,Z1031⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6943 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z287,Z4547,Z287,Z287⟩,⟨(R u24 Z1215 24),Z5864,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z2237 u111 111),(R (R Z7447 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u106 Z501 106),Z4816,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u60 Z1433 60),(R Z6288 u59 59),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u113 Z2508 113),(R Z7741 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5083,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6600 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2676 u124 124),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4014 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z932,Z5153,Z932,Z932⟩,⟨(R u103 Z1798 103),(R Z6688 u64 64),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2756⟩,⟨⟨Z165,Z4332,Z165,Z165⟩,⟨(R u24 Z1096 24),Z5540,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z7198 u16 16) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u106 Z2992 106)⟩,⟨⟨(R u103 Z342 103),Z4676,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1321,Z6048,Z1321,Z1321⟩,⟨(R Z2293 u124 124),(R (R Z7471 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3373⟩,⟨⟨Z567,Z4894,Z567,Z567⟩,⟨(R u93 Z1493 93),Z6376,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2530 49),Z3691⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4083,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z990 24),Z5335,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1827,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1827,Z1827⟩,(R u63 Z2805 63)⟩,⟨⟨Z190,Z4402,Z190,Z190⟩,⟨Z1148,(R Z5620 u102 102),Z1148,Z1148⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z7405 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4741,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1354,Z6132,Z1354,Z1354⟩,⟨(R u45 Z2337 45),Z7498,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3458⟩,⟨⟨Z605,Z4961,Z605,Z605⟩,⟨(R u93 Z1528 93),(R Z6448 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2579 49),Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4138,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1006 24),Z5410,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1853,Z6849,Z1853,Z1853⟩,Z2852⟩,⟨⟨Z258,Z4452,Z258,Z258⟩,⟨(R u24 Z1202 24),Z5743,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u106 Z2188 106),(R (R Z7435 u16 16) u80 80),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z471,Z4794,Z471,Z471⟩,⟨(R u27 Z1418 27),Z6208,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7631 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3563⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5010,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6552,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u60 Z2645 60),Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4254,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1038 u88 88),Z5469,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1935,(R (R Z7071 u16 16) u80 80),Z1935,Z1935⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z296 u102 102),Z4572,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u24 Z1219 24),Z5976,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2242,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2242,Z2242⟩,Z3319⟩,⟨⟨(R u106 Z505 106),Z4824,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1456,(R (R Z6312 u16 16) u80 80),Z1456,Z1456⟩,⟨(R u113 Z2512 113),Z7748,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5096,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1725,(R Z6616 u104 104),Z1725,Z1725⟩,(R u49 Z2682 49),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4032,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z941 27),Z5178,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u103 Z1809 103),(R Z6708 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2771⟩,⟨⟨Z178,Z4347,Z178,Z178⟩,⟨(R u24 Z1111 24),(R Z5557 u102 102),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2044,Z7224,Z2044,Z2044⟩,(R (R (R Z3048 u91 91) u124 124) u127 127)⟩,⟨⟨Z353,Z4695,Z353,Z353⟩,⟨Z1328,Z6068,Z1328,Z1328⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3385⟩,⟨⟨Z579,Z4911,Z579,Z579⟩,⟨Z1500,Z6392,Z1500,Z1500⟩,(R u113 Z2550 113),Z3733⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4088 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z994 24),Z5347,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1831,(R (R (R Z6791 u16 16) u59 59) u80 80),Z1831,Z1831⟩,Z2820⟩,⟨⟨Z194,Z4414,Z194,Z194⟩,⟨(R u24 Z1155 24),Z5643,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2128 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4747,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1358,Z6152,Z1358,Z1358⟩,⟨(R u109 Z2358 109),Z7519,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3495⟩,⟨⟨(R Z612 u80 80),Z4969,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1532 93),Z6508,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2602 113),Z3799⟩⟩,⟨⟨⟨Z88,Z4152,Z88,Z88⟩,⟨Z1017,(R Z5422 u102 102),Z1017,Z1017⟩,⟨Z1860,(R Z6881 u59 59),Z1860,Z1860⟩,Z2867⟩,⟨⟨Z267,(R Z4518 u102 102),Z267,Z267⟩,⟨(R u24 Z1206 24),Z5781,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2214 u59 59),(R (R Z7439 u16 16) u80 80),(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3304⟩,⟨⟨(R u106 Z489 106),Z4802,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u60 (R u27 Z1422 27) 60),Z6224,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z7711 u64 64) u104 104),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3572⟩,⟨⟨(R u79 Z767 79),(R Z5024 u102 102),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6568 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2660,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4276,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,Z5494,Z1042,Z1042⟩,⟨Z1943,(R (R (R Z7080 u16 16) u59 59) u80 80),Z1943,Z1943⟩,Z2946⟩,⟨⟨Z300,(R Z4598 u102 102),Z300,Z300⟩,⟨(R u24 Z1226 24),Z5996,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u60 Z2259 60),(R (R Z7456 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3327⟩,⟨⟨(R u27 Z520 27),Z4834,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R (R Z6320 u16 16) u80 80) u104 104),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u113 Z2517 113),(R Z7769 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3639⟩,⟨⟨Z904,Z5104,Z904,Z904⟩,⟨(R Z1736 u42 42),Z6632,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u113 Z2714 113),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4050,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z959,Z5314,Z959,Z959⟩,⟨Z1819,(R (R Z6749 u16 16) u80 80),Z1819,Z1819⟩,(R Z2781 u102 102)⟩,⟨⟨Z182,Z4352,Z182,Z182⟩,⟨Z1140,(R Z5599 u102 102),Z1140,Z1140⟩,⟨Z2048,(R (R (R Z7305 u16 16) u59 59) u80 80),Z2048,Z2048⟩,(R u60 Z3066 60)⟩,⟨⟨(R u24 Z359 24),Z4704,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1336,Z6084,Z1336,Z1336⟩,⟨(R u109 Z2322 109),(R (R (R Z7484 u16 16) u59 59) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3432⟩,⟨⟨(R Z588 u16 16),Z4938,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1504 29),Z6416,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2554 113),Z3759⟩⟩,⟨⟨⟨Z61,Z4103,Z61,Z61⟩,⟨Z998,Z5376,Z998,Z998⟩,⟨Z1835,Z6808,Z1835,Z1835⟩,(R Z2835 u127 127)⟩,⟨⟨(R u65 Z227 65),Z4432,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1191,Z5712,Z1191,Z1191⟩,⟨(R u106 Z2177 106),(R (R Z7416 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u65 Z434 65),(R Z4759 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R u27 Z1382 27) u31 31) u59 59),Z6172,(R (R (R u27 Z1382 27) u31 31) u59 59),(R (R (R u27 Z1382 27) u31 31) u59 59)⟩,⟨(R u109 Z2365 109),(R Z7565 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3501⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4977,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1536 93),Z6524,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2612 113),Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4166,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1024,Z5432,Z1024,Z1024⟩,⟨(R Z1867 u104 104),(R (R Z6935 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z2888 u88 88)⟩,⟨⟨Z276,Z4535,Z276,Z276⟩,⟨(R u24 Z1210 24),(R Z5809 u102 102),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2225,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2225,Z2225⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z497,Z4809,Z497,Z497⟩,⟨(R u60 Z1428 60),(R Z6264 u104 104),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u49 Z2495 49),(R Z7733 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3591⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z5043,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6584,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2667,Z3875⟩⟩,⟨⟨⟨Z141,Z4295,Z141,Z141⟩,⟨Z1065,Z5516,Z1065,Z1065⟩,⟨(R u103 Z2015 103),(R Z7120 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u60 Z2959 60)⟩,⟨⟨Z329,(R Z4603 u102 102),Z329,Z329⟩,⟨(R u29 (R u27 Z1266 27) 29),Z6012,(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨(R u106 Z2269 106),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3337⟩,⟨⟨Z542,Z4855,Z542,Z542⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R Z6336 u16 16) u80 80),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨Z2522,(R Z7799 u104 104),Z2522,Z2522⟩,Z3645⟩,⟨⟨Z908,Z5113,Z908,Z908⟩,⟨(R Z1761 u102 102),(R Z6648 u59 59),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2734,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4006,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z926,(R Z5139 u102 102),Z926,Z926⟩,⟨Z1789,(R Z6672 u64 64),Z1789,Z1789⟩,Z2751⟩,⟨⟨Z162,Z4318,Z162,Z162⟩,⟨(R u93 Z1083 93),Z5536,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R Z7189 u16 16) u80 80),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,(R u106 Z2989 106)⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R Z4615 u102 102),(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1307,Z6032,Z1307,Z1307⟩,⟨(R u106 Z2279 106),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3357⟩,⟨⟨(R u79 Z556 79),(R Z4871 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1489 93),Z6360,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2527 49),Z3677⟩⟩,⟨⟨⟨Z35,Z4070,Z35,Z35⟩,⟨(R Z986 u91 91),Z5329,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1824,(R (R Z6782 u16 16) u80 80),Z1824,Z1824⟩,(R Z2786 u102 102)⟩,⟨⟨Z187,Z4382,Z187,Z187⟩,⟨(R Z1145 u88 88),(R Z5608 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2096 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨(R u24 Z369 24),Z4737,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1349,Z6116,Z1349,Z1349⟩,⟨(R u45 Z2331 45),Z7490,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3454⟩,⟨⟨Z599,Z4952,Z599,Z599⟩,⟨(R u29 Z1509 29),Z6436,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2575,Z3765⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4126,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1003,(R Z5386 u102 102),Z1003,Z1003⟩,⟨Z1847,(R Z6840 u104 104),Z1847,Z1847⟩,Z2846⟩,⟨⟨Z247,Z4449,Z247,Z247⟩,⟨(R Z1197 u88 88),(R Z5723 u102 102),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2185 106),(R (R (R Z7421 u16 16) u59 59) u80 80),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3208⟩,⟨⟨Z460,Z4788,Z460,Z460⟩,⟨(R u27 Z1415 27),Z6196,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R Z2456 u64 64),(R Z7617 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3545⟩,⟨⟨(R Z695 u16 16),(R Z5003 u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z6541,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,(R u113 Z2617 113),Z3825⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4174,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1035,Z5459,Z1035,Z1035⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z6944 u16 16) u59 59) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u49 Z2901 49)⟩,⟨⟨Z290,(R Z4556 u102 102),Z290,Z290⟩,⟨(R u24 Z1216 24),Z5956,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2238 u111 111),(R (R Z7448 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3316 u124 124)⟩,⟨⟨Z502,(R Z4817 u102 102),Z502,Z502⟩,⟨Z1450,(R (R Z6296 u16 16) u80 80),Z1450,Z1450⟩,⟨(R u113 Z2509 113),(R Z7742 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5088,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6604 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2678 u124 124),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4016 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,(R Z5160 u102 102),Z933,Z933⟩,⟨Z1799,Z6692,Z1799,Z1799⟩,Z2757⟩,⟨⟨Z166,(R Z4334 u102 102),Z166,Z166⟩,⟨(R u24 Z1098 24),(R Z5542 u102 102),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2041,(R (R Z7199 u16 16) u80 80),Z2041,Z2041⟩,(R Z2994 u124 124)⟩,⟨⟨(R u79 Z343 79),Z4686,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1322,Z6052,Z1322,Z1322⟩,⟨(R u45 Z2297 45),(R (R (R Z7472 u16 16) u59 59) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3375⟩,⟨⟨Z569,Z4896,Z569,Z569⟩,⟨(R u93 Z1495 93),Z6380,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2531 49),Z3703⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4084,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z991,Z5336,Z991,Z991⟩,⟨Z1828,(R (R Z6786 u16 16) u80 80),Z1828,Z1828⟩,(R Z2810 u39 39)⟩,⟨⟨Z191,Z4403,Z191,Z191⟩,⟨(R u24 Z1149 24),(R Z5621 u102 102),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7406 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4742 u102 102),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1355,Z6136,Z1355,Z1355⟩,⟨(R u45 Z2338 45),(R Z7499 u59 59),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3488⟩,⟨⟨Z606,Z4962,Z606,Z606⟩,⟨(R u93 Z1529 93),Z6496,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2587 49),Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4146,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1007 24),Z5418,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1854,(R Z6856 u104 104),Z1854,Z1854⟩,(R u24 Z2853 24)⟩,⟨⟨Z261,Z4454,Z261,Z261⟩,⟨(R u24 Z1203 24),Z5745,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2189,(R (R (R Z7436 u16 16) u80 80) u104 104),Z2189,Z2189⟩,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z483 u42 42),Z4795,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u27 Z1419 27),Z6212,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7703 u59 59),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3564⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z5012 u102 102),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R Z1654 u88 88),Z6556,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u60 Z2646 60),Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4258,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1039,(R Z5476 u102 102),Z1039,Z1039⟩,⟨Z1936,(R (R (R Z7074 u16 16) u80 80) u104 104),Z1936,Z1936⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z297 u102 102),Z4574,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u24 Z1220 24),Z5980,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u60 Z2248 60),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3320⟩,⟨⟨Z506,Z4827,Z506,Z506⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z6313 u16 16) u80 80),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u113 Z2513 113),Z7749,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5097,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1733 u42 42),(R Z6620 u104 104),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u49 Z2688 49),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z946,Z5183,Z946,Z946⟩,⟨(R u103 Z1810 103),(R (R Z6712 u59 59) u64 64),(R u103 Z1810 103),(R u103 Z1810 103)⟩,Z2773⟩,⟨⟨Z179,Z4349,Z179,Z179⟩,⟨Z1127,Z5577,Z1127,Z1127⟩,⟨Z2045,Z7244,Z2045,Z2045⟩,(R (R Z3049 u91 91) u124 124)⟩,⟨⟨Z354,Z4696,Z354,Z354⟩,⟨Z1330,(R Z6072 u104 104),Z1330,Z1330⟩,⟨(R u109 Z2314 109),(R (R Z7480 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3412⟩,⟨⟨Z580,(R Z4912 u102 102),Z580,Z580⟩,⟨(R u29 Z1501 29),(R Z6396 u59 59),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2551 113),Z3735⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4099,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z995 24),Z5363,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1832,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1832,Z1832⟩,(R u103 Z2823 103)⟩,⟨⟨(R u1 Z195 1),Z4426,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1158 24),Z5645,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u106 Z2164 106),(R (R Z7412 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4749,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1359,Z6156,Z1359,Z1359⟩,⟨(R u109 Z2359 109),Z7552,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3496⟩,⟨⟨(R Z613 u80 80),(R Z4970 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1533 93),Z6512,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2603 113),Z3800⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4154 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,Z5426,Z1018,Z1018⟩,⟨Z1864,(R (R Z6886 u16 16) u80 80),Z1864,Z1864⟩,Z2868⟩,⟨⟨Z268,(R Z4519 u102 102),Z268,Z268⟩,⟨(R u24 Z1207 24),(R Z5802 u102 102),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2219,(R (R Z7440 u16 16) u80 80),Z2219,Z2219⟩,Z3305⟩,⟨⟨Z491,Z4803,Z491,Z491⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z6228 u59 59),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),(R Z7730 u59 59),(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,Z3574⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z5025 u102 102),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6572 u104 104),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2661,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4278 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1044 29),Z5499,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1945,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1945,Z1945⟩,(R u60 Z2947 60)⟩,⟨⟨(R Z323 u39 39),(R Z4599 u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1227 24),(R Z6000 u104 104),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2260,(R (R Z7457 u16 16) u80 80),Z2260,Z2260⟩,Z3328⟩,⟨⟨Z521,Z4849,Z521,Z521⟩,⟨(R u29 Z1471 29),(R (R Z6324 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2518 113),(R (R Z7775 u64 64) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3641⟩,⟨⟨Z905,(R Z5106 u102 102),Z905,Z905⟩,⟨(R u106 Z1752 106),Z6636,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u113 Z2719 113),(R Z3938 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4051,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,Z5316,Z969,Z969⟩,⟨Z1820,Z6766,Z1820,Z1820⟩,Z2782⟩,⟨⟨Z183,Z4354,Z183,Z183⟩,⟨Z1141,Z5602,Z1141,Z1141⟩,⟨Z2050,Z7323,Z2050,Z2050⟩,(R u60 Z3067 60)⟩,⟨⟨Z360,Z4714,Z360,Z360⟩,⟨Z1337,Z6088,Z1337,Z1337⟩,⟨(R u109 Z2323 109),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3433⟩,⟨⟨(R Z590 u16 16),Z4941,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1505 29),(R Z6420 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2555 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4104,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,Z5377,Z999,Z999⟩,⟨Z1836,Z6809,Z1836,Z1836⟩,Z2840⟩,⟨⟨(R u65 Z232 65),(R Z4434 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1192,Z5713,Z1192,Z1192⟩,⟨(R u106 Z2178 106),(R (R Z7417 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3195⟩,⟨⟨(R u65 Z446 65),Z4763,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R u27 Z1383 27) u31 31) u59 59),(R (R Z6176 u16 16) u80 80),(R (R (R u27 Z1383 27) u31 31) u59 59),(R (R (R u27 Z1383 27) u31 31) u59 59)⟩,⟨(R u45 Z2383 45),Z7582,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3503⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4980,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1581 93),(R Z6528 u59 59),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2613 113),Z3817⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4167,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1025,Z5433,Z1025,Z1025⟩,⟨Z1868,(R (R (R Z6938 u16 16) u80 80) u104 104),Z1868,Z1868⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z281,Z4536,Z281,Z281⟩,⟨(R u24 Z1211 24),(R Z5812 u102 102),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2231,(R (R Z7444 u16 16) u80 80),Z2231,Z2231⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R u106 Z498 106),Z4811,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u60 Z1429 60),Z6276,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u49 Z2505 49),Z7734,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3596⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z5047,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6588,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2670,Z3876⟩⟩,⟨⟨⟨Z149,Z4296,Z149,Z149⟩,⟨(R u93 Z1070 93),Z5517,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2016 103),(R Z7126 u59 59),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u60 Z2961 60)⟩,⟨⟨(R u103 Z330 103),(R Z4604 u102 102),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1286 93),Z6016,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2270 106),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3339⟩,⟨⟨(R u79 Z543 79),(R Z4859 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u93 Z1484 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2523 49),(R (R Z7801 u59 59) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3649⟩,⟨⟨Z920,Z5116,Z920,Z920⟩,⟨Z1765,Z6656,Z1765,Z1765⟩,Z2742,Z3986⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26036 ok26036)
