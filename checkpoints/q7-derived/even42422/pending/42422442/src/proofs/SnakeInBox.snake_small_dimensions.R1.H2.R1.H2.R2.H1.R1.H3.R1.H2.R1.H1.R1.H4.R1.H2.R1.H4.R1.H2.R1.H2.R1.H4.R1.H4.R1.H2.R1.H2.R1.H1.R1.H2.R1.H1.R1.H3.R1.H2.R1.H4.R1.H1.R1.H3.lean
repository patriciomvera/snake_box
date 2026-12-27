import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s33019 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 90170020102166) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1008922877850550356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 7896026213243641315372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693605) (lf 1130522263658627092) (lf 7315693605) (lf 7315693605))) (node (node (lf 84122371432583) (lf 3539321) (lf 8560262118987189125158) (lf 84122371432583)) (node (lf 1062944631225090188) (lf 819734301850910736) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 954858784151896110) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 1130533264412213352) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659219) (lf 1008895936929988632) (lf 8781695115361749106744) (lf 10134659219)) (node (lf 65424767508519) (lf 7527055291976643887128) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 7527136373262611120182) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298262528114529304756) (lf 9076626821371245559816) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5972893705) (lf 100060390514742) (lf 9076897090125446414440) (lf 5972893705)) (node (lf 1414164371881738282) (lf 9297933724652820332584) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1827019) (lf 123151745400904) (lf 1827019) (lf 1827019)) (node (lf 3416479) (lf 8707908114877520871436) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1089541) (lf 3457359) (lf 91270471270436) (lf 1089541)) (node (lf 57727112241189) (lf 6346364587667236257808) (lf 57727112241189) (lf 57727112241189)) (node (lf 47834057990151) (lf 94565516771372) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274567) (lf 140754334023716) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 3539327) (lf 127556503011396) (lf 13624254603)) (node (lf 1071961176664260774) (lf 79170072281104) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1835152) (lf 7896161322331974303790) (lf 1835152) (lf 1835152)) (node (lf 62129856700463) (lf 78074452492296) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117110136283283) (lf 918826693899681832) (lf 8560262135479863541828) (lf 117110136283283)) (node (lf 135802505322663) (lf 819738699897421848) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164759) (lf 7896125297933001785398) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913385) (lf 1153030365385375752) (lf 7986913385) (lf 7986913385))) (node (node (lf 972878684850667656) (lf 105557948653632) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389140541) (lf 7896026211044618059816) (lf 8389140541) (lf 8389140541)) (node (lf 1024093) (lf 7896161338824648720460) (lf 1024093) (lf 1024093)) (node (lf 3440925) (lf 1153030365788028942) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 8560118002699601379364) (lf 13221666949)) (node (lf 128104447385737) (lf 7822176171160722800656) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745221) (lf 963864885774172204) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 16846258284) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787531) (lf 963859940119330832) (lf 134154915053656) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 9298113855443775946768) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 864790089333997620) (lf 64327135043605) (lf 64327135043605)) (node (lf 202317723697256) (lf 1153003977105915912) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 100615582834835) (lf 94568939651116) (lf 8560262136579375169606) (lf 100615582834835)) (node (lf 31339772715033) (lf 954846689523990552) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973401673) (lf 918839882200711232) (lf 5973401673) (lf 5973401673)) (node (lf 2056435) (lf 1153056753664835592) (lf 2056435) (lf 2056435))) (node (node (lf 794689) (lf 105560633008192) (lf 794689) (lf 794689)) (node (lf 4362592303) (lf 7896125290236420390952) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 9298122900026426048596) (lf 1827031) (lf 1827031)) (node (lf 3375405) (lf 127553281785876) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10134610055) (lf 3309929) (lf 101166210285606) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 783705504831881232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710733) (lf 819750794927980590) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 1130531062973005892) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956871) (lf 819738699561877528) (lf 17181868148) (lf 9731956871)) (node (lf 134702322573477) (lf 6420241640352802766872) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771093) (lf 9298077846437966217268) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566517) (lf 1153012773199069192) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 864790095440904244) (lf 8707908156658962727000) (lf 1253401)) (node (lf 101717107875993) (lf 8265096191712208519192) (lf 101717107875993) (lf 101717107875993)) (node (lf 1008925627905638552) (lf 105560633098304) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 210014640521278) (lf 7969822179145682452492) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 99517413531813) (lf 1008918479804039244) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115624304824) (lf 783720898397323308) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 1130522262853320712) (lf 1925351) (lf 1925351)) (node (lf 3522871) (lf 9076680871163843870740) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 8560036930209727168534) (lf 1335429)) (node (lf 127005875314855) (lf 1008923970718318659) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377247941) (lf 864785691287486508) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 1130538756333289492) (lf 15906709733) (lf 15906709733))) (node (node (lf 92918464454789) (lf 3391869) (lf 9076870032243798425638) (lf 92918464454789)) (node (lf 25841409253391) (lf 8264961079325340647440) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556239) (lf 1135002771931070510) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127590605) (lf 140754334580840) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161207443) (lf 83570400452632) (lf 1153051259327840312) (lf 14161207443)) (node (lf 65424633159703) (lf 783709905562746904) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511405016791359471638) (lf 8265006136212335362102) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974935) (lf 8560172030501967134728) (lf 974935) (lf 974935))) (node (node (lf 101715094462613) (lf 954863187500105782) (lf 1153055660864077932) (lf 101715094462613)) (node (lf 2056381) (lf 7895990182247599030312) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 116555749425224) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 9003074034455920082956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 8707610890496253411364) (lf 2483134469)) (node (lf 31338833158153) (lf 7084234350616960499728) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023044231) (lf 7896125292435443646508) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798663) (lf 1130512369261789222) (lf 7986798663) (lf 7986798663))) (node (node (lf 909820592747806859) (lf 774708755769425936) (lf 135253084520516) (lf 909820592747806859)) (node (lf 8781505959233624260750) (lf 79172353982480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7718215763) (lf 963865985285799982) (lf 7718215763) (lf 7718215763)) (node (lf 110620845065368920025317422) (lf 6124985639985762959368) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136283269) (lf 1008898686447255592) (lf 9076770969544670511172) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 8264961083723387158552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 963870381587415094) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986815033) (lf 9002983960264349253640) (lf 7986815033) (lf 7986815033))) (node (node (lf 761869) (lf 105558351306816) (lf 761869) (lf 761869)) (node (lf 499757) (lf 7527136365566029725736) (lf 499757) (lf 499757)) (node (lf 14832804045) (lf 1008918474234003532) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 6789077440436839301140) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 7969885242734605287460) (lf 1006706695)) (node (lf 1044928033423917192) (lf 9297915697060171284496) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12101532535098123534404) (lf 1135001672419770412) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7584161893) (lf 2097403) (lf 7584161893) (lf 7584161893))) (node (node (lf 112711552835717) (lf 1008913528579162128) (lf 130857453863016) (lf 112711552835717)) (node (lf 64325255864371) (lf 1008885488885170192) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726246480931749908) (lf 8265006135112823734324) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896691) (lf 7305649318299359805448) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429659287) (lf 864786796906020910) (lf 9076770970644182138950) (lf 14429659287)) (node (lf 35737953542169) (lf 1134990677303164952) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288981) (lf 1008911876090298432) (lf 6510288981) (lf 6510288981)) (node (lf 1711436585663037500) (lf 9002677717688710758412) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 303139) (lf 13086867528) (lf 303139) (lf 303139)) (node (lf 516143) (lf 1008898681950814248) (lf 516143) (lf 516143)) (node (lf 17248821471) (lf 1008923971792142422) (lf 17248821471) (lf 17248821471)) (node (lf 3359023) (lf 135249863294996) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 127554489745446) (lf 13355901063)) (node (lf 59926403915789) (lf 8264925050528321617936) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124496039062568972) (lf 819750797209681966) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15772246187) (lf 1130538759554515012) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222791) (lf 83567716098072) (lf 8560172056890246201400) (lf 11745222791)) (node (lf 134702591025301) (lf 774702703623634968) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 98963563331636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 64328208916533) (lf 118756383326216) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1677910025) (lf 98966985883700) (lf 1153049062452035672) (lf 1677910025)) (node (lf 106115288604825) (lf 963853890657894424) (lf 106115288604825) (lf 106115288604825)) (node (lf 778333) (lf 954868681635692608) (lf 778333) (lf 778333)) (node (lf 17249042656) (lf 7969876222341210996748) (lf 17249042656) (lf 17249042656))) (node (node (lf 125906229436549) (lf 117658683621454) (lf 125906229436549) (lf 125906229436549)) (node (lf 140750441922744) (lf 783720900679024684) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 1130537656016338952) (lf 1990891) (lf 1990891)) (node (lf 3506491) (lf 9076689878363098628116) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 130851950936086) (lf 1335431)) (node (lf 6715398561535624495238) (lf 123152819290147) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026932878448541828) (lf 7896071249239915102252) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443613413) (lf 1130504671606538262) (lf 16443613413) (lf 16443613413))) (node (node (lf 684626317392527492) (lf 3506557) (lf 127555697705016) (lf 684626317392527492)) (node (lf 11142328850567594852390) (lf 7527136352371890192400) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322920480632667160590) (lf 8265060175009817395246) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1135037413930598572) (lf 140754334629998) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3556974613) (lf 1135014318682636312) (lf 1153056756886061112) (lf 3556974613)) (node (lf 93696104730989123407757334) (lf 810731500642664472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 100060793208886) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 9076680864566774104072) (lf 7986798679) (lf 7986798679))) (node (node (lf 119309428007063) (lf 963877534855512118) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466539) (lf 7527082322370501181480) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 1135024762163740744) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 1153012773601722382) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 108862657576996) (lf 9463472261)) (node (lf 101716168335525) (lf 7822104113566684741648) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035945575395639430) (lf 954857684640317484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 1130537658029604902) (lf 16577798375) (lf 16577798375))) (node (node (lf 3020038157) (lf 819734301515366416) (lf 129755660517446) (lf 3020038157)) (node (lf 7717953587) (lf 918813496337596432) (lf 7717953587) (lf 7717953587)) (node (lf 14295916691) (lf 7084369478396991160372) (lf 14295916691) (lf 14295916691)) (node (lf 16040935598) (lf 8781316786604770230280) (lf 16040935598) (lf 16040935598))) (node (node (lf 7822230218758660702340) (lf 1134999476013858856) (lf 9076843027138708570180) (lf 7822230218758660702340)) (node (lf 1515577) (lf 864774696573861912) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 7896161326730020814902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852466233) (lf 8781695088973470040072) (lf 7852466233) (lf 7852466233))) (node (node (lf 14899724438) (lf 954870336271843392) (lf 14899724438) (lf 14899724438)) (node (lf 12953559213) (lf 864783494948585512) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 116555749425230) (lf 6510338135) (lf 6510338135)) (node (lf 3260709) (lf 8707601874500905631764) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3490145) (lf 8560262117887677497380) (lf 2617368583)) (node (lf 3154485291) (lf 774698305577123856) (lf 3154485291) (lf 3154485291)) (node (lf 7181295691) (lf 810743595673223214) (lf 7181295691) (lf 7181295691)) (node (lf 7047028777) (lf 1130531062167699512) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828891447050372) (lf 1134996725959720976) (lf 130857722298476) (lf 918828891447050372)) (node (lf 64324987297813) (lf 6715371531134182948888) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530389) (lf 954862082686779444) (lf 119311307530389) (lf 119311307530389)) (node (lf 16309182643) (lf 8781388844198808289288) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159251) (lf 954858784151855150) (lf 9076843028238220197958) (lf 12282159251)) (node (lf 4362543145) (lf 8265060162915189489688) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 7822338327135587500096) (lf 6510288969) (lf 6510288969)) (node (lf 141304224719085) (lf 108861046964236) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1351843) (lf 123158389325896) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 8265105207707556298792) (lf 12819292335) (lf 12819292335)) (node (lf 17248821465) (lf 1130481580922486792) (lf 17248821465) (lf 17248821465)) (node (lf 3375413) (lf 7969822183543728963604) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40133315338245) (lf 3391859) (lf 17181229094) (lf 40133315338245)) (node (lf 95119232770189) (lf 810727102596153360) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980293) (lf 864786791201767470) (lf 13758980293) (lf 13758980293)) (node (lf 62129722712109) (lf 1130537660177088582) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1140973577) (lf 107212584894488) (lf 7969885253729721565240) (lf 1140973577)) (node (lf 9002857885867424759972) (lf 7895981166252251250712) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 954862084565925940) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 134149546344456) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48929945346057) (lf 1008905279020490804) (lf 1153052360986968152) (lf 48929945346057)) (node (lf 864792845495894168) (lf 1134990677303492632) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778315) (lf 9298122889031309770816) (lf 778315) (lf 778315)) (node (lf 17248813248) (lf 7969885229540465754124) (lf 17248813248) (lf 17248813248))) (node (node (lf 8412526037914533249156) (lf 123158389325902) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 614467) (lf 810742496161595436) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 1130531059214909452) (lf 1990819) (lf 1990819)) (node (lf 3408193) (lf 9002983966861419020308) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597579) (lf 3490125) (lf 9076626829067826954262) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1135030262339436640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834058006599) (lf 918828887084433452) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547813) (lf 1130534358420930582) (lf 16443547813) (lf 16443547813))) (node (node (lf 756688309946753156) (lf 3408255) (lf 135252279214136) (lf 756688309946753156)) (node (lf 91277957943849737030778894) (lf 8265006115321614434320) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101173905) (lf 963865983540903982) (lf 15101173905) (lf 15101173905)) (node (lf 1135037413527748780) (lf 76974940848136) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5704687637) (lf 819747502097350696) (lf 8781541999571487998020) (lf 5704687637)) (node (lf 101717107859607) (lf 8264952076524132401176) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 100063074910262) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805928128694) (lf 8707754990291166740488) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 119309428007049) (lf 100066497790006) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548349) (lf 810740299420041256) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 954875276826361932) (lf 8389369941) (lf 8389369941)) (node (lf 3162391) (lf 130851414065166) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 130852890460196) (lf 10000375941)) (node (lf 128105521160359) (lf 6641584550441164013584) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 1135001672419491884) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 16845930564) (lf 16040911047) (lf 16040911047))) (node (node (lf 5167489029) (lf 89619861930000) (lf 17181491270) (lf 5167489029)) (node (lf 12148170899) (lf 79172354031632) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 7896026217641687826484) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171752) (lf 7231799291609604079624) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 47832447000599) (lf 107213927022636) (lf 9076870048736472842308) (lf 47832447000599)) (node (lf 3825655861) (lf 864774698855563288) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 963870383332311094) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338862694456) (lf 9003083039456151584776) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 532505) (lf 1008911880586788928) (lf 532505) (lf 532505)) (node (lf 16980091053) (lf 963862685005971496) (lf 16980091053) (lf 16980091053)) (node (lf 778327) (lf 1135024762163740750) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 7969741118750436147220) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 1153049058962374692) (lf 9597689991)) (node (lf 11611234443) (lf 774698308261478416) (lf 11611234443) (lf 11611234443)) (node (lf 15772246155) (lf 810743597954924590) (lf 15772246155) (lf 15772246155)) (node (lf 128108541542568) (lf 1130538758749208632) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 43433863536651) (lf 878296495538143256) (lf 134156391448686) (lf 43433863536651)) (node (lf 93091568025196665124454420) (lf 756688305516773400) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134705007239381) (lf 918833285265195060) (lf 134705007239381) (lf 134705007239381)) (node (lf 68727329415253) (lf 7305658325498614562824) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14429642887) (lf 1008913530592428078) (lf 9076870049835984470086) (lf 14429642887)) (node (lf 101717107974313) (lf 1008889885857792024) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311441764505) (lf 9298077853035035983936) (lf 119311441764505) (lf 119311441764505)) (node (lf 9445872513899808129212) (lf 130851279847436) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1351717) (lf 138551552344136) (lf 1351717) (lf 1351717)) (node (lf 4362592313) (lf 1134999473396514856) (lf 4362592313) (lf 4362592313)) (node (lf 1925349) (lf 16845438984) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 9076626827968315326484) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 9076626837863919976486) (lf 40134926082057)) (node (lf 130303739076749) (lf 8264952072126085890064) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832738501) (lf 864786793483468846) (lf 14832738501) (lf 14832738501)) (node (lf 68727060930637) (lf 1130534362850115672) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956873) (lf 963859940656201752) (lf 8560262128882793775160) (lf 9731956873)) (node (lf 9002857885867424645268) (lf 6641611576436974796824) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 1008905280094470196) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513980628) (lf 7305739390291907379208) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5972893717) (lf 864791194952532022) (lf 8781713156148537688168) (lf 5972893717)) (node (lf 499755) (lf 774711500119310376) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 954875276826345544) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 8781623033578455236620) (lf 3219847) (lf 3219847))) (node (node (lf 56628540153895) (lf 138546787237955) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663171) (lf 810742498443296812) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 16845537300) (lf 7852597349) (lf 7852597349)) (node (lf 3178821) (lf 9076870022348193775636) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 1106053) (lf 3162439) (lf 8560027923010472411158) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 116555749425219) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 8264961094718503436332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 1130531059751780372) (lf 7852564549) (lf 7852564549))) (node (node (lf 92918464454791) (lf 3187075) (lf 8781695105466144456742) (lf 92918464454791)) (node (lf 1062952877763674252) (lf 819734302253563920) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886822541) (lf 963865983540854830) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824868412175078228012) (lf 1130534363923857512) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12013707411) (lf 1008889885857701912) (lf 9003056044246666379320) (lf 12013707411)) (node (lf 65424767508503) (lf 783709903281045528) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 864791189248278582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041811574325428) (lf 1153022668803866632) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5973155865) (lf 107214598111286) (lf 1153055660595642472) (lf 5973155865)) (node (lf 1564861) (lf 7084333443002902364200) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 7516831816) (lf 2056415) (lf 2056415)) (node (lf 3449251) (lf 8781695091172493295628) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 3490127) (lf 6789149506826970382372) (lf 872488965)) (node (lf 31338833174537) (lf 6420151563962208682000) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217785703672605851654) (lf 1135001672419442732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 16845684774) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 734170311808974864) (lf 129755526299716) (lf 11476787339)) (node (lf 1071952929991475342) (lf 954842291477479440) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15034056848) (lf 954858786031042606) (lf 15034056848) (lf 15034056848)) (node (lf 7449960527) (lf 1152999579059339272) (lf 7449960527) (lf 7449960527))) (node (node (lf 99516071190661) (lf 92369916117032) (lf 8707836088069808390212) (lf 99516071190661)) (node (lf 135801968320663) (lf 7527091320773662916632) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 8265060179407863906358) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913369) (lf 8560262102494514708488) (lf 7986913369) (lf 7986913369))) (node (node (lf 972878684850651272) (lf 107215269199936) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094074925) (lf 8264961092519480180776) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 954875278705459276) (lf 15101305045) (lf 15101305045)) (node (lf 3473693) (lf 1153040261392826382) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 8707691955289546227748) (lf 13221798021)) (node (lf 128105521160329) (lf 7895963147455695224848) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166948361) (lf 9298122878036193493036) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 16846274670) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95117487743109) (lf 963849490866397200) (lf 135254426697816) (lf 95117487743109)) (node (lf 1482805) (lf 8265105194513416765456) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 7527136372163099492404) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 6125057697579801018376) (lf 1990771) (lf 1990771))) (node (node (lf 118207768879251) (lf 107213927350316) (lf 8707836089169320017990) (lf 118207768879251)) (node (lf 3825655849) (lf 963853888912949272) (lf 3825655849) (lf 3825655849)) (node (lf 48934106505241) (lf 105558351347776) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056427) (lf 6789068428839538032652) (lf 2056427) (lf 2056427))) (node (node (lf 4362280977) (lf 1135012670153392192) (lf 4362280977) (lf 4362280977)) (node (lf 532543) (lf 8265060171711282511912) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 1008922872280514644) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 129752305074196) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 107763280150566) (lf 11208351879)) (node (lf 1417261) (lf 783705505234534416) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 7822239238048180518958) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 1130533261996294212) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387271) (lf 864780748853870616) (lf 17181884534) (lf 96216999387271)) (node (lf 103916265447589) (lf 6641602569237720039448) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206597) (lf 954862082686828596) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852564533) (lf 101164197019656) (lf 7852564533) (lf 7852564533))) (node (node (lf 1677910037) (lf 98966985834548) (lf 8781695132953935151192) (lf 1677910037)) (node (lf 106115288703145) (lf 954846691403137048) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311374647448) (lf 1135012667535769664) (lf 119311374647448) (lf 119311374647448)) (node (lf 210014103650366) (lf 8560117989505461846028) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 95119098552453) (lf 112157702848579) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231151800) (lf 7822203208151649861676) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 1130531058946473992) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 7969885233938512265236) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 108861718052886) (lf 1597573)) (node (lf 127004935774343) (lf 1008923977362178134) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111747289221) (lf 7527136367765052981292) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 140754333892628) (lf 16443580645) (lf 16443580645))) (node (node (lf 92919001325701) (lf 3416479) (lf 107764488110136) (lf 92919001325701)) (node (lf 61026049810471) (lf 819734304535265296) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 918829986730311726) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590573) (lf 140754334613612) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 945853788350218387) (lf 107212585173016) (lf 9076870042139403075640) (lf 945853788350218387)) (node (lf 93696104730989123407855654) (lf 9297942723055982067736) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215052822) (lf 864791191529979958) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974903) (lf 8707745983091911983112) (lf 974903) (lf 974903))) (node (node (lf 119307280507029) (lf 954863182198366262) (lf 1153056760509939822) (lf 119307280507029)) (node (lf 1564851) (lf 8264925063722461151272) (lf 1564851) (lf 1564851)) (node (lf 1126021967398977738) (lf 1135023662652096584) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3383707) (lf 9003083041655174840332) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 1153012775078117412) (lf 2483200005)) (node (lf 57728185999397) (lf 684626313029550096) (lf 57728185999397) (lf 57728185999397)) (node (lf 126458200121538) (lf 8265060173910305767468) (lf 126458200121538) (lf 126458200121538)) (node (lf 7986798631) (lf 1130522264866586662) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 783715955024183312) (lf 17181474884) (lf 1155085)) (node (lf 1466419) (lf 1134986279256653840) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 9298122879135705120814) (lf 5704933395) (lf 5704933395)) (node (lf 16040935654) (lf 6789068426640514777096) (lf 16040935654) (lf 16040935654))) (node (node (lf 810731505810817156) (lf 1008898681950724136) (lf 1153040265016705092) (lf 810731505810817156)) (node (lf 9076626847213796245654) (lf 819738702581776408) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 1008906378532208694) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986683961) (lf 9076770936559321677832) (lf 7986683961) (lf 7986683961))) (node (node (lf 1279072875734794252) (lf 107215269249088) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8389107757) (lf 864783492666884136) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 9298167931624653324364) (lf 16980353237) (lf 16980353237)) (node (lf 3178789) (lf 7969669061156398088212) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 8560181053094384680996) (lf 1543577607)) (node (lf 1044936279962468488) (lf 6641602564839673528336) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12101460469257547055112) (lf 7084360467899201519662) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7584161865) (lf 1130511270958104632) (lf 7584161865) (lf 7584161865))) (node (node (lf 774698310208405636) (lf 89619862257680) (lf 134155988795496) (lf 774698310208405636)) (node (lf 29140480991253) (lf 9298167898639304491024) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 864790092018352180) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662547) (lf 7969732104954111623176) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834823) (lf 864786790463569966) (lf 1153040265150922822) (lf 100615582834823)) (node (lf 4362543157) (lf 918817892102406168) (lf 4362543157) (lf 4362543157)) (node (lf 5973385289) (lf 105560633049152) (lf 5973385289) (lf 5973385289)) (node (lf 1711436585662906428) (lf 9076464693983683182604) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 319523) (lf 116553870278723) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 92366493564968) (lf 12953575607) (lf 12953575607)) (node (lf 15101305049) (lf 9298167937122211463254) (lf 15101305049) (lf 15101305049)) (node (lf 3408175) (lf 17181081620) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13356032135) (lf 3408241) (lf 129753513033766) (lf 13356032135)) (node (lf 11068316684945203691532) (lf 783705507516235792) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12249124504285601153036) (lf 9297978763947629002798) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9224444023324234301610) (lf 140754334285892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 783705509597364358) (lf 107212584845336) (lf 8781532985775163473976) (lf 783705509597364358)) (node (lf 134702859460773) (lf 7527046284777389129752) (lf 134702859460773) (lf 134702859460773)) (node (lf 8117540287063797563540) (lf 1135006070466002996) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 112434676543674628493180980) (lf 127552476479496) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3825410071) (lf 954862087988478004) (lf 8781713147352444665944) (lf 3825410071)) (node (lf 864792845495992488) (lf 9298122867041077215256) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761939) (lf 9298113881832055013440) (lf 761939) (lf 761939)) (node (lf 17249042624) (lf 8560172032700990390284) (lf 17249042624) (lf 17249042624))) (node (node (lf 6641602578041397330052) (lf 117653516173379) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140750441906360) (lf 6715425585324827770924) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925315) (lf 1130538755527983112) (lf 1925315) (lf 1925315)) (node (lf 3522875) (lf 8560262109091584475156) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 135249997512726) (lf 1597575)) (node (lf 8486322024707362447522) (lf 123156241973344) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1026937276495052932) (lf 8265006130714777223212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 1130511268676403222) (lf 15906676933) (lf 15906676933))) (node (node (lf 756683911430455428) (lf 3539325) (lf 129754720993336) (lf 756683911430455428)) (node (lf 11142328842320922066958) (lf 864770298527350800) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12322920488879339945998) (lf 918829989012013102) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1067481769849749676) (lf 1130538762775740532) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5704458261) (lf 774711505823563816) (lf 7969885260326791331908) (lf 5704458261)) (node (lf 101717107957927) (lf 7527082313574408159256) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881991) (lf 954863182198407222) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 1153029265873731592) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094446217) (lf 1008906383028650038) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056371) (lf 810740297138339880) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 123152819290184) (lf 8389402717) (lf 8389402717)) (node (lf 3326217) (lf 107761669537806) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 118758262374436) (lf 10000343173)) (node (lf 92919941079177) (lf 7895891089861657165840) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575395639430) (lf 963864884029276204) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 1130538757541249062) (lf 15638257863) (lf 15638257863))) (node (node (lf 5167521805) (lf 864770297587589136) (lf 130855172161606) (lf 5167521805)) (node (lf 3691405331) (lf 954842291477528592) (lf 3691405331) (lf 3691405331)) (node (lf 16309215443) (lf 819754093060210740) (lf 16309215443) (lf 16309215443)) (node (lf 16040902830) (lf 1153002877594271752) (lf 16040902830) (lf 16040902830))) (node (node (lf 954862087049461892) (lf 810742501865848876) (lf 1153049061109858372) (lf 954862087049461892)) (node (lf 35737953558581) (lf 7822284261949826400280) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 954863184077553718) (lf 1777753) (lf 1777753)) (node (lf 7047159865) (lf 9076842994153359736840) (lf 7047159865) (lf 7047159865))) (node (node (lf 14899724430) (lf 963875884313002048) (lf 14899724430) (lf 14899724430)) (node (lf 16980123837) (lf 918826688061177896) (lf 16980123837) (lf 16980123837)) (node (lf 6510338127) (lf 1135023662652096590) (lf 6510338127) (lf 6510338127)) (node (lf 3309861) (lf 8781388850795878055956) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617434119) (lf 3514795) (lf 9076770951952484466724) (lf 2617434119)) (node (lf 3020251147) (lf 774698305979777040) (lf 3020251147) (lf 3020251147)) (node (lf 99740291179273090748661770) (lf 7822230230848925761582) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807456308923179341512744) (lf 1130533261190987832) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 918828891648401540) (lf 1134986279256612880) (lf 134156257230956) (lf 918828891648401540)) (node (lf 93089501971846011145191444) (lf 7084306412609045069848) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470319301) (lf 1008905279020531764) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 1153011673687425032) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 963865983540813870) (lf 1153049061244076102) (lf 14429642899)) (node (lf 4362543129) (lf 918817894384107544) (lf 4362543129) (lf 4362543129)) (node (lf 6510288921) (lf 7896125303430559924288) (lf 6510288921) (lf 6510288921)) (node (lf 141304224653533) (lf 118756651761676) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1368227) (lf 10939662408) (lf 1368227) (lf 1368227)) (node (lf 1564855) (lf 963862686750916648) (lf 1564855) (lf 1564855)) (node (lf 1153045214564942040) (lf 1130484879457419272) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391797) (lf 8560117993903508357140) (lf 3391797) (lf 3391797)))) (node (node (node (lf 22541666230281) (lf 3277173) (lf 7305739406784581795878) (lf 22541666230281)) (node (lf 130303739125925) (lf 810727102998806544) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980237) (lf 7822284274044454305838) (lf 13758980237) (lf 13758980237)) (node (lf 68726792478765) (lf 1130538759688732742) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1140957193) (lf 954852741401444376) (lf 8781541992974418231352) (lf 1140957193)) (node (lf 9002857885867424759956) (lf 8264916047727113371672) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 9298113875234985246772) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664461493) (lf 135249057988616) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48932092846103) (lf 1008913530995081268) (lf 9076897081329353392216) (lf 48932092846103)) (node (lf 864792845361676440) (lf 6641602578033813061672) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 680011) (lf 1008911877164236864) (lf 680011) (lf 680011)) (node (lf 141304157438144) (lf 9076689873965052117004) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8412526040113556504708) (lf 10939662414) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 7822230229749414133804) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1130534357749841932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440961) (lf 1153040261795479572) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335443) (lf 3539277) (lf 7969876227838769135638) (lf 1335443)) (node (lf 1384489) (lf 1135030264486920288) (lf 1384489) (lf 1384489)) (node (lf 56630151028807) (lf 954857684640268332) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369543845) (lf 1130537656955863062) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3441023) (lf 17181376568) (lf 1006739467)) (node (lf 96218744414351) (lf 864770300809052176) (lf 96218744414351) (lf 96218744414351)) (node (lf 1835212) (lf 1008901980485697582) (lf 1835212) (lf 1835212)) (node (lf 1957999) (lf 6789032397843495747592) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 864783498371137576) (lf 9002902928456405270596) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 810731503327019032) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 1135007169977581622) (lf 135804250415255) (lf 135804250415255)) (node (lf 1112522164304265398) (lf 8781541966586139164680) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 828746454143238280) (lf 107214598438966) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575925) (lf 7084369471799921393704) (lf 4362575925) (lf 4362575925)) (node (lf 761941) (lf 963882476215320652) (lf 761941) (lf 761941)) (node (lf 3277079) (lf 17181032462) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 134151425392676) (lf 11074117765)) (node (lf 128104447402121) (lf 6715371526736136437776) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745223) (lf 7896161321232462676012) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 16845946950) (lf 16040911015) (lf 16040911015))) (node (node (lf 5167751181) (lf 107212047974416) (lf 127557845188696) (lf 5167751181)) (node (lf 16308936883) (lf 1134986279256702992) (lf 16308936883) (lf 16308936883)) (node (lf 48933972369477) (lf 8264961099116549947444) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657386792662171752) (lf 7305586267904576503816) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10256632912558071889926) (lf 954857684640227372) (lf 1153052359644790852) (lf 10256632912558071889926)) (node (lf 35737953558569) (lf 9298023787849274884120) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106603545) (lf 9298122883533751631926) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693418338057388088) (lf 9076870015751124008968) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 794649) (lf 1008911876090257472) (lf 794649) (lf 794649)) (node (lf 1135012671898681516) (lf 1008898681950765096) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 778319) (lf 123152819290190) (lf 778319) (lf 778319)) (node (lf 3260711) (lf 8781397857995132813332) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 9076870031144286797860) (lf 10134560903)) (node (lf 15772000427) (lf 9297933711458680799248) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 7084369475098456277038) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 128108541542568) (lf 140754334187576) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 43433863536647) (lf 783715955561054232) (lf 135255903092846) (lf 43433863536647)) (node (lf 93091568025198314593222676) (lf 7895963151853741735960) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510599237781) (lf 7822338320538517733428) (lf 121510599237781) (lf 121510599237781)) (node (lf 64329148440629) (lf 7969741112153366380552) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14429905047) (lf 95665028358190) (lf 1153052359779008582) (lf 14429905047)) (node (lf 101717107974297) (lf 83570400542744) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509721) (lf 954868679756595264) (lf 123709622509721) (lf 123709622509721)) (node (lf 9335178535360133824700) (lf 134149814779916) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 29140078370853) (lf 112155421147203) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 7084333445201925619756) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 1130504670667014152) (lf 1990885) (lf 1990885)) (node (lf 3408183) (lf 7305793440084505690132) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79790579942186610048679940) (lf 3424633) (lf 1153022670817132582) (lf 79790579942186610048679940)) (node (lf 130304812884109) (lf 810727105280507920) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480325) (lf 9298023799943902789678) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930605) (lf 1130537661385048152) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731940489) (lf 963853888912908312) (lf 8781623057767711047736) (lf 9731940489)) (node (lf 1499191) (lf 6715398552731947221016) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 9298167918430513791028) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513980596) (lf 7969822176946659196936) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31337759285257) (lf 864791188510081078) (lf 1153051262549065832) (lf 31337759285257)) (node (lf 516147) (lf 7895981175048344272936) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 112157702848584) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 9002983962463372509196) (lf 3293443) (lf 3293443))) (node (node (lf 30239724199943) (lf 963886874261880899) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728707) (lf 7084369473998944649260) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 1130504671472320532) (lf 7047258181) (lf 7047258181)) (node (lf 3195205) (lf 1153052356423565332) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 1138821) (lf 3211591) (lf 91269531746326) (lf 1138821)) (node (lf 100617059377319) (lf 1135023665269669972) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115941660810297348) (lf 819749697698054188) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 1130534358286712852) (lf 7852564517) (lf 7852564517))) (node (node (lf 92919001325703) (lf 3219847) (lf 9076843010646034153510) (lf 92919001325703)) (node (lf 1062952877763625100) (lf 7822239221555506102288) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854107422429315212) (lf 1008901980485648430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 1130537662458789992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161191059) (lf 1008913529116033048) (lf 9076843020541638803512) (lf 14161191059)) (node (lf 65424633258023) (lf 7895990173451506008088) (lf 65424633258023) (lf 65424633258023)) (node (lf 103366625961301253300994070) (lf 7822284278442500816950) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 7305793433487435923464) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846089) (lf 100066497511478) (lf 1153056760107286632) (lf 48932092846089)) (node (lf 1548467) (lf 783718698971414568) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 138546787237960) (lf 1728715) (lf 1728715)) (node (lf 3482023) (lf 9003056020057410568204) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3539279) (lf 7969741127546529169444) (lf 2483101701)) (node (lf 57728185999399) (lf 6641512492847125954576) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821732469624815622) (lf 918828887218683948) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 1130504672680280102) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 684626312694005776) (lf 130855037943876) (lf 13624270987)) (node (lf 1071961176664260750) (lf 963849490866438160) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 9298113871936450363438) (lf 1728595) (lf 1728595)) (node (lf 7449927727) (lf 5534689829625983565832) (lf 7449927727) (lf 7449927727))) (node (node (lf 117108257235077) (lf 954855490918711336) (lf 8781623064364780814404) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 819738700300075032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 918834387058524214) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913337) (lf 8707836055084459556872) (lf 7986913337) (lf 7986913337))) (node (node (lf 172045) (lf 918839882200670272) (lf 172045) (lf 172045)) (node (lf 499765) (lf 819747498674798632) (lf 499765) (lf 499765)) (node (lf 15101305037) (lf 8265105227498765598796) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 1153055654555844622) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3539291) (lf 7969876235535350530084) (lf 7231862348606289805445)) (node (lf 828755251310133384) (lf 8264898028930557345808) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259970569) (lf 1008900882047959084) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 16846323828) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787525) (lf 1008895936393117712) (lf 17181638744) (lf 112709673787525)) (node (lf 31339638579237) (lf 963849492611383312) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762089264516544363790356) (lf 864790089736650804) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913395) (lf 90169080578056) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268893319) (lf 1135001675037114412) (lf 8781623065464292442182) (lf 10268893319)) (node (lf 3825655833) (lf 1008889885857742872) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 954868679756546112) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 7969660049559096819724) (lf 2072701) (lf 2072701))) (node (node (lf 6510092305) (lf 1135014321366990912) (lf 6510092305) (lf 6510092305)) (node (lf 4228309039) (lf 918826690477129768) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 9298167936022699835476) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457325) (lf 130851816718356) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355835527) (lf 3211631) (lf 108862791794726) (lf 13355835527)) (node (lf 59926403964965) (lf 7822203192758487072784) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124504285601153092) (lf 7896026214343152943150) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726091) (lf 1130534361507938372) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745239183) (lf 864774695835664408) (lf 7305793459875714990136) (lf 11745239183)) (node (lf 101716973625493) (lf 6715389545532692463640) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 963869282075787316) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852433461) (lf 107761266884616) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759301653) (lf 107214463893556) (lf 9003056061838852423768) (lf 31337759301653)) (node (lf 106115288703129) (lf 9298113859841822457880) (lf 106115288703129) (lf 106115288703129)) (node (lf 123159866687640) (lf 7896161332227578953792) (lf 123159866687640) (lf 123159866687640)) (node (lf 1720439936224313406) (lf 8707691942095406694412) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 99517145063557) (lf 1135019264605519939) (lf 99517145063557) (lf 99517145063557)) (node (lf 1153027620231151800) (lf 7895990184446622285868) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1130533257969762312) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 8560181044298291658772) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 118757322850326) (lf 1138823)) (node (lf 100617059360903) (lf 117655261069379) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276964839618) (lf 864785691690139692) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15638241477) (lf 1130494776001740822) (lf 15638241477) (lf 15638241477))) (node (node (lf 92919001391241) (lf 3441021) (lf 108863999754296) (lf 92919001391241)) (node (lf 61026049777679) (lf 9297978747454954586128) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879339946054) (lf 7822338317239982850094) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127393965) (lf 1130537662861443182) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 1134996726496591896) (lf 1153052358839484472) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 6715425574329711493144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 9298023804341949300790) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986667575) (lf 8781532959386884407304) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462601) (lf 963870386754863158) (lf 1153056760912593012) (lf 101715094462601)) (node (lf 1564843) (lf 783718701655769128) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 1008923970718318664) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 1153052355886694412) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 101166076067876) (lf 4630683653)) (node (lf 57727112224777) (lf 7526956208386795044880) (lf 57727112224777) (lf 57727112224777)) (node (lf 117661100425350) (lf 918828889500385324) (lf 117661100425350) (lf 117661100425350)) (node (lf 6912794663) (lf 1130531060959739942) (lf 6912794663) (lf 6912794663))) (node (node (lf 3020005387) (lf 810737552788455440) (lf 118760544075846) (lf 3020005387)) (node (lf 3691421747) (lf 7822338300747308433424) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 1008901981559586862) (lf 14430150867) (lf 14430150867)) (node (lf 131407344877742) (lf 7969660047360073564168) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 954846693886673028) (lf 1008913530189774888) (lf 8707908145663846449220) (lf 954846693886673028)) (node (lf 9076653869361651826838) (lf 864774696171208728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 100063074959414) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852597337) (lf 1153040260990173192) (lf 7852597337) (lf 7852597337))) (node (node (lf 12751913102) (lf 954868685058244672) (lf 12751913102) (lf 12751913102)) (node (lf 1024061) (lf 7896071247040891846696) (lf 1024061) (lf 1024061)) (node (lf 16980353229) (lf 1135019264605814860) (lf 16980353229) (lf 16980353229)) (node (lf 3195173) (lf 1153003977911222292) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 8781541981979301953572) (lf 2617319431)) (node (lf 1044936279962452104) (lf 6715389541134645952528) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1663051) (lf 810743595270570030) (lf 1663051) (lf 1663051)) (node (lf 7584161833) (lf 1130512370469748792) (lf 7584161833) (lf 7584161833))) (node (node (lf 918813498284261508) (lf 79172353941520) (lf 135255500439656) (lf 918813498284261508)) (node (lf 64324987412517) (lf 1134986279256981520) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 918833285130944564) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880275) (lf 8560027915313891016712) (lf 16577880275) (lf 16577880275))) (node (node (lf 118207768879239) (lf 107214061240366) (lf 8707908146763358076998) (lf 118207768879239)) (node (lf 3825639465) (lf 7822338305145354944536) (lf 3825639465) (lf 3825639465)) (node (lf 48933972287513) (lf 1135012667535720512) (lf 48933972287513) (lf 48933972287513)) (node (lf 1711436585126035516) (lf 101164465455116) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 352291) (lf 116561319460936) (lf 352291) (lf 352291)) (node (lf 12953575599) (lf 7896161319033439420456) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474265) (lf 1135024762163953750) (lf 141302345474265) (lf 141302345474265)) (node (lf 3457327) (lf 7231952420594004721684) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 134151559610406) (lf 7305658333200028598407)) (node (lf 11068532865973856059428) (lf 6715425569931664982032) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827939107644646129676) (lf 864786790799114286) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 1130522267014070342) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 918817891968114712) (lf 9076680890955053170744) (lf 1187857)) (node (lf 134702322458773) (lf 774702704026288152) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 7896161325630509187124) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576213) (lf 129751499767816) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5972893719) (lf 954870335466537012) (lf 9003083083436616695896) (lf 5972893719)) (node (lf 864792845495992472) (lf 1008889886931681304) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761931) (lf 8265105220901695832128) (lf 761931) (lf 761931)) (node (lf 141304157438144) (lf 8781532961585907662860) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8412526040113757855906) (lf 123156241842254) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 565315) (lf 810742495758942252) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 140754333794312) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 8707836061681529323540) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3440973) (lf 17181098006) (lf 1204363)) (node (lf 8486285992611741450374) (lf 123152819290179) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 864785693971841068) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 1130512368188047382) (lf 15906676901) (lf 15906676901))) (node (node (lf 756688309476966532) (lf 3359103) (lf 130854232637496) (lf 756688309476966532)) (node (lf 11142328850567594852366) (lf 7822284257551779889168) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920488879339913230) (lf 9298077843139431333934) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135037413930401964) (lf 140754334679156) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 46732801155093) (lf 783718705078321192) (lf 8560181070686570725444) (lf 46732801155093)) (node (lf 101717107957911) (lf 810731501045317656) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881943) (lf 963870381587365942) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805928259798) (lf 7969885227341442498568) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 119307280490633) (lf 1008906378532118582) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056363) (lf 7896017203845363302440) (lf 2056363) (lf 2056363)) (node (lf 794717) (lf 1135030259721961544) (lf 794717) (lf 794717)) (node (lf 3244301) (lf 118756785979406) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 127554355527716) (lf 11074084997)) (node (lf 128104447402149) (lf 8264825971336519286800) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964805) (lf 1008900880974069804) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 140754334040102) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217707533) (lf 864780748316999696) (lf 134153707094086) (lf 42334217707533)) (node (lf 7717969971) (lf 963849490866487312) (lf 7717969971) (lf 7717969971)) (node (lf 14430134419) (lf 7527091336166825705524) (lf 14430134419) (lf 14430134419)) (node (lf 131407344877742) (lf 6124994647185017716744) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 954862087250813060) (lf 864785697394393132) (lf 8781713136357328388164) (lf 954862087250813060)) (node (lf 31339772813353) (lf 7896071238244798824472) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348821) (lf 9298113876334496874550) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693418338862825560) (lf 1153049057083326472) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 122058542596238) (lf 963875879145463872) (lf 122058542596238) (lf 122058542596238)) (node (lf 12685058221) (lf 92364211814440) (lf 12685058221) (lf 12685058221)) (node (lf 794719) (lf 1008923970718318670) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 91269397528596) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3162467) (lf 8781695104366632828964) (lf 4764917767)) (node (lf 7181033515) (lf 7822194185559232315408) (lf 7181033515) (lf 7181033515)) (node (lf 15772262603) (lf 7896017207143898185774) (lf 15772262603) (lf 15772262603)) (node (lf 15638249700) (lf 1130534360702631992) (lf 15638249700) (lf 15638249700))) (node (node (lf 1171471) (lf 756694357796782104) (lf 135255768875116) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 756688305114120216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117112149942421) (lf 98963563282484) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566579) (lf 91268592222216) (lf 8389566579) (lf 8389566579))) (node (node (lf 118209782145171) (lf 1008901984982138926) (lf 8781713137456840015942) (lf 118209782145171)) (node (lf 3825541145) (lf 9298077831044803428376) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 8265060184905422045248) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345131228) (lf 127552744914956) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1400995) (lf 13087146056) (lf 1400995) (lf 1400995)) (node (lf 1564847) (lf 1008898683024703528) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 1130485978969063432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424565) (lf 8707691946493453205524) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 8560118003799113007142) (lf 40133852274697)) (node (lf 130303739125901) (lf 7822230214356251344912) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 7896071250339426730030) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722662989) (lf 140754334302278) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 79724190736521) (lf 954846689523949592) (lf 9076689898154307928120) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 774702706307989528) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 8265105214304626065460) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 17180983304) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1677893641) (lf 98966986162228) (lf 1153055659521900632) (lf 1677893641)) (node (lf 516157) (lf 7084324435803647606824) (lf 516157) (lf 516157)) (node (lf 1558297154291384394) (lf 9298167925027583557696) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3187075) (lf 8560262104693537964044) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 7516831811) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 7896017206044386557996) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1130485979774369812) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 8781695095570539806740) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597587) (lf 3359055) (lf 7969885235038023893014) (lf 1597587)) (node (lf 31338833174565) (lf 138549404860528) (lf 31338833174565) (lf 31338833174565)) (node (lf 43435608825863) (lf 963864884029227052) (lf 43435608825863) (lf 43435608825863)) (node (lf 1892455) (lf 1130538756467507222) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3473791) (lf 108864805060676) (lf 9597722763)) (node (lf 131403384938639) (lf 9298023783451228373008) (lf 131403384938639) (lf 131403384938639)) (node (lf 1671312) (lf 95665028448302) (lf 1671312) (lf 1671312)) (node (lf 7584211023) (lf 8559919828922833928200) (lf 7584211023) (lf 7584211023))) (node (node (lf 99516071190675) (lf 92363808899107) (lf 9076689904751377694788) (lf 99516071190675)) (node (lf 135802102669463) (lf 9297969744653746339864) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 918834384776822838) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805122822326) (lf 9002902895471056437256) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 972861642219094152) (lf 105557948629027) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575917) (lf 819747495990444072) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 1008918473160114252) (lf 8389369933) (lf 8389369933)) (node (lf 3375389) (lf 1153022669206519822) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 135250937036836) (lf 13221601413)) (node (lf 101716168319113) (lf 7084306408210998558736) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964745) (lf 954857686519414828) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 16846094424) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017446539126980612) (lf 79170072240144) (lf 129756868477016) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 8265096187314162008080) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610181) (lf 819754095744565300) (lf 64327403610181) (lf 64327403610181)) (node (lf 202317723713644) (lf 7969669054559328321544) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 84023517546404981246148614) (lf 1008900885470511148) (lf 1153055658179723332) (lf 84023517546404981246148614)) (node (lf 35737953558553) (lf 918817891968155672) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348809) (lf 1008906379606097974) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693417238545760312) (lf 1153052355618258952) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 532497) (lf 1008913531800387648) (lf 532497) (lf 532497)) (node (lf 1564735) (lf 92366493515816) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 138546787516494) (lf 15101321431) (lf 15101321431)) (node (lf 3309863) (lf 9076545763175022510100) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 1153055656032239652) (lf 11208302727)) (node (lf 11745452171) (lf 6641611572038928285712) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 819750794525327406) (lf 1679437) (lf 1679437)) (node (lf 15638249640) (lf 1130512371275055172) (lf 15638249640) (lf 15638249640))) (node (node (lf 9731956875) (lf 810737553325326360) (lf 17181818990) (lf 9731956875)) (node (lf 101716973740197) (lf 8264898033328603856920) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771141) (lf 8265060178308352278580) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566565) (lf 8560036922513145774088) (lf 8389566565) (lf 8389566565))) (node (node (lf 118209782145159) (lf 1135002771931029550) (lf 1153055658313941062) (lf 118209782145159)) (node (lf 106115288719529) (lf 1134990677303214104) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709622493337) (lf 963875879145553984) (lf 123709622493337) (lf 123709622493337)) (node (lf 210014640652382) (lf 135249326424076) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 88255274378863047984037892) (lf 954875276826345539) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744825) (lf 783720897994670124) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 1130511267736879112) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 7969876226739257507860) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 1153029267886997542) (lf 79791760605864921497911300)) (node (lf 846771849111306380) (lf 9297969740255699828752) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758931085) (lf 918829986596061230) (lf 13758931085) (lf 13758931085)) (node (lf 62129722466349) (lf 1130538760896692312) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 79724123619464) (lf 963877532842246168) (lf 9002983986652628320312) (lf 79724123619464)) (node (lf 31339772796967) (lf 7084333434206809341976) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254295) (lf 1135006070466281524) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041812513849524) (lf 8560117987306438590472) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 48932092846101) (lf 878307492667850806) (lf 9076870068527682142312) (lf 48932092846101)) (node (lf 516139) (lf 8264916056523206393896) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 1135019264605519944) (lf 2056413) (lf 2056413)) (node (lf 3326211) (lf 9076770938758344933388) (lf 3326211) (lf 3326211))) (node (node (lf 56628540203047) (lf 963886881576763476) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 819749695416352812) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1130511268542185492) (lf 7047258149) (lf 7047258149)) (node (lf 3260741) (lf 9076897043945958047764) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 1204357) (lf 3293511) (lf 7305658333195195957270) (lf 1204357)) (node (lf 96218610196615) (lf 1135023662652096579) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681115943859833552900) (lf 9297978762848117375020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 1130537656821645332) (lf 6778560549) (lf 6778560549))) (node (node (lf 84122371432581) (lf 3375485) (lf 1153049059096592422) (lf 84122371432581)) (node (lf 1433647) (lf 7896026197850478526480) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 95665028399150) (lf 61028197556295) (lf 61028197556295)) (node (lf 130307900154029) (lf 1130538761970434152) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013723795) (lf 89620399128600) (lf 1153049060304551992) (lf 12013723795)) (node (lf 65425170161703) (lf 8264925054926368129048) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151126) (lf 7896071254737473241142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896951) (lf 7969876220142187741192) (lf 7986896951) (lf 7986896951))) (node (node (lf 84122774184073) (lf 100060793167926) (lf 1153052362329145452) (lf 84122774184073)) (node (lf 1548459) (lf 783718699374067752) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 1008922871206674504) (lf 2056403) (lf 2056403)) (node (lf 3514795) (lf 9076842996352382992396) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 8560036937906308562980) (lf 4630585349)) (node (lf 57727112241161) (lf 6715299469142098378768) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821735768159698950) (lf 7822338316140471222316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927719) (lf 1130511269750145062) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624500363) (lf 756694357259911184) (lf 134153572876356) (lf 13624500363)) (node (lf 1071961176664227982) (lf 1008885487811231760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 8265105211006091182126) (lf 5839167571) (lf 5839167571)) (node (lf 7449731119) (lf 6051198663690790535176) (lf 7449731119) (lf 7449731119))) (node (node (lf 117110136316053) (lf 963862690173468712) (lf 9002983993249698086980) (lf 117110136316053)) (node (lf 9076653869361651925158) (lf 7896026202248525037592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 954863182198456374) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986815065) (lf 8781623031379431981064) (lf 7986815065) (lf 7986815065))) (node (node (lf 761877) (lf 105564055650368) (lf 761877) (lf 761877)) (node (lf 8389107765) (lf 864783492264230952) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 963882477960216652) (lf 16980386013) (lf 16980386013)) (node (lf 3522845) (lf 1153056754067488782) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1153029267752779812) (lf 1105927)) (node (lf 1044936279962468516) (lf 756683909751963664) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745161) (lf 9298167914032467279916) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161895) (lf 16846340214) (lf 7584161895) (lf 7584161895))) (node (node (lf 112711552868493) (lf 1008885487811190800) (lf 129757942218856) (lf 112711552868493)) (node (lf 31339638579221) (lf 9298122862643030704144) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632852) (lf 7896071253637961613364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13651122103080490516530) (lf 6789140484234552836104) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 12282175639) (lf 810743601377476654) (lf 9002983994349209714758) (lf 12282175639)) (node (lf 35737953542185) (lf 83570400493592) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287332425) (lf 963875879145504832) (lf 53332287332425) (lf 53332287332425)) (node (lf 1711436585663037532) (lf 8707529812508821061644) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1297089473536000016) (lf 112163272884296) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 516151) (lf 9298077839840896450600) (lf 516151) (lf 516151)) (node (lf 15101321433) (lf 1135023662652325972) (lf 15101321433) (lf 15101321433)) (node (lf 3506477) (lf 134150351650836) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 118758396592166) (lf 11208417415)) (node (lf 59926403964941) (lf 7895990169053459496976) (lf 59926403964941) (lf 59926403964941)) (node (lf 12249052438445024641036) (lf 8264961095818015064110) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726059) (lf 1130537660042870852) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222795) (lf 878307490654584856) (lf 7969876246530466807864) (lf 11745222795)) (node (lf 134702591025317) (lf 7084324427007554584600) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 1008905279020580916) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 108860778528776) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 48929945346069) (lf 918833290969448500) (lf 9076843038133824847960) (lf 48929945346069)) (node (lf 101716973658265) (lf 8265105198911463276568) (lf 101716973658265) (lf 101716973658265)) (node (lf 123159866671256) (lf 8265096213702441074752) (lf 123159866671256) (lf 123159866671256)) (node (lf 141304224555201) (lf 9002839847275296391180) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 99517413499013) (lf 116553870327875) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922748) (lf 8264925065921484406828) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 1130534357481406472) (lf 1892515) (lf 1892515)) (node (lf 3473723) (lf 8781541973183208931348) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 127553416003606) (lf 1204359)) (node (lf 127005875364007) (lf 1135024762163740739) (lf 127005875364007) (lf 127005875364007)) (node (lf 954875284410613892) (lf 7822284272944942678060) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638241445) (lf 16845553686) (lf 15638241445) (lf 15638241445))) (node (node (lf 6198790635083801870468) (lf 3473789) (lf 118759604551736) (lf 6198790635083801870468)) (node (lf 11142112669538808283150) (lf 864770298124697616) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12322848423038629232654) (lf 7896125293534955274286) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1135037413930598604) (lf 1130538762373087342) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3556941843) (lf 1134990677303123992) (lf 9076897063737167347768) (lf 3556941843)) (node (lf 93696104703966975552176150) (lf 7084360455804573614104) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748167) (lf 918834384642572342) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986896983) (lf 9002893888271801679880) (lf 7986896983) (lf 7986896983))) (node (node (lf 119307280507017) (lf 963870381587324982) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056383) (lf 810740296735686696) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 117655261069384) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 82472901722126) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 107763145932836) (lf 4630814725)) (node (lf 57728185999369) (lf 684626313432203280) (lf 57728185999369) (lf 57728185999369)) (node (lf 126457193447558) (lf 9298077842039919706156) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040927463) (lf 1130534359494672422) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167489035) (lf 819744752043212816) (lf 127556637229126) (lf 5167489035)) (node (lf 3557187603) (lf 7896125277042280857616) (lf 3557187603) (lf 3557187603)) (node (lf 16309199059) (lf 1135002771931398190) (lf 16309199059) (lf 16309199059)) (node (lf 131407344877742) (lf 8559955857719852957704) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 954862087250813074) (lf 92369916395560) (lf 8781695121958818873412) (lf 954862087250813074)) (node (lf 9076653868811560468630) (lf 7527136356769936703512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 1135007169977630774) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852597305) (lf 8707908112678497615880) (lf 7852597305) (lf 7852597305))) (node (node (lf 14899396750) (lf 954868679756505152) (lf 14899396750) (lf 14899396750)) (node (lf 12953559221) (lf 8265006128515753967656) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 963886874261880910) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 90169885884436) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 1153030367264423972) (lf 4764803079)) (node (lf 1400875) (lf 7084324422609508073488) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 7527082325669036064814) (lf 5302231115) (lf 5302231115)) (node (lf 62129453998121) (lf 1130522266074546232) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918828891648401546) (lf 1134986279256350736) (lf 17181769832) (lf 918828891648401546)) (node (lf 64325255864357) (lf 6420223625954293252120) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771155) (lf 98961281581108) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880243) (lf 8707601867903835865096) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782161559) (lf 95662746656814) (lf 8781695123058330501190) (lf 118209782161559)) (node (lf 3825639449) (lf 7896125281440327368728) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 918839882334961728) (lf 5973385241) (lf 5973385241)) (node (lf 14020088509751603462204) (lf 107761535320076) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 417827) (lf 117660831105096) (lf 417827) (lf 417827)) (node (lf 1581247) (lf 954855487496159272) (lf 1581247) (lf 1581247)) (node (lf 17248821469) (lf 1135030259722092640) (lf 17248821469) (lf 17248821469)) (node (lf 3522863) (lf 7305739396888977145876) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1122313) (lf 3482023) (lf 135251071254566) (lf 1122313)) (node (lf 11068532865973856059404) (lf 7084360451406527102992) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12249124504285601103884) (lf 7527136368864564609070) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129722712141) (lf 1130531063107223622) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9346855575561) (lf 83568118751256) (lf 1153029269094957112) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 7822194189957278826520) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 8265096207105371308084) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576181) (lf 130851011411976) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759301641) (lf 1008905283517022260) (lf 9076870059731589120088) (lf 31337759301641)) (node (lf 833265998702641304) (lf 9298167903037351002136) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 778323) (lf 963875880890449984) (lf 778323) (lf 778323)) (node (lf 141304157438144) (lf 9076680866765797359628) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8412490009117514285188) (lf 123151745400899) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 7527082324569524437036) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 16845471756) (lf 1990851) (lf 1990851)) (node (lf 3375425) (lf 8781623037976501747732) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335435) (lf 3457357) (lf 7305739397988488773654) (lf 1335435)) (node (lf 8486322021408760414342) (lf 123158389456992) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 9298023798844391161900) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1130531059885998102) (lf 16443547845) (lf 16443547845))) (node (node (lf 756688309946753158) (lf 3383707) (lf 134152767569976) (lf 756688309946753158)) (node (lf 11142328850567594819598) (lf 7896071233846752313360) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100949364644899552838074382) (lf 954858784151945262) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298226494919463764140) (lf 140754334695542) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3556941829) (lf 810740302842593320) (lf 8707755023276515573828) (lf 3556941829)) (node (lf 105015777091751) (lf 7896017195049270280216) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 1008906378532159542) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805928259766) (lf 8560181037701221892104) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 119309428007061) (lf 1008913531129298998) (lf 119309428007061) (lf 119309428007061)) (node (lf 1126004373065187498) (lf 8264952085320225423400) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6241820749) (lf 138546787516488) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 127552879132686) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3473751) (lf 129753378816036) (lf 13221568645)) (node (lf 101716168335497) (lf 684626315713904656) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 94565516820524) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 16845832248) (lf 16577847527) (lf 16577847527))) (node (node (lf 3020005381) (lf 864770297789153296) (lf 135253218738246) (lf 3020005381)) (node (lf 12282405043) (lf 1008885487811280912) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 819754093462863924) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946281) (lf 6789077433839769534472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 94568939323436) (lf 1153051260133146692) (lf 1237015)) (node (lf 31339772813337) (lf 8265006119719660945432) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603593) (lf 8265105215404137693238) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693418338862825528) (lf 1153051256106614792) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 204817) (lf 963877535526600768) (lf 204817) (lf 204817)) (node (lf 16980091061) (lf 954855485617012776) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 117655261069390) (lf 6376054863) (lf 6376054863)) (node (lf 3162407) (lf 6789149498030877360148) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 9076843009546522525732) (lf 4765048839)) (node (lf 11745468587) (lf 7895981161854204739600) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 8264952088618760306734) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542568) (lf 1130537659237564472) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 43433863553039) (lf 774708756306296856) (lf 17181802604) (lf 43433863553039)) (node (lf 93091568025198314593337364) (lf 7527028270378879615000) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319253) (lf 1135006070465953844) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852679221) (lf 6789149491433807593480) (lf 7852679221) (lf 7852679221))) (node (node (lf 12282159239) (lf 1008901980485607470) (lf 1153051260267364422) (lf 12282159239)) (node (lf 106115288719541) (lf 963853888912998424) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509781) (lf 918839884616663104) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445872513900345000124) (lf 129751768203276) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1466531) (lf 138546787188803) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 9298167911833444024360) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1130494775062216712) (lf 1892581) (lf 1892581)) (node (lf 3522869) (lf 9002839851673342902292) (lf 3522869) (lf 3522869)))) (node (node (node (lf 40134926016521) (lf 3375481) (lf 8707691956389057855526) (lf 40134926016521)) (node (lf 130304812884133) (lf 7896017190651223769104) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871693) (lf 8265006131814288850990) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722662957) (lf 1130531064315183192) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9731956877) (lf 954870333587488792) (lf 1153030368606601272) (lf 9731956877)) (node (lf 9002857884217955877012) (lf 9297933715856727310360) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 963869283820683316) (lf 48934106587207) (lf 48934106587207)) (node (lf 134705544077493) (lf 7231952413996934955016) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3825410069) (lf 1135006073083625524) (lf 1153056759033544792) (lf 3825410069)) (node (lf 499763) (lf 7527046293573482151976) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 1135012667536048192) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 8707836057283482812428) (lf 3195139) (lf 3195139))) (node (node (lf 30239724216359) (lf 13087146062) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 8264952087519248678956) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1130494775867523092) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 9003083046053221351444) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 1153056754604359702) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 6198790635077291409424) (lf 22542605918217) (lf 22542605918217)) (node (lf 56630687948871) (lf 1008900880974020652) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449944167) (lf 16845668388) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 3506559) (lf 118760409858116) (lf 11476770955)) (node (lf 855780147877691534) (lf 918813493921644560) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15034056848) (lf 1135002771931119662) (lf 15034056848) (lf 15034056848)) (node (lf 7584210991) (lf 8707493781512778776584) (lf 7584210991) (lf 7584210991))) (node (node (lf 117108257235091) (lf 107213658587176) (lf 1153030369411907652) (lf 117108257235091)) (node (lf 135801968418983) (lf 7084369463003828371480) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 7822338321638029361206) (lf 118211661586583) (lf 118211661586583)) (node (lf 1112522164304265398) (lf 9076689871766028861448) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972878684850667668) (lf 105564055601216) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 532541) (lf 7822239234749645635624) (lf 532541) (lf 532541)) (node (lf 761933) (lf 112157702864972) (lf 761933) (lf 761933)) (node (lf 3391773) (lf 1153029266276384782) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 17181212708) (lf 11074183301)) (node (lf 128105521160357) (lf 756683907067609104) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259986953) (lf 8265105209906579554348) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 16846225512) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743115) (lf 954842291477438480) (lf 130856380121176) (lf 95117487743115)) (node (lf 16308953267) (lf 954842293356625936) (lf 16308953267) (lf 16308953267)) (node (lf 48933972254741) (lf 9297978767246163886132) (lf 48933972254741) (lf 48933972254741)) (node (lf 202317723713640) (lf 8559964864919107715080) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 10268893331) (lf 1008913530458210348) (lf 1153056757691367492) (lf 10268893331)) (node (lf 4362543159) (lf 83568118792216) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 1135007169977909302) (lf 6510288983) (lf 6510288983)) (node (lf 2072827) (lf 1153055654153191432) (lf 2072827) (lf 2072827))) (node (node (lf 794641) (lf 105564055928896) (lf 794641) (lf 794641)) (node (lf 4362592311) (lf 1134999473396187176) (lf 4362592311) (lf 4362592311)) (node (lf 1843423) (lf 963886876006727764) (lf 1843423) (lf 1843423)) (node (lf 3326247) (lf 118757188632596) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355786375) (lf 3211625) (lf 1153056755543883812) (lf 13355786375)) (node (lf 15772016811) (lf 7084333429808762830864) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710789) (lf 7527091332868290822190) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638233256) (lf 1130522266879852612) (lf 15638233256) (lf 15638233256))) (node (node (lf 96216999387275) (lf 819744752580083736) (lf 135256305746036) (lf 96216999387275)) (node (lf 134702591025331) (lf 756688307798474776) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307415701) (lf 918833287546896436) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566549) (lf 8707610875103090622472) (lf 8389566549) (lf 8389566549))) (node (node (lf 7896026202252887867526) (lf 819754099167117364) (lf 1153056757825585222) (lf 7896026202252887867526)) (node (lf 106115288719513) (lf 7896161310237346398232) (lf 106115288719513) (lf 106115288719513)) (node (lf 123159866687700) (lf 1008911876090347584) (lf 123159866687700) (lf 123159866687700)) (node (lf 210014640652350) (lf 17181016076) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 88255274414891845003001860) (lf 1008918473160097859) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197728441) (lf 7527055302971760164908) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 1130512367248523272) (lf 1876131) (lf 1876131)) (node (lf 3506487) (lf 8560172037099036901396) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79791760605869319544422404) (lf 3506553) (lf 9002902911963730853926) (lf 79791760605869319544422404)) (node (lf 1062952877763674276) (lf 7084369458605781860368) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906480269) (lf 95662746697774) (lf 15906480269) (lf 15906480269)) (node (lf 68726792429613) (lf 140754334449752) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1543675923) (lf 1008889885857439768) (lf 9076770962947600744504) (lf 1543675923)) (node (lf 31339772698647) (lf 783709902878392344) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003847) (lf 864791188845625398) (lf 65426781003847) (lf 65426781003847)) (node (lf 1103514964915290292) (lf 8707691939896383438856) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3825410057) (lf 100066497462326) (lf 1153052362060709992) (lf 3825410057)) (node (lf 417835) (lf 774711502401011752) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 117653516173384) (lf 1827027) (lf 1827027)) (node (lf 3350935) (lf 1153040261258608652) (lf 3350935) (lf 3350935))) (node (node (lf 88859811084653856798556166) (lf 1008922871206674499) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 7822239236948668891180) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 1130512368053829652) (lf 7315693637) (lf 7315693637)) (node (lf 3293509) (lf 1153056754470141972) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p33019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aaa922c81d110d4886320842ea3cb074c10c51d5823e049400f51d38bd21bea5eec25705492e162d484ea954b0fdc320843294c3074c320821890eb19b4136479590ea1e524cec3b307cd207644b881c8f2f219c3cb47d78d921be23c4c7890fad22e639f87588ff722143fd48718c82085a418c8971061218e3cf884a8f0b1e14410485591161f0a41cd1a110951f7e4188897110d1f3642988388f6f1e0c41a47a19072214c3ef478b8ffe211c3d947818b5a1212363c3b124051afe3ea887d0f41070e24c85d10b92267445c81c28d07193486441c383861ac436387670f6e0f2434f868315422aac2dd8763112a1e2c43488870d7e42fc1d6872d23951a0e35886c70f6e117434181b724411a0e34f83c90b76035c3b18895113222743c587810f0a21a444388710f9a208435f86bd052a1254249864d0c8e19241bc82550ada15cc341874b0e5a42fa3dbcc8918fe479434e91d517ba0ec463f8a6107c206dc0d88aff154a0da48e98b848d8f1dac358845d0d8e350c0de8aa08d8f479434e87750b761d8c44a878b10d21afc32486470c9a1af444e878510421f3444c878110e21d143638495092629842b984510d051dd61e183c918d91b1e34e85bb0ec622543c588690d7a1afc32486470c9a22743c288210f9a22643c088710e8a1254249857308a21a0c0de8c6c8d070fbc14b82950396015c1bf82510d06218c3ba87b71006215410084250baa0bec38584f50d861b1c38c872d22dd070e5548d83190e035c2dd83c90d4e1d8c44a889d0f161e143f788870f9a2084249856d248a352c14a837907b60cfc0e18d18a48b1d9c6cb924319aa0ebc8cb83e1177a0d5c68c81f7052d490e37083a70e95490632681db206948fe3318690a47b1c2c8e9523ba42e1af291cc7d510fa223291bc7830fba0c3291ac6310ca948ce30586fb0bc61952918c5d70e2d197e2a78d888cbb19742eb865ea3a7193491348b9a3a61d9c4ce84990ba217242d288b8a45f178c2f486aaa45b175c2ec86aaa35716ec8d5522b8f0e2242914c6370e2d489e34e9215244b1afc90bc895112e21a2908c62f0cb9274e0949210917322e44e989d51552360c6cb81b70b760eb45a391c7036206cc07391ef1a322a9409f83c70ec2007c44a878b110e472c8fb86d30dbe33546c481272423102c27951dfa3ae19ec44786bd10db1e1443651d78752477a45cc1b301aa06c409b91ef01ce22e40db8aa524421a7490b889511361e2c3c18869110e1f7435f86bd0c9a475c90891c7241619ec68d8cd724470f1c8e7c339239d48860d88aa51b0a2cfc8e3920b029234446678d7f078e47dc90fc5b9243b1d8490dd19f110d486644c91a123ed485e55292158b761a743ae5211a3ae48448fb8bbf241e308a909c3b107c147de1d291f6a423482c5f68b8f241f0ec4906c36907c1482e1b29194a3af2d2456a83ad2396465c3708b10954b1c243858aa51642052468a4aa5a38e056c5a148b995422aac2dd869d11721d74384870b154a056c54048b9875a22e445d889523361e2c336867b110e29448e583b124061b4c36f847d01922a8c27484b1003d474e4ce84990ba217248eb839f23a606f45408aa915420f1c19f92098b761a748dd8762a40f1fbc1ed51d7951e350c4cf89a31a96475c0db91e50b761a7467f8b2d078e1c2c0d881b301ce47bc09f8763026e052400f8895113622746a3878b0f061e1443487dd106a208435f84930c9a15cc5d38507011614e43998d45061a049415681a306ce3302902c1d503ae0e5a901c2570505480622b858aa3ff0e1c15051fd8e7e0ee4346875aa3f7193435f51f98f161f6418651f78b421b843a551f5877e473a3cfc88b0f3d47ce8ec83daa3e307841da827c9d373d840c08e9aa3df03a40d951ed821206c23e9c88b0fa547ae1fc83fb0b1547a615682d6a3cf14e425384c6a3cb03540d951e3894e141a8f0c67b04dd477e2d0867b0e99477615b91db84ae0ed41cb51d9a3421fc28ebc1b7238e2cb28eac3ab0cf61af4434886b0f161e0440e88890e9a15a48cc51d3a38e47420e1caa90386471c5a351d1837206f451551cf855a0c328e6c3610341472e2d0874aa393049c0d151c7828e06c28e2c60b0ca9470e30b8412a36f1eac359c8830f6d1ac635885e10d6526761e98499079e46dc4ce81bd1a9546ee45083db0feb1e243fa499d89320f3c8db899d037a33fa3e7c7890f9d267624c83cf236e46ec1ea85a5077a11744ce833f07b61fbc3c58895077a46fc63f91c18d3e1c2c3af51bf8d3a16ec385875c933b0ef41c783831a8626744d083d518da1dac06b86a10b761c2c3a28763112a226444e878b0f021e1443488710f9a208435e86bf052a124c33685f70c8e094412a837f0ae61d6c34186d310c61b1c8dec77510aa17528ddc499236e0ef41bc839f1a860f54636869d0b76035c8d951b990de22728dbc3bd15522a3c55083d307aa2a04530833f0e161a842dd8765112a1e2c3f791b5873e0f6a8d9c76323630a548d7c89d235b21bc3e651ab8d3a1d8a8d4c29510d21f2644b87c8a34f040400f51a5895a13b28d1c6bd0e9a21ac8d0c88b1111467e44b8894a33b0f841c28326a337225444e878b0f0a221c410874d233315b4249519786c646561d783e0a3270ed413f5191912a225c3f747878f0e1e928c7c6a10d7d) (ReplayFast.packedGroup 6 0x494e0349252a4cb18d4932426183aa098210ac1d30429084e0e9821288b70fe422d41f383a207ca0f8c1d103e107b60e881ec83df07440f7421183a60842207c3f5081d10561fa84148cd71d0c33547578e7e1d5a3aac73f0ea90b060eb82c0896f0fec25b41eb83a207aa3adc73f0eb5472e1d691ca88230fd4208440d87ea1032931c06724c529860358a60a4b70fd492d51fd8b5a47f299ec47d08214cee1b783af06e14ce62568526a66f04fc00f428581ba007a140c281070e0a1296fc02d25bd4cd602f92fb8c72492a196c3f70a2e0cb28eec61325f51fa61e891dc8f4b1e941c088530fd11efe3f687bea60308949805333806649ca998c313072d4cbe31b8714a65b028c075485d814a03aa3ccc79910b94cae18185011a294ca60e9831b0c7e084a96dc63d25b520a64458828a5bf0fb42fd92dea64f291c2c58109096d2a960358aa4a59f04142c544e589ca4b3a992c1cb051a07fa202c3ed080908060e58200a603072c3119300a6470edc1cb483f8082007a41ac575106a21f441f53218c7e1c5298fc6650b154c760209272a6371d4434752f98a464be298cc7bf0baa1fb442d52ff80d24bfa268c4d10b1504f6029813ca62f16a427653158c6610be1fb805f085d4c4e0ca803301294c4630684df25e11f8e44b87e307014c3e31992d882cf03fc0b384bf005a046a986c2ff25dd4c2e0ca803301214c26364871690e3074c43844f3830e0252277c4ef0af213ca983c3b104f9104e1fa8412a60b18c432b5303829e1c52441c387053d1e664418798a6030bfc10052fb87ea4bea952c1cb25494bfe3199252a5fb0c541cb486787de0c2443392ef25cf4b9c40352fb807a120c20852f98a3a162a442c51b02bd0c8602792ec863f0c7c190839690af221442b85d4842f074c10b52f78c66183432d52a58c564a9297ac3ed004e101292fc18924bd4bc61fa92f0a5cb4b94347425f84be0e5a297c0270a5d4bce3648714a5e3010420952ef839618b410052638c6a498a976c3ef0c5213e42124803900605bc441878d00fd4bae3fd8804a5d313841748130a5cf211c3de45158a2a14442c552e58bd21be2297c3ed0c0612f4202452d8a5a15fc297522180d64882971c55925c312b429552df897e1012945c61709ba4a2a8e1c3f52385219e314850108491e4642387908f37063c218c05b01290cb631e805f08610cae195838b065910ae1fb842a827b072c07f816505fe080409e87bb10ce1e6a17cc065085d0bd617c838505e921c60358870a5bb05242e0852aa5b7145c21552d98c1a1952381c1d1007607aa37ec10102551a6638185db0df91a5634c85d90d294b5e2ce80b508de1a0413792d5911e1f1643787c4a5a7094414a52d18c3607ca967c4d50b15222614a888911161f2a966c6630d594b2e04e80caa5931b2437d52c787064b162df81b29ecf0f441924f619ef63d847b38f62a587175c960c5d90d594af6409888b103d1f0e95e87c29ef74b047bd872f1ee94b0639987311f093d9e3968f6683bb0724014826903b91c7639f876c8e331c642f1871ca57f1a343b452bd9116226295dc1b7037e2db28f6d1ed0b1508660e9863f04314ae61e68bdca56f1a8493752b5871a09fa3f5c8a107021fdc3f552b3861a4ac644d87dd90fa1f72957c7170e2a0c8c29452ad863a14a23acc1bf0eb149a604e80cca133426493452ab83aa096400f5293809e4a4a954d19706d204aa953c62f0d554a961808200a5470f341f044238c5a0fbc2115173a2e61cbc39690fea2e7443c3999172a54318e4355529f87de015c212487390ce21ca94ec2b7072d4a6e392872321f14a66020812ca52f074c31d85f2a52b042428884b695832b0453e86df14e92b0637086e515811eb603e87ad110a1e3a949c3ef08464a4603e880311061e3244ac895112e209a947c257053d4a36261888d105721f4415528b87ea00dc20952898be61d04366858aa50f18bc32b5285868a0d4c67f528387820f6a56fcadf0ca22d1a43dc88d0e721e0e3c1887a88070fb420152819106200a93fc1c903b949f60de81b7167149ee0dc8a9aa4f3016c0484fa982ea05a40bf8fa8a4ef0a7c3574aa98c5e1952523c74124ed1ebe5548651148d1e563ca87aea4ef1b2c2c552758dea1d5a939c1010259034e227859108cd033e067800501a5471e1e991c68ddb1bc437685f28adb1c243ae446f87561a043a6446988d215b423752718b1e151c2e2526f8b3a19e48d14759836e06f459b43eb8b5a1d6209ac73f0eae1d6436486110be504be097800702690fa60e880350c320b9c11e81f081330fac1c183e8812f02640018096a4db01042074779896a0074007852b0a5218f4217477780021de43bb443380d210ca935d19f109110ce1fb85250c7a10ca934d0bb21221cac8665099a132423c39490c2a1331ccc3939098a4cf183420652658c1e08d432c526383a60c6411c8216a4a70fdc92944e389a6138c2c552578646495a15fc2bf072d498615b8326a4bf04040af442d87ee10b292ec4ad0b15496e30d804308211ffe42387fea4b322143d652578d921c6a216c51908594956319924aa4a714642185251807e0bb409847b58a2e1c6a3bfc77f0f69493e054801ea49b0fdc216524b87ee10ba924c6390c820a82910c3f7244146e60f1801e904346e441052478cc6)) (q (ReplayFast.packedGroup 6 0x3d2432fc65f168e152c5b1465f8aaa197a7b2c03f27713d267a28463034a3fb27a3cf47168e15045b44f478a8a15546c74f45834a3f7274fce9d05060a04051825b0c32116c52386fa9d3b184437d8e9b8bd21a3a4a0ce9b0cda25045a38cd502223a724a0cb991d3a0434088894116e21b847c24e9b85060a04051825b24b6116c74d4b9997322c6c03c86510aaa3c8a74ec59f074a06ac3d187a7102e224c23591f7089e36f274dc39523d603848f692ab007e3a6c5a38cd51b2e04443708f489d3725047b58e9d08863dd24a0cadf0ca215545cc81111e8920fe24c923301ee03e45e28c930b92173c3b385d1128620fc1ae824b049a081492d8e9f238e1a547a389411eca3a6c7c58b1a9ecb1ac49df80bb18924f0c5fc4f479ef602ec5fc834f15e93a7e34c861903e61bec01f86cb09d5250e1e58357232920fe64987670d2a0f2c8e3883e928330846cb80bb0d023d9241fce9f12863d1c41f89409e8f2ef41a68cd49d3f25041d4883f1841324e1e583e701320e641d783b107660cc41af835d0d2a250e2cf8941107e2ef466a8c211b2e1b8408881db017606ac35f82da92832bd45b88adf200d20fe41f807917322dfc5ec86e10222155405d86811eee3e247a384e10d3120fe41f93c501763a7c340865117b120fe74e8f2f0176069423180e10b7e06c406e894112863abc7848151107d2f1607c9233079612646bd8c9307ce02641d783b106be0d7466f8c2d16a62f149e381db022201e47668eaf21f700fc0f54c93893235ec07c92330ba21724649835f06ba2d4c5e293c70aaa01e47914c939b3e0f2c1f083af19be471c0728b530d62324c2aa834f0d4e43ea919c3cb09324f2404c83e10ba21d9c2e483af076248cc96280f701f24f446bd8dad19be1b848e38b530aaa0d3c87e53d1a4661a549e88cd517f233f48e380bb0d022c6c2aa8f76a7a31a549e893bf238e039435880bb184231249e1d3c315ea1b842aa916ca7a34f440728f8b8d62471c5ad8f8b16e14f461a78e9a9f171b847c48f8b0d024f0a9e7c205053d4f364478817279702ec23553c986ba19729e3cd7b0ca22f129e2cb7f0ca230829e1c6a717d14f0630781eca77f30dc05d8d9ea00f02ec3408f809db301a49264eb5a00e3b6402b80551d693b668038ed900a63aea803c04b009a013c80353bd8c1e00d40f748978af2135c44b51a780c2469a9ddc62d03fd4c8e37f86f9056e4c8a928c4e124a14ee6082812aa76f17040d84381852a46b41c052fb80ca4bea9a6c4c126994e8630d93a0a76b08e432e53b38b8206ca9d8c00303e14ebe01c8132a75b019c18c8216a75700fc30c82ed03e14ea601e840e882b186c0218414a74f09841cb53a5804e01fa9d1c5e90bb21bfa9d0c0430825144e289850f0b15046e08d81dea73f137c936539d8c36219a9cdc60d10cd4c9e020932690cf00f4433483b902e20ea9ccc2e503e14e4e1679392a72f01a492a53958c660be29c9c60503bd19ae22a866a8f630adc194411b8f62046a9c8c21b0cb94e3e31a8656a71b017404a5279831e49e29c5c03504821e6a9c4c05305fe08029c3c61903e14e162bb852aa707175c9255381876a480a9bfc12723494df60a1810aa6f7016c0c68094a6f30f348cb53778486025225fc4bf08091fa610b821503e21fa40f753758c3607c29b9c3b107c24dc61c68282a6df1fac3af536d8c3607ba9b5c03503d54da692c81de8f631e5c3d85367806e024a9b2c78f0f1a496435981df24fe07fc10083a3059609441e2877b26c71f6c18644db87a60ca2268c4db09a104ee07f81650275495e31f925684eb0d7c1f0409f84ea199c04f536187960f8a9afc5530a7e2d5a9aec5e10d1d027e04f8260a6b70f3c1f353598aa614fc5b453578c12195a9aac5a70ea90c5618a815ea603014c98053538b4613aa9a8c5530a7e28ca9a7c12102154d363018404a6970e0c1975349806e18342085347879e06b29a2ca7306962a4a9a1c2bd021547868f0902ca67b4bac212524f835e15fc927532f8b7e06ba993c4e723854c3602f924ca49f06b40d7838b071a1604085924ea5d3115c05452e78a7e154c5a152df8bf6194a96bd2e725dd4abe3048654a537184c2085275a45a2aa28fad22f265d47be1e992c4a3c340d4112902093a7070459c4897a3d64c9a445c63f255d21f61d592d690df0eac8f0486787ea4cf242dc19725d1216602b886690a7015c98648518e424a6a423c73f24e915b62dc856c908b16a44e941df8392077a200c3ed0801101e1f6840690870ccc8fa42038396080a212c3ef084907fe0e581fe90830f548f7442787de109a3fbc44125bd1f863fb87e08f4f1fdc3d347e790a61f9a411c85310a1206642988228fdb214c40c477d8fda1df23c9c7ed0f25114e42384528003211c0004807908e201a40bc86f102d2036437880c8fab21f43ea47e591161f923bdc88b0ef5204e4458812901f225c40747d9912e1f622eac85b0ba920f642c85d48aeb21142ba483b908215d2407c83b0ae91f9e42185748fcb20f42ba4453901e114a1c0c7e707011dee3f2838080031dec000477d8efa00029a0c63908554bbe02b92ee864310f419042f987ee0be2968c1d125a1077630081dca52b0fec94a442380ae108a1f5c73f07d549b61fa926ca67f0f34909442d80d210b2933c3f524cd) (q (ReplayFast.packedGroup 6 0x1a9c24684391e4d3de69c086b119461a9c7bc49f788ce397c055858b13370a0c053866908b51d1e2ce8d831b62152c36f83ff2396221c446919f10564f642b784c2850b0ec43a2874713ee27cc696899b0b7236dc25683cf0362054c14281e7018604a41408fed09d5266e1d6859d27b222643cf91a1186e472c3a684610da619b40d5810d09de496c4ccc2f7072209fa3a3c747089e16742dd92b5133213b427784a5107630b24ccc99b133204a40908285879e06c4962806105094ad62ce83b10da6472c443888f101e205c2528c2d09d60ba4803c3cf07c11d1e227859d076216ec9ec88991026468461690070da61d1c33687e5094a13ac17482ed256a0f82616c3fd185a19b42325007a00e13a261bd1a1102616741d691cb0fca1d3436984a50cda13a4616c3fd24b6119c055828088d3099441f84991a4a35ec6cf85a1075a11a461685bb0e164f6444c889b0f3e46843db91cb0e9a30dc369866d09d213b492d810d05024f1605581aaa1ff09946d1c3b126b530b613283b10ba24d6a234c4991b3e20fc6928da30e161b7c2dd83c70ec2486c8e54265907e126413293e30ba21d9c2e793e108d234946cf8c2d078e0eac38585bb0ec222648d090ff1b464efe2cc86df0e9543fe2dd8d25078e1c2c3b0889b0f6e22648d0879f075635ec2d091cb0e9a1b4c61b84e909da496c020810d024e10440d58b530bb6175c13485550e2e414a61bc4a5095a369c20c85410a0511a62ce8469186e1a042378887111e467c40b90ff1a5a4efc9ec857108d543fe340859d089e4f2a61bc59d180a308461b844f075a16ec38593ef1132226c8d087e50f061d2c25286d309d213b4020812708222bd42ed85d70aaa0d1438b873b21fe0d8c9e24469a7da30dc6d893bf0d020eac23453eda7da223c40b8887233e167422785bb27de1a049e553efa7b230129f6c59d08de30f49f5c6df23954f866de8dad1b2e34fc624844f0b760f1c38587611132204c9f58dc70b2e0ffc9f053eb90261e7c2cf83a901761f9423381ab094a4fa61fe810d09d54f9e4108764a7cb1c2c8c553e384ca0ebc9ad44698b3a1b7c3a7888f102e11ac234844f07fe360a9f0c0bb08cd4f7e39c93d78f06226a9dcc7ed113d401e25287e48fcf129c3b284cf8fce227a132c83f093209942d3876707661d5c45c86110d2617a42f086650cc63d1c80386ff1a5a34642d3873f0e2e4f0c2158d390e12133a803c2650ece0ecc24c85a70eae22e430886930bd21bfc13287670b4e4f0c13283b30ece169c3ab88b90c22126434985e1078e3d1c2159007195231046db8cf70d4e09442dd83a3055a1c2c9e65007907e09941d987670b4e1d5c45c861109321a4c2f085e90e2e0f1c7a386630cca1b4c39f85b90e264ee43e893d7099e33546108c87200e0e8c1568251279b1fac3b244cfa79a133a9ebcc3719d20e8c156833905ae0b540ed8bcb022202641b48b5aa79b1a9c20c9158a7731c4c2dc883f04ca0ecc3b385a70eae22e430884990d2617842f48717078e3d1c332873f233e1d9480393b9099f133c64e53b98e2616e41e3919f0eca1a9c61b8ce904a20e8c9eb50079b061a9c6434f47879a0f9a267c419099e171c40dc5412291133e2e982d9899e162a132c83f09324ee416c8d251b3e337c6d685bb04c91d262dd84190e2614dc253850284cb0f1c1d182ad06721b849ec88990fa6468416a874904ca1dea16cd3b91e8e113c9e68cfd0b7620fc69f83c70746167c05d90071b8e168c40d846b08ce0ff416c879d035604340888b710aba13ac25284ad0fca373444c8caf8e261d8216cc5a3107e34fc1e383a3055a1f6440787e3094a099416c85d10aba155c04c8b711b9a0cc435fc70b02720c3216cc4eb09d2043436981ab0d7e0b6240dc5a3074620fc69f82ad0932204440d880f0fc61e9c2528251035632bc086811116e2157427684eb0c2e219c208808701ca03f29e6cf47089e4ee441f859d0d024f3465e85bb017611ac40893dda33e4f629e6c3ab0d02167422786e1279a1d3a9edc5bb27b30f1c3858760a7af0ab43f14f47907e4ee46de8d8309321a042ce8ce91a5a4efc237888d111e0ce438586e10f06205c7a38739088211a29e1c5bd2785401e2cb83a3200e1a04373874f11221e1c9ea50078b2e365c1ff80bb27aa401c23353d58746165c05d93d3823206aa9e8c0e525894f262ae85a30ba54f1e1b48098a787155c2e953b9907e12646168c05186e31245fc859d0b7648761e3870b243a490a919c0e50549209631a82128f9f1f3c4124f478e163d1c39b916d8f06223241fc3cb107e4b12803c8170f453e067c080fb1e5d3e1601a80949e93023407e4f478b3a11bc9218bf89d3f1f3444f4c938c7a10ba5e2c7ed11212e6630c81ec95bf22343c1873c9283116c2c5483f928648cc1e5849901ee03e45e28c930ba21d9c2e785c9107e0ec41f0835f06ba3a7c4a08f491e8e2b7c5cc8fed1f0a06947f54feda4b6184c7c5c27d04b61a3a7c2c4ef1e8a2f3c08983ff1fe21b7c6cb4bcf9b1219445e74b999e8e04bc7b584e91eca09f412b86b121762e646c18cd51b2e3e146434b998d622e643288bcb17b22e347c2c6e10d4e45b256fcb1b16e22b7c37091649e8f3d1c32f84ad1ef713b42748f6b80824a6a7a4c28305020e54051825b24b6116c2c58f6509de) (ReplayFast.packedGroup 6 0xc9227fc3a1277d0fae34683ea890313fc3f2447588ea12042c54311804e17ec310831100fe1e3c3c687fb2502101429c94da8623188401385fb0a9e151499e8404861f0c441bd830ea9f300bc3038404a9ef016c080818702bd4b9630892e4a9eb1d44a79c5d10ed153c634e8c60a9df0da412254ed818e1a3aa75c11902262892a74c47b24b54c163049304a9cf1a9c694411b8c0a0b4408d54df8c2e537a8dbd1b724fd539607d803101251eb63d6927e80fb087c03e54e38ab610aaa68c5f7044e194a9f0c5a127c14a46309803729a12dce1678b72a3a708fc32e4795a3a61a4205ec79501790a9e01f82a68643013c9488320a9c31e3c03d54df89ba1032a6ec0bb15e9536e0278424a52f198c94b54d986361c5aa6bc5e10d2553560f3827ca9a7184ca68c47b0821533e111818500fd5336121865ca99718bc96c54c98a2e0ca2a62c5e52989531e2f385ed0d5553162f586aaa9871d941828290908f16ac1db8846a983184c30884e8a97f054c0ac801ea97b16d42ca87e4854f0bb415354bb84ba0a92379c59128951bbe37786f30be552e612880d7295552de1e985c102b606c2a5ac5e30bae1bfaa59c3d3028e06b2a58c5c1029206baa57c7090832140c2478785106d52b62e08149036152ae1e486a7236552a61e981570359529e0df88b4a94b199422d54a3894e14ec26342a78c3207ca151c2a7071a0a8a237c591279611baa50c69d2315527e102832aa93b070c24e549b86960cfc65954998c1e07ca9fac76127ae0d2c9fa54978e12511aa4ac83323424faaa49c709094e113c2cb84cf0ec1362e37086e51b1551be2d3946ea9231a9c8d88764a91f0f34150548d8d4e442aa45c593248521f6128887ca9131b9c16b5487879a4832a42c3b30ece0f9a1f2c3af06ca0f92a41c55d239152060318210a8ff094433e947d817609baa3dc25103ee0a42a20d441111951e67aa81a51f8151de32690cea8eb1da404c54738746076c1a682daa8bb168433d945d0e991f3e14a87cf092551c61e6920aa8df1d9c45c546d8b3a1d32a35c70b055a1fac3b054698e1221ec8e554678e724f5c3b054658fc61f0413654538c2a07b291cd23905a948aea29922b03554f0e2d193c2a8c711ac2b885c4a8c30dfc16a545f840a0a82a2ec251110e223c3e487c510da0a4413682210d75516e0f686190c2a1d6aa2cc7172199515e1b28098a8ab094413754538d0216743a75451a33e46aaa27c59d08dd51361bd82d4a897113c2355449811a0d9c0d15447894e14e428354458786510e34e88818b7630da3c4c7891101510641584c6a87f08347b3543d800220f2a1dc3c307b550e61e193ff8b724ffaa1bc3c30ec150d61a3928284eb0f2c13a54339d3e141a409cc370d7a15c4409886aa8630d741f0542f8c9a1b02a16d19f285716d49ec54298e161ce244ac4a70a721c2426388950ec150860619420a84f0d1c1ed54258c6a1952a11c69f0ec5508605f801ea83f184c20951f3a3e61d2a417c789105d5076156941b8dce4fea8b6c5990e7245b43a551d987b647643a654198d3a30da5e2cbc508c9505e2278464a82b193439d5413889e1a742495411855a4fee1d393faa81f185c208540d8c76084aa05c887103a124aa04c70b0ec24f5c39b540789323502a02c4b10215500e10f9068a80303ec14153ff8e121d829fec88724854fee16b87d5111a1d2a9fcc1e105e14fde2568528a7eb1b9439c53f383ee0c2a9f8c2ad0e1607dc18587dd11364f629f7c7090e1634529f6c5bd0ab6174a9f3c44f09254f8e2ce867927c30eb43a653d18d3e30da74dc5db1d354f3636f86e119a14f2e44888230b8948ee1a2870b27b21b7c2a793de9f0b08f47c250ff818e0a0a6d6c599248530de91d87629027204c2354c2d8b7e471a4fbc713055a4f3241fc3d527a10a1631e842a84cb20fc13283b1050a27dc69f876726b527de142849913ee43fc3b3859f1b5927de13283b1186e0a1424c89f7185a4d6a8f4c821091930b61d885d10ece36f46d68dc70e1616ec22783c70ec222643e988130fca30b425284e909d6401c08686d306620ba467e83a523d127de13283b1186e0a1424c83cf07ce17443b385c91b7a36b46cb870b0a9616ec22783ff078e1d8444c88130fca30b44fb8464a70316ec95ac44f179d30de13283b1186d0a1613283b1050a30de2e7935a850b099441f8499050a43fc2e885c90b4230dc6968d25197a16ec2279243079e221c962881d01aa039424986a718d130de2d083c70e1630dc2dd8ce9055a490c19c83cf0362221c09b91f8a43b1a9c3b14c378b424ad461b921d19d14ad690e8cde986f113c2d093d9113246849218c3723961b7c6784feda7ce12327a2d23905ad1d1e44c865fa342490a142c26507620a149ad446997961a9c5c6428588d2099441f84990ba21724142865f1a3234b4699844f07fe152c36f8746979f1d8c41084928e8f16748e5888d111e20ac40b84cb185a119c0868f448cbf11a41328499107e17442e482850e8e16ec38593d91132226c44e87830f0a197a4fbc66d094a27da32fd1a1102616ec234844f093220fc13285d10b920a142ce83ad23961f943a686df094a2f3c32f8f79879e482a5e7cd890cda1264132844f185a0ec44fb84631ef203ec7f683cd267e465c1988bcf0e753fb62dd86b11946)))) (q (q (ReplayFast.packedGroup 6 0x4a22a92c5812a5d528e08a94a29b5709441d1877a859b0e9c3a7426d90aa1dec166826c988f54946d58c470cfa373aa92d5cb0cf25492ae5d5cb18890fae1dc83eaac3b078cb0e562587720e5aaf7d5ef072d588e00a800f01d558862058044ac3f0cdc1864dc58dca3712b0ec0c904f91b4636884b50581586e1dc868d2bc247f2afbd61b2bee3322b0dc34b06723422b0cc3c72b861c4c09c92b2ac2f52b438c561587aa179c2f686ab2b8d584e2dc85bb1b69584634d875ca8630f2ca1855c38b72570ab01c2ad2c05583e0e881d3048d583635890dcac17078c0648280a6df4dbc65696098d3a326a9b7c69f26dd48361e7920cac0f0ab48fb9603110d581609c8116ac071c2c145477f8efe49fab00c5c125c557fe1e69430abfb1c6432146e38b561d5a36bc6d70dc61752afdc1190dca0b5aafcc6330be50a5e3698296abef0cfc65d557b87a655eaafac11102322d82af9c6c9296a1c5a165c2cb04d557c69e783911ecd57be25884af058157b61e2869f0b7227da8cec205079e46723bec37f058a09aa08bc3c70e264acc657410f821e045c3be47958c221e5276bd4b3028e3b5ca7d55eb857a0e5a16ac22d21210a5e0ec82d485270a5c1be8292abd347dc90d93fea9130464a4453dda7ba47daa0dc5a10232506aaf3c5d70df557968df8d5ea6eb010c9ba55e38c161bea1a3d5e319760d1c68455e3866a0cec664408f800e003c04753fb8b424feaaf0c28304fe00ec9c355df802e002406655898e165622aeec3c32355576e1ce826c84df2154137554d86ce5532aecc0030259549e1db95270eb5575e179803f05e157560198244aba70edc37a85ab0eb557463859226ab9f102c0948b84942f285c34e89f0aa6f54dcae7556faade15542a78d86aadf2d842a58b44aa6f54dcab755cfaa6e3422ae6c2251dc1572e3408da88a0f15ac28355c983d20bd2ae3c1d503a60a827a6d093205a09a47a655c585de56b40f755c38e261d9212fc74304bd57062f08690ab7f055c0a8801eab7b56e4033829eaa9b0adcaa653dd910e16ec9ee55bb895a057aa91c7412a4556e6152829f0c7718ec10b525d8b524972adbc00301d556d60029520ab67193c35d55b19d3e140aad7c4b50b1556b6177861905e556ae1e983268f9f0f2406b86a70b76113c3e7550f856e543aa93c2f10c2a549aa48c5bb292156a6019812c860b0f243e48304a87b056cac341fb83fa07eca1e428b878a467c3ec828b0fc5569e2e081b4a3631a7c1e491b12845132e2cd84ca852b0f2434f82948997044c2a784caaaf717040ad81b49dbb08ac8344ed7aaf60ca2761ced71d8608ac76e55a58b0e15f427555a3a43a36eaad0c5bb1abd567e2b78829098d567625a8528aa2b54540d855918ee2211a409c3c90d3e204aa01c77111714086810903528063baa810d591044e08b48104bcf8b762f3a02ec05900ba0a7aa1fc14b287d566e1c882e104fd54cea998baf06aa2cdaaccc69f21b5565e8cf9595878a4702ac9cef520e2087c81f55919d8a088476a558f8226528aab5c3b503ce55aaac6c5c102b206d2ac5c00d042155ce31895730e2d56263848d36a8a30f1ca285587856e0c92ac2c1b100c206caac1c887233e32baac0cdd91c6e08bc71f42fd8df20bc2144c2fd051155fe0188090aabb5574770557d8ac245daabdc63f00c60852abcc6310e2d55de25b858aaaeb0f249ff55738bb6195a9b7c6a71b750a261e2830105124dbaab8c05b02bd55be1a28b36aadb1f74187556b806209f2ab4c05d042d559e1e79196aacb42fc85d86b72179558e126824700ba0862ab0c5b92845476e1ea91daa3c714ec8f1555f80060842aaeced304423cd2aadc1390e260c3aaacc159035d555e1d0874aaaab0cec5be428b85161d7aaa9c149033d554609382f4aa9f47ac09a554d840a53ea90ec5bb2439552e01e84eaaa930164030819caa8f06440d855458af2161424255438e86096c1cb4305860a0a4299bc145266d550602c8092aa7f04fca02428b86fe0a2c185552981d254a2a9ec1e702460bd28b6c6df0a9e45b2a9dc6f905e554e637c82f4aa6f0d4c19f8b28aa6b0d4419f8ba2aa670d441a98adcaa6352fc0d8552f88ae5482a96c039025954ae1c8838705e154a6073801ea3db06c48f6815eaa4f0bc4179803f03dd284e5098a170be5549633d8c2aaa470aec1cb5521836206cca8fc06101d5547600a815eaa3707dc838551980ba0842a8bc37f0521545609b830caa27079c14042dd85ba0e5aa88c2e5050119ae12d866aaa1f0f4c1cb550d87aa0aa2a36c67928d9136e15b84daaa17095c13f550987924f4244bc585112d50261e39408a9ff0f34a7f4311886e0c42a68c62329a1533e02694ce864310f419054238792508aa7ec5b129f952e62dd94b8a7f30ed49fc44bf805a12fa18ac10706294b9e2a892e688a70fc42294caf878e32baa72c05f29c94eee02b93ba8a5f110c297534d805a4d3292bc51b24ad4b6e1fb92daa2e70f3c96250fda2e61c84394872721f94db6021936ca8df0ecca3753bd84824ef2968c04325a1541e1e794aca8c3518413555058b7e15742e954198b6a5062a81d25b23ba09f27b3c2051ecd32be2dc8cae860b467c3af83050fc554061c6838304fd53fe8ff83e2a9fb14d48f153cf87a24f3a2bac44f0b2e15d2a7dc14707a6) (ReplayFast.packedGroup 6 0x37f4729866d2dad37f63978e311c0e04f470d44e1ad9a0e4c1c783251bfe10dc7098e271c961d0439f872f0e2e1c6473385d709ea1be409e84e11bf937feb668393071e0c943a0873f1c9a38a470a871909ea04f46ff872f0e2e39c42eb96df89c21be2439c72f1d251eee43987baadb708f4b6a8389071e0f8439f876b2d97396c3948e96ad935b6c216823d2db610ccb6a96c92db608f421996cb2da95b6e01a823d0fae5b54b6d805b2dc2052404856db806a5b6cb6f92792dc3160c1c780f903655b7e71d843b2d935b2472756dbadb638ec21d8e3cadbb1ccc73656db9c761d0421b8715006a49e40c785d70aca38e4b6cc49908215b5e43382828faf1f5cb6ac2411c7d4c0631e82f88faf086c119823d26021f5ab69ce4d00ae3892b61c7290e4e393a980c6b31c4638dc9808e0f0e52391c3998e3d065a146c71d96c30e311f5e11e82410e7e1fe471f8e370e5e391430c87291c8e1ccc71e928b1c721f5c2fd84b9080a13840168df8ada3175c38a56cf8e861d040e883f50c3617ca747c7291d1d5b3631086231c515b2e39987271cb15b263948e7ca9eb53d47354e53a522394ab63ce6f1cc210e46f145f98bf617e473354c187665302b62c5cb0a25109e02a8501084d5b062df83cf036117fe01385ff080913ce02d803309e55afeb5f96c11e41148e2918284ad870bec97756c1a23e110c8a556bfad7e3cb421c912aad7f10d421e8f12ad7b0164048407d804a01f294fc62d253d5aee31291bcac67439c21c8efaa9bb20fc3575077ac6633e2821c5a309d140a677284351dcd3bfe77b84351df115ee2c2857b09d13b7ea6e8b529d9f40a47678eff043a3b7a814d0430452088c8145043a086087c83b56b98b5213a2aecc00f2bb15ade06382808f1700bc9c9878b080d2e0633e8b80aa630f3ca9854c18ece1d5a8d2c5a30aae469241cc5a10b8a20e48e5531fa9821a3c3a1931ead6b0ab4b0256b386ca51d2aabc87b2aad5ac61d8827490ff0ccc1ed47cd8f9a21fab57c63308555ab61a591ba8de31a24378875aad57170ca20c77107d51fae12887eb28451b9e6d686e728815a7e384850aa7635a7c222843f2139084e10982110bae4ec28cec35d23390c460278310ac2716d4b09553f823e54fa90ec3c9243954162d19504a6cb00ac9b254af8b7652baa30c3a328c122562dc889493ef0f1c4fb546b878e51aa9fac3c327e959c61e38c5a97070f0c1e48b829f2b3e54b389066ad530eac3a556a7801a000c068537d823a4df2b52c1f720dd5a8e29a8d46ad4319042f9569fa14210e4857568ba2423c1cb458f22ad3b3bac77284371dcd5a6e1db875aad330e2c1c182f0ad2f0414096568d83a25a32b4ac56509d55a4e2a89692a69f12c49a756938aa628aab48c3fb0bde1794b47c7170a4d5a261fd85ef0bca1c5c2985121ad12448421c9140ad1b075413f568b886e3c52b44c43f088a444a9bec4b526f95a1e92d840d24da185c17a559b8c16183c17855778c1a104a377c3b52b350aee1db86ef0eb50ae615c8393057655da83ac1d120e95a1620880090be55a0e2a88d46ad03031400f534f85724d3a9bec2b926f959ce172967289b34db427582ed09d10b6626c82d8acff07040df8a8ea10307040df8a3ca0eb074c1224999876a2662828c6130819409e1c5838305ed4096091804485c7154c171502380be00d404942e38a7e15245af42dd85c60b7277ec1bf14fd3b1e568833f15a53b0e77e90231d8e08841168ec2a0473bf411782251d853b1e763822720453bf68128efd043a08a47614efda0ea087c77e5025a082409c1118ecc9db741448128221045a3b6a812cecb044e4092828d0511e46087c840567d8b8607043ac81bb145159ee30b86f8acf30e441c382f6acef59dc8309069045e3b52b3bd6771dd608947715677844e088c84856758bc612da031c06100c6561ab39d25b05ce13bab38c28d217d59be2f185d70df10bf60e881d70be2177c17e566d9ea609a481955ad8aa656b2b35c5510a9235129f9c3c527e556b62a48b32aa7756b4a9d5669867e289ab33c34514fd5476006951caccb003c0018132a3770f0c8dd93feacc717bc2ee86fe8f8751543e19422acc33d8c0d28fd28a0f141c921565f8d3e51eab2ec1db1f5d517634f83a928b94b06943862f2581596ea11921b28d94fee37093faa5630c3495895949f331a847cc5659855a36aa189c39706260a7ab18c6190df53716b188dc519f558c637096309f473e8c7ce87311f49595e21c89d0868f0d1c5d18b9706662ebab2ac1bd1371594e0de89bcab6f0014adb5651831a06c2160c2c1072d593e32a82468d9f1b3c160564d8b5622e29e9c3a527a54af695e93e6a7a7166c9e9551783ee0d0ca8b93f2ac971c2c5d15649a33e15b2ae5c5ab09d14ff6ae593fcab470f6cad187eeac8f03b42505645a37632ba95ac5bb0d3a4ad2b21c1bd1ae559062a295610e121934b1e563fab2a58f69eb873aac7746bc149563984a257b2b1bd58323ad58d61af809884df09bc43553f1829a01640d04335866a0f249f855318b8254c2ad1d19f2b45570e1e395c2ac672f540ed8c44ac631b7c677562f851a41c2b16c39b05ad58ae09b8842ac53339c1998d2aac4f315c1998c66ab970e9cb0146c9a6121b24af34f459e8a0b32a97cee91dd610ec77352898c7a)) (q (ReplayFast.packedGroup 6 0x175c38a92ad0e2d378620b87410b0e160c4458e2b00ae4d343fc86b32502108c94f84f523ea1c6473c8ddd85f61a9c101408f806a0b940c9808f0261374673d85d58c3217526c1c79b03611f5e40387d71b0621c6390830110e1360e40188068f3700d43cd47d78d8a3a2438287d7250a5b2a552ce951cd64e947054873807e4e62438d2851cf5201e3628e7706023a22401c70510e65b2a3ebce890e423a522eac13d0e821cfc9d585d48f6b1a9c34f8d828d470e541c494008bab569437c40478d8a011a180c5d10e7e1da2023c5d50d46011cb638de31cde4e8421e8301273a137c6f845318a62377c21b8ddc8e3b1d64314d67d146a06e454c45d58d46175421f84370c51175602386a31bbe11142ea8e5c8d470e3c35180590b06016c0da46c5827a1972351c035027a5b840494047808e1a8c28bc13d006a017c04a902307ee0e542c481d129ca03e4054801f0a2e4df49864517827a0e541c481eb03e218541414047808e0c4428b8e61062204f4709936c8a2f011c22385d50e82397c36285171cd11b1639487211c964a1473346a3808e18a66ee85d5827a0aa6729936c808f0fdc3a183950b121d042c1838f0afa0e4c0e883ed09ba17ec22285d5065a4a242f9861d0c7218a4023806900ca017c2148dd5065e0aa46e88dd71bd6379c184828d0396319463082030d461c3c98c462989ba11142ea84411bb207441fb813d072a16241c98587006a408c0f78e3d0f364c4c085801f284203e405445d589ba110422286190c2a175c2fd83ed05f24e0c023806900d6017c6ea8dd71bc237946f48dd10c4649dc6f38661051a1754a4d8dea8bab072c36283090baa18963df820289bb38fc188c1d10c1e38a211ac87129922a9209ec13d062238ea09ec13d046208d40e8832d0c321372025c04b02de1ed226ece3f1c6e1cbc72244018e861adc3558e42865b1d0c3a083f72d410c467198417027a08c411a832d07120e4c1888401087a5b1c9d08e7709ba137c17992d68bff0e241c785d107c21c72200c13d046a0c443a187410802187431486251d0e3a0c38b82050d69100609e823504620c44728804f0436100430c861b1d0a39843928731004e3a1c73b932109ea146ca6d88031c2d100609e823504620c44728804f082e086c3a085830b0e1f5c730802708023a143928e87264213d4a6d88090f2601fc445851b02de385a200c027027a08d41188e5104361d0c3a0873f2c621be40f082ed0972380c0bd807f0f1e1fec2ff84011d02117434b47d7827a08d41188e510e821cfcb67863f100e3a1a188c13d06225b3c31f8df50e5e1ccc3948e7d0fae3a4a6fac13d06225b3c31f82311c2a3962188c13d04623814a69813d046238e41888dfd1d290c46027813d04361d0439f861929ce0bb418887b50f1e1fec37c84b925e90c46188817b02de38046fa92570e523822a73c7410e7e58c2a69c13d0462534a990c7412641534e3978e04a9371d0428b53a5886e4d3228bc63d0a2e1c5297ac5fb088a4bd2736c72d1cd94b5e9688e5380860e541c48e52a50b1d0439f92d6827b4a1409e932b8e821cfc99592d71c894cae39f872d1c7a53cc72452fb80ca03aa96bc2e72c614a1609e823f1c7d49de3a18395071e18e497d92769be3380c0d28df09ca74e74a6982829c27186c70988671be1384e1ca8389015653a414143e38e821c5438b84f505f6394a09ec13d065a092a09ece331c0a04f419683890b060e3c1c9858703a2183c7148e730c620c9c70992d70a4e37f41f18eb5250a1d041c4873f072615640c5953aa5af37f496b8d1526231c2474b52d78e163a5a942d28516420cfc5964eb5a93633fc19c8cc09c2707443078e291c264e8471d843d1bfa010c1ca8389072639fc98884dd29a64e6c179828325a139ce30786549ca74b5c94f4e33865a3762714c7430e820fdcafc4e1d82f61ed23ebc61b0e821cfc3eb4e1b8c66092a70ac73f0e425b0c72b84dd2cdd38166fe8e5a90e71cfca7996c290b31a7464348078e4a1cac7428e770faf137437c47bd8e864a823dac44527491c7e02683f70e861d040e896cf0be618643da88730e3e145c3a085830b0e1c5c29547b58f6a1d0470b8e871cc23a140b7871f004e01fc28b878f1cee1fec29747b58e821ed47438e610e3e110c28b8e768f6b1d0422384451cd21ed472f4531887e111472e43019cee10fc6f0413d87260e3c192832d0436160c2c3824b09c21f5c30e862f0c6614c409e8dfd1d2d04f675a8395071e0a841c983251c6e38ec09e8e1306024cac70643018602216468c84270d3e386209ec395071e0a8409e8e0d1c5e0c0c28094e7084d04f695287bd100e04f470744278e12319209ec3010a02109c69c813d0e561a7470293111cf1384e6fe8e751bff39ac21c8dec8faf07441c9838f064a0cb4125860f09c21d0c3a096cf0be6160c2c383f70a620e4c1c783250fae37fc7098deb1ce610e47344e1393220c041848e109bff375c71484391c4d264638489909bfb0e241c7873f07c21daa3ebc5830b0e0fdc2988393071e0c944c189cf0e26396471982ff1c3913863a09578865b086c119823d0fae5b54b6496db19260cb41c9838f064a160c2c385290e310cb601a838907260cb4270861b27424a2c26f82f303e60cb427084df25165b341c9838f064a0e541c4871909ea) (q (ReplayFast.packedGroup 6 0x1ca2fdc5bd0a4d01ce3a680730bf51fe68cf95dc8e9b01cc1fc83fb0e9a1cfc2d387928e9b1ccc4d189d513b220fc4a6839f0d3e126493789c68bf71ccc45d81bd134501ce039809900e61d341f0838f0bf51d361c485fa8803100485644bf8b7a14a2039c7330bca1774009800b00e60da41b2835f123e07c410b85bf2a0e0f3cb609651139e062476d85390e9a2732039c7330bca17bc47587f90ffa22ec3fd891f00e612fc4a189830e2e1c2c77944bf8e6623ac3fd891f00e63ba439988eb0bba17bc1b7854f07962734a4286fb097d1ff613284990ffa03dc8b947fd8e6627242f585e50bde1fec48f87fd1286260c38b86ab0c9a1c2c34e917c8ffb247c47585eb0bba00740058965025607c4088965d12720a041d8827d0d1e0e34a4247fb8e6623ac00e800b06c6259409581110e9a598c4e6854f0dca3fc23fcc013001602443fbc0f922e51f5e1e793b28f7b42c481882691ea11eb61e6928e8f2f0ec490647338e661eb421d87970bca17741fa865521411eb63cb83f707ea42723cbc733086a11042f285dd07ee1954857474d87ea0fec9a947338bee0fd4399874c8f2716fc2c5479187aa52b23a6c3f721591cce85d8437213d1c7e84f843921591c3e890843d088e110c88a46c5886a10ec78446a3883226aa333c41913e1194e2f585e50bba17bc50989e10cf2286a312c3f507f6572a30fc4c105a225b230ec4411e2d17fe1ea81b28bf70fe41fd85c90b9e162a2fcc01d0016065409545f78bca177432a41cf839a073c3bd45d5a33e48722c4c5a1178a4f822bec3d5036114be90e89f08a2f0ebc1f345018a7e27f226ec55311ed12fe1fa83fb2085108e2d989c8880b13042034401a18614048064317862e4cc21f1c6630cce0a92196c5d729ad03beafa8b9680f703bc03d404f809e00943d643118b7e174a181d3b12d390aa61d5867b0b261d3211acc2d2c2d0896275940f09d9080e43185c482cf02641f0816587661da209ec13d17aa192c5dd413d8c9a19446c9408f8b4e5302013c13d0552009a025c1c30ba5011e71d8e4709f238f2013c31109ba023c01380471cba1ef47324047804e011c047804b02ca377c72683e32db905963a1816480971d0c02581658a2e4a846f3404ba50a023c6ef8e7107c639b2023c311004e011c94287bd1d1a3a44180872d1cf1011e013804b0f7a1914023813d071e0e4c72a822f02ca494c11a83251c3238bc5ce83030e3d059631e8e8e80970fdc01387430e820744025861d0be618640b38e4f0e5e3742025c64500de56040b285f7008e012c3fd885f0ca6100431e909880970fdc3a1874103a2390c71e86390a5e17cc30c8e44804f05942fb8645008e04f433086b70c3e0894188932b1c72376471b958107da009c19686530ff621843c8804b1c1e101471e872d0fee533c1018e44880b146448e84331772215c3878e46840704f40e886192756080a196c61f0d6e17dc023885f0ca6534411792211c490c460478e3a844b023c28b8e3a84070cb46fb4165811e38ec1888e3f07ee1d0c2c485830afa074472086152512391c4018e490e4e21c2047c1650a661754101808e82cf1cb4112408f811e059429986c5008e04f42be85871cc2059c2748e85097a2eda0b3c1650a661752047c6c5011e39840b28533008e15f439f85870baa13a47428d8b0e6212f43918cd11ca23a1c1728422811f023c0b28533082e1d042c185870e5a1c9c2ea8de91d26089c4458e30811f059429985d502ca14cc362857d0b0e13a41018e611d0a023c3988e50811f12f43018533082e011c2c1873f0b0e023c70184bf0ffa1e5c20285291c2e13ec0b386e11b81101601a813d26f5080e1018e44844b1ccc72b408f827a21cc172808f0c2a1a8c87d42038e5a05961018165100e08943978e4e844b201c0b28203080a0892243c487101d101610185fe844b1cbc72d4165900e05942fd85f70bf2397ca7a8e6282cb37441018047027a1d042c1838f0e7e189430c93ab02ca0c0437c84b91cd6396c705802d080a20043c982251b0637b2112c04f1c39059609e93ab0c32188410187d7008e1d0439f81651cb2392c6fd802d0df212e420287f92502089492b93211c2213d402a8424844b188420b8047027a0e3c1c996d31c4a109411384f51bb61c643cd832482cb04f42c1838f045e08940b28d831bad059609e93ab0c32011c3a187410e7e07441f18deb1ba6495c31f86f9264237542f9855902ca23aa101cde1250a080c312c3011d29080e6f087d704060c0474b43e3827a160c1c78d8286371d0431f94d88407378436280470e861d0418083e30846188440287150e2e13d428d82fb06362a9402b8203253e1ab440482870c492a967138df71c1a4d3402a933c900b3784180863f1c6a18dc6f09285008e1b1418083e30846080c17d871909ea201494f42039bc24a141808ddd0405201655288049bbb2a943dc420380ae37843108301008e37741014aa58ff62a926eec7b51d21108e7308e03269a1fe435992811bc6187431f86371c5a3a0c02b929f084613d46ee87189bc71d0438a871709ea0c6c94f8e2c87c71b14023813d10e60b940cb90fb0bae18541b7831b1bc60f8c71f4de38d46025a1f1cded1c6a089c1f14de18fae1b1420b8047027a1d042c185871cee397c73e8621250a39ec6f08e0110e6) (ReplayFast.packedGroup 6 0x1b4c1fc8a1b076e27c41fd87150ee2282c3ab87090aee3ffc8e3861e87f70fdc2e08149296e5a221fcc74507ae17ac2ee83f9142e194c347876f298a461a1fcc6d3032e25cc1fa83fb0372241436f8a010b52049c2784197832e286c37081b9120a065c50d91cb111a1e0c4008500832f06e448282c30cce17941fb85ef07ea0d2c35585af0b82282c38a8709286e226444d88290f06221450085010da60fe431285f9032e26aa280c34b0e7214cc28048858b361b948f346ab8e7e0b0c333801d0016471c8f5888b0b562804b3181330dca20047fe452f9402049c4c14271a7fe282a10ad51126e507ce2f785dd0bca17ac50981f306621aac4ac827112e60e94333821507f214bc1ae8997055a0b5cacb87d08a5f17bc2ee85e50bd6284c333892d0cae19347e042158bba179400e8013001604ac0c98369125a07c410a865720410fe61fa83fb0da61b843728a1b12da28020f9c5ef0bba17942f58a1303e61aac4ac82710d5a1a7c4b98667003a002c7e2909502560ce4b58899683e714bc50d873f0d5625641388973074a199c2f585e50bba007400583f90bde0fec49f81f314261ab41e4869f1f8a425481c8133058a16ac3f585af0b1514be13889730b421aac4ac9243110e467c29746ab910a09c43558973125a0d342ee800b03e217ac2f285ef1426195c32688c9267e41040ed893e91931934333801d00160d7c0958fc0910b1774355892d0bd617942f789970e2e1c2c509865710c3193486646ab8d5609c44b98997055a0f342f285ef0e2e0ce4385886106d22414b0281b71416232407287d690c30f841d988608d570f341ae816684e30ebc138892d06c64a8c4a1899712b217ac2f285dd0bde284c35687170d3e137638590da84e31aac500821b0cce179400e8013001625344fe8905025a153c1388357132e085c26e895903ee3ee42b085e50026085c33383cf0b8206c4442891d1f79137600e8013079a03940d687d702bd09c64fe890506aa086c1d786670bca004c1388997042e3edc0fb92a312b109c633383f51f9a37ec1d785dd001617bc15b83cb09ba4c8ca9d82ef2b8a09c413988711e863f5423189e093fb0ebc13a821b00261794a38821512b20d942f7899703ee1c5c1a1870b20f125361d788c9036e24141b290068d57086c2f585e50bba0fe42f783fb13fa286c39f85ab0cae25342c589430b82265c38b8a170d56282c386917c93fb1d144e8c3af079e27363b483e68ccf199c005801313a202543338905139a199c4fe49d18cce24144e8892d022227f44b94aa586c602624fec9050372559c4de49d193fa27441fb83f5060527f62ee821b0bca196a4f8c1b91209273e1ab9360939b04444b949c7875e1372442c01d00260c74442494d8bd617942ee85ef0c9a284a333c5010cce06644a6897306ce2004496835b111627442f285dd07ee0fd4328865b1e6644c421c9150911717942f787168ccf199c086888b137a271c19f8351132e24b40a389c9811a066a4e3c10d111606942f285dd138e066c04689d1125a196c32880fb1ec5271e28085e507ee17bc1fa818f028e05244cb871b14161c344d5d0f51e02595c876494d8cce043428089bd0a660464500834b07f20fd41fd894d10021cfc2d5858b09e216bc36993df286d260e1fa83fb0dea25b62d584f0929b286c16185dd0bde0fd41fd86fb0dc22004aab858d0b3213c45004801929a1704400494da38e2476385899691ef1b7c42f488b9192199cb294861943617742f789730df61b8419c910e8ccf199cb2388c88ccf199c4f085ef0bba17942f58a1310c2280408c897328e22564356869f0bde17742f285eb14260fd44e8865507fe192c89748618bde17742f285eb142614041fb83f50ab2274432a8a0b0e2a192c384913122a2069421c8f8701f63cca333c861143617bc2ee85e50bd6284c280810d07ee21c449f83a9111625cc08c8a010ab2274432a8a0b0c961c54384866722a1222e438893f07660d94a38945712b20f24128888b0cda1d4417a82f303b20aaca32488b8bca17741fb83f907ea1e0407d89d10caa0c0a438c3f907ea1a34063878090c304343a2886110e2280408c897306ca0ebc3a285ef2a760e2c1f048718bba17bc1fa83fb0b5213c4b5986fa90c31d142f785dd0bca17ac50983f707ea1a3c329865513a2192c8a6912d034a10e47c0485f874247ca403c5ab09d5187e30f873f07f20fd41fd85ab09a213a230fc3f70a02062cb44855e8a031ccc4e844dd856e0d5c17944c1856e0d5c192c3cb064904c68f583930712009c26e8131098214040138e2107ea39ac1fd8e0b09e2187a280c38f031606c2260c2f7032e0bc2098c1310972007400583f51cd613040968e0a826313740138389072600740058501026225b409682f68a030fd4013838907260fec278850105e220162f285ef100a1ff42ab87152622273a402c3f71cea0fd47358013001610dc6ff93771d111ff647581bb13a1140600e800b025504c60138e21003a002c16182d10262382a26ec3f51cd60fec03984e91cfe12f450084dd1cfe01cc50083f707f61ff4280480387f20fec74a858a90031c2450547fd8a52053cb4847a7a4d617122bac7a70ae91fee1a891ba8f27271c4ea85eb0bba0fe41fd89d90d1e19e4745858a8e9b169c2fbc73f07f20fec3c940738bee))))) (q (q (q (ReplayFast.packedGroup 6 0x4400b932f03620f540754dd3836e06f44714d83826e045a357cd8312e9035e4df894901da17b42f38011002e03ac35789a701ae3e626e8c2ad0666506a6c5c08d20e9360eaee8968864b074c0eb8324978b1c4c500433d867a0cdc19988e2867b237419e8960976f24cc3708944954b2374370890c9437245c50bc6e1126128164bb86e51409284e36f896a9417051c38a832e94030ab4b0f49fd8116078c12249f18dea4dfa4f0c70b15110a9615288fd053d27663628f0493ab0a94ae3890a939f091c10e8912938b0f3ca424983801a000c4c149bd8386493440dc419103526de2cc87e493630f5496249ab8b6e268e20c8494932f0f5407281ac93230e6cb5649838b7e244407081ae8b1f14d42c7497dad8204d48b943f784ae0fda4b9c25717ba0fde14f920307ee09f24b6c6a7270125961ff84648cc716fc962800b036118de012821f009a46dc100427784e609dc1cb4135813a00e4005407b8c6e22e433181348093019492640238092008c03d49598b7a4ce24a6c1410296177249fc6170eb524e633280a108b5002e00591a6925b002ca98491f80165a1215dc00b0575247600595be9223002c99b490b801654a247ec00b252d23c600594be91d7002c8ea48d98016508242cc00b249d1d0e00592aa8ddb002c3764135801604d22f9c00b0be5007e005801e8dcf0fbcb5d4623a496178422d45f781f25502270d1d1165a06dc547438f8b321b9a18dc037081d011e72480471bf901fe0c386fc808f01fc0238e3e80fb013403e43018ba2159203fc0471c9201fc711831b0602391c3938e3c80ff009c0fa84e1049217f42708dd9004a013411086230bee0cc42c1838f060238f42238181036201fc56a8727026e06249b28df889c313842c1838f0366016407c874d012237bc01981a51bf117f60138e1e8bef009c2fe8e1e89c30e3c2c19650872b009c1ca838904fa47742fb4047a76a160c1c78047272a06ca023ce4906021d0c9538e4909c2160c1ca8e43071e0a842c38527008e1ec63d886a70d3a32a23d8cc990d3e36da3a0c7b510b231fa270c5830b0e13843a0831d060214a23a0c7410c621c523a6c0fb2afd1cce019805b030e024237ccd8b279a335a329c4ad0aae13a22fcc00b050609fc04e91b88bdf0eb405d922a8bcb0e441c382ee8bbb002c060968087f73ea475581631d6d0fde0058615252d09866c685391b0d065e1cd942682630f4c0a3835b0f6101ce38493f48017065c03982610bde157400585dd0b7e1d3437c876b0261065e1fb81c1032d0fde00589a30e6609841fb8653032d0fde00589a30e6609842f283f70bde170c1fd8559136e1c5438485f90ee2457a1fdc5c30016268c399855f07f60982464c0e52965200641588148b1f1c24243c5b9094e163c2e28849233e20c43ae84870a05194e2ad8c2d0e9a15744db8653100227144d8921f27d5201607283d517b91aae2d587728cbf0f5491945318f4e508a1c9c5c10bfd098613081970e9a177413081970cbe01cc2f783930ac61be42de85308cbf002c3b5453180e604c62e58130872709840cb800b0ed616fc03985a30bba17bc09891eb0df624741c98389004e201417742618d56002e00582610a62368c32f87689177508c44f88230a7e171241cc191013117ae1e585ea8ffb0d5c93047938b6a508a280cf9b2c5e43720f9c7a72855002e0058531032e06ec46c890b11e21e4c0058531032e16540dd88f103e614044754793832e16cc0dd890b0b2a24448eb88911046171429987330ff907ce29881970b66002c3c985ab23d6170434e81f311fa1fae2e2926b0ad9196634e856c8bd70d5c3d84423879e059a1fad55d043e08b4843421da3c2232410e8edc8017002c130c531094100761e487ea80331b842d8853f1071004e37088388017004c00588bb278d004e0058369011a17942ee80130766521c13a91e50caa092a005c00b076609d43c985eb003a17bc00c83cf125a482c130400b8bd61774348800b03de0fd43998939123e27644ea867b206e076c1e7920b12c90fd629881970a660fd449c89d9084627542c993cb05510fd62ee85e50cb20fdc1fa830301f2063c9a3492d879e53142f280e5054a4d1c1518387275a0f82488c1bb122122ee29887688f2714c41c4838f0e7e2732312c44f07921a9c06b8bce8a6301cc2e885308bef0e54312453180e6172c2fb892d00e61794009800b0b8e04c48e28793012214c447581b7117514c61fb83f50a611e4e2f280730b8e04c42ee85ef238a1bec49683f70026002c1fa8499154a1e4c04a85318a6247aa496c0730bba17bc2ae86f90b8e04c248ec0730bba17bcb6f4905a436513a401c3d3036104c6098880291cf1b7c7c448c9a0c20884848488b81ca55ea438c35f267d20061e183c712f91206240848c8fd30ebc4e746ab8376070447346679e26199c79045ff81ca17fa351c38706320a7a333c4371e69197e438849a8ca71c2c4c84625804e09fa298c5312d8d187e0138395071209fa160c3a128d9098613082c08bf326dc35189a28a5f106424645018ace1cca1fcc5c50cbe212a0f9c5530a7e23f20cbc19703e626f2138c0270fd1065e0cb8a1b07860fe40dc91cb120a221c1fd919f04e1065e0cb89730372241429783c307f2199c1fd8a0b0b3622521fcc19712e60f5c33385e50bde) (ReplayFast.packedGroup 6 0x238c34e818b1f1a06947fd40cd8b4e16fc2e987672c2a06f406b401781da002400b80cb1bde033247bc64b2ba123ce0c8837091bf06340cc852a8bdf5a349ab83988777252446b94a686930cc419342fd92ea249446f82fd121a177c004801b0be207440969538867b0f4ca1e42fd85fa237c4ba892507ae177c004801b0be21bec09583bb11ee469419e85ef0692381c1e9920485fb25d449283d711e60bf4a5b833c85fb237c49283b505fa24361eb893c91e723cc46f8975124a25ac47bc5df0012006c2f886fb025646942f7896e91e725d41eb8ddb1219237e1988975124a0f5c0dc94b7121a237c2d083bf127a23dc4794975924a156c2de83d70bce17c461681490e2e14ac2bc876b0ba5222612886a11112475a4b7c3491fad25ae2d0839f03aa075c0e883b505e20bbc369810d0e9622443c393c504f9259e2df81b0924b24942f885e70e2a074c0eb8967066256aa4b3c963037230b447c4963873e46ea492c963066206e419f835111be24946c5891892c70f0c4b193ff131a4f6c4f4496391421fd41e191b492ab1c2c46f49458ed6541249ec76b278524de2cc86df0a72555a499c5df0012168c25696d909d524c638a8326924b06f445749019bce070448045d593da17544aa491f8a8a1c3439c48e7a342522a46bc1d303aa0f5446b48d187360e7449948ad8b6a1d8a454c2510d3e0c121a4c3491bd223ca1a4c113022225aa19ec33d12be25e41a488de8f4b1e949ea4325879e0c923fbc2ad00391ad61d1825128d50e660e981d11c7e387c1108e22864b011c6f585df0be20c941cc88e7240a0ebc45486fb0012074400b86b5154a1fdc33d89748fef22b40db87f711a122a61cc88a9240a0ebc48f88e7064a177c2f881990df624c42f7892509dd24c62ef85f10df600240e880170d6b1ad407d80ca924b22a41b48399031a00449b3892381f24d1a473c1d503ae239c1d7839691cf22a40ea81d711ce0e5a490cf5b034a3f1a48fc0090036064c09548e787be177c2f886fb176e4382454c5e70bbe22a432a81d303a2273a454c8a911bb07440e9821d843a086c34b48ad83762862454c325115219ec3a7892e915324c43a7cdfd2c1d1ad67ad826920750e661cc86b501320ebc3a788a90bbe17c437d90e09153074c0e8959314351d3e2ef8009003617c46fd92a90df643845528fcb02ea3bd235ac3e707330c940ea81d7072e0f7c1cc81d103a6087483a86978bce177c32b45ef940a1b84509439987be41d449889130cf624ba192d205075e37dc454839907be380483a85ef0d2e179c0e985f103ae0c922f7c5ed0bbe074c0e885ee8d2f17b42ef81d303a2245c2f7c6911d9d0e661d783990bde37ec34b86b5122d1a5e6fd8697142e1ad60e981d12b251a5e2ef85f10df637ec0e981d10d2e244c81d906d043e3bc234bc5df0be21bec04c835f1bf6248449889190b421d3c443919f27b6248a2f7c3af0d6a006c004812b01320cc41cc80110bde0d7434b88ad121a2a9446f85a10e9e0ab444687d5291223cc9e1815f2d8122b62f685df0d2204447e146978bbe17c437d801b001204ac2f68011002e22b44bb89332d8212640af869701a2259c8d280bb11ce25aa2f7c3af0bbe179c2f7865703a6074481045ef922e24c448988a70bde235246bc0e5053d1ad604c8331075e0e642ef85f10df61ad41ae88d7123e17b42ef86912311235e4b789011bea28644c981110b420ab47a246b5813217c42ef83af0df6235c1d788dd124a24dc35a88ac926f247c490492583762352490c1d11c05247e0dd8aa491bb07444b78df51c0624a2454d205075e179c2ef8dff1152090c32d48a9a40a0ebc6fb83991bfe0f7c4548df111ba247c49048d7927a06ec46b4921928a177c2f886fb0dc2244c49b86512305247e19885ed0bce177c2f886fb1242064c0c681992c6a258c49889190b420ab4370874f111a1f54a44892509de247c98b857f036125a60e8903a9243177c2f886fb0012006c0e8812b12d2248446a8aa51c07076c81d49219c0624c449485ef8222168437085ef09322482701c1db022207447d74969837623544b1c1db128f074481f48dd875e245c2f685df12c6194434890c68d6b0ebc1ef85ed0bce177c46e81bb12de20fc24c8969128e1ad434b86a7230d37c690283af1bee37fc1ef88a90012006c04692a91be223740dd87f712dd37c62ef85f10df617b40e88df11c122a9470181110d2e3ec2704c1d120b937c66f882d11f95380e0dd84991be937c62ef85f10df617b434890d29153177c004801b0be222b44548e0306d24aa445186fb1be238160888fc69c0722b40e888a703b640fa6ffcdff1c0317b42ef8691212537fe2f381d30be2075c0e88dfd2c1e087448b8325869e0ce446a8919064a4c0c1934dfd8bce177c32a4dfb83a60744a774df7a40a0ebc2ef85f10df6002400b80ed019617b43488f5721a602c45db4a1d83aa075c1d8839692eb25d43708a1c9beb25bc3708a189be3234437088ac9bdf1a341dc968c9bdb0f3c6f5c3b3240937a608c88dc9bcf06ec0dc89b89bcb05dc7524de39bc605e40c081831d55378e6f18efb02ee3ab26f1c17f02ea3f426f0cde11bc605a40ba8faa9bc7378475681631d7937860bc818102da3a926efc18103063bfa6eed1912505376e0dc89c29baf06e445a4dd58b7e)) (q (ReplayFast.packedGroup 6 0x2600b835b03a2006c0e990210332064c00880090436024c192818d0776179c2f881c50e2e0b420e2c01b0bce17c40e8822120020c2438b81c487770044004801b043607440e990210126179c2f890692176403c192830928b10c964bf85510a82152c4c9898d12662622168c01b03a60744810906f20d206643939066838b074481e4017802e035e00d821b0bce0c941d885ef05a1005e2ef801b0436179c32d801701ae270c2ef85f10df6071400d81d303a240ec836822121950b462fe83dd1155035e00b801b0436074434b898501ae24d44df896103b6267c327903483af076ca30401783a2074c00b801b04361a5c8104017802e0f5c46e85fc802f0f5c00d821b06d6064c0c681990662074c0eb86970baa0cbc45184dd130a234400b83d70bfa179c2ef85f10ee20eec38a83db12661fbc07d86ff233e1abc35682d112411ab60e89033206a1cb44b445fd8036086c2f385df1181137600d81d303a23ebc7da82211f810fe62c985510b660fe21a4c3c923650c1e3b990d6838b1b844b0401b914e071400d8307130a0c9400b890111690c1e00b8985064a22d449a85ed0bce22bc41f85bf129226fc26e8251036653744d380d51bfe46bc14a401b914e071400d8307064a0ec40e881d504fe381c23f95de860f179c2ef81d303a2593ca5389b911aa25e44ac88e306ce258415689c306ce2584198941b128a26b200dc01b0e9e0c9200dc1c513860eb44538307069217f435688e312f20d144e185e70022006c2f887170e1645b44d6893d1366057c09c90128d5b179c0e985f103ae0f4ca5b8359126117f647189c30bbe002400d85f112c21bec09586e11c090d2648088a6860f270c1d688d7129222bc6c5836706620d844b0960712f107160e288a707ae0c1c1a482fd038222bc50c8d8b06ce16846fa833110bd0d261cf81b90bfa0f4ca5b8a0b069117f6453830711ae06e42f685e70be21c5c48086ad11b6241c4aa9598860f06f41eb88a31189071618383250bfa244c46a83bb002e0712489c307064a03b41dd48d5a94e22d44dc8c2d1ba517f619288d487770f0c45a83c911ae2522183c8a7077626141de85e70bbe074c004801b0be222ac8cb83b107c20d7495486fb0e2e37e472285fd1c46391c168830712bd0eee1e18985077627a41e489488777229c1e183bb185a23561e183c712f10eee4dc88af294e0eec6c583c506c225e2453c947123624a44ba8913073a273c39f8017114e235c48a8251125e137490288d5076e30b4a568917123257b449349cf9252251c17e891a92eb251c48d89cf1251251e2f685e7079e22acb0a892f0d5a245434f8e428e9f0ec43a7492992ea251c4948e09037e229a704c0f71c0d251e4a3891b079e22ac2c181b29c0f07540e893070649282e2f381d30be2075c1e994ad1415380e1db86fe9c0319ec2c991a29bff48744a481d303aa0394a8640bd84a20a5204dc09b01790fd61fa955d2056089c82c48f98b264f2c6d6434991f2179c0e985f103ae1c541a491ba9bfb13fc443919f2871071617e81c49bf70d2c42f4df7895a155c2954df187aa24926f7d36d007e13ba6f6c5ad0eb537ae1e192089bd31c249ff85452c7900ee01d92689bcf1d449724ddd8c3621ca263c59b0232131a6edc003249921ee2c986e110f6490a6ebc35f0e313756208841308f311e423884cd0b1525ce173938687a3001c001815e857f00d49c6420d87a2095c14f820d0e7e0ee415f95eb11b10afe1dc873f07a2095c15f8972976f16e4b4f49f1879251724acc1b71bad09de0138276910b15644f8440582322212016c02d08091b1621e86c492730cdcb5a48978afe225a3fec55712b11bc61e587fc8ca7168c32946878b5a1bc223bc477127119ae343866a84db0e8c1364289851a0a220fdc1cb03f52a96ac291ec943b1cfcaa7431387a20c4a50dc3c52a2d285e2a094ae94270e8cb1c49f78b7227da502c3c52cbd1afe1a286be8efb0ddc3be49f38792524216ec02705b927b61dc868d21fd231645a82fd038223124f4c8af1ba6235c17e88b4939f0bf44c2c1d503ae137449249759236251e0e08928924b1cfcb1248dd85fa1db23a7c5ed0bbe07540e8827d29da5a3205ec029017a49fa26ec0d709ba228c46b85ed0bce17c41e989790d5a24944ba44dd9146235c2ea88dd0bda179c356839f09ba1d3c19892830fde467c90e89f3243a0f4caca898489bb179c2f8892f0d3e0f4c38b84dd1231237648a88db9146179c2ef81d303a206e446e88da91ab246c0dc88d49203179c2ef81d303a2237604686550491230632b81d3128e41c411090ce8bab086c46e86971182035c45181d303a240840c985d5137e267c3278fc1034a03ec7aa45d5831a228c19883bd11ae232c1cf81c10baa0f6a465c0f9265d230610d85e70bbe074c004801103a2195c04a9020915f24046f388e29157287419248a3802e035c45a88cb11460f0c1cf801707aa0f4c45588af067e37748e048a3802e035c45a839f1bae070445188c5295a30b446088af12ef0cfc8dd49758e2e13722eac5d50fdd033619982ad2c59005e0668017038b595407681c5294d25be174836c92d712dc4a04925937e1a7c4a4490d8ab6554a00bc01703aa07441d9827d0649033606680d78e7e37b2066c0cd0ba203b46ea8017036e06f4a6389bf134e) (q (ReplayFast.packedGroup 6 0x163447285b9185a25ec1e3871311e91636455808f136a069c2cd811307da268429b83f3098a209c2c4c3f307e216e44074483869e1ce20d3c8ab07e60fbc23285b90e12069c4d085410a061edc44d89c1242a26a2225c64b0e69069e23287090b721624b6081370f9e23042d088370f6e203444d858d0a66069c4e289d7121e120c22588d2890720fcaba895c834f16841e796c107da08d40d481a70aba062c50389dd1e963f84241946e8b1b45cc06a85bf07e60fc447589d7142e27e2232c08f08ca30b44c789eb122a2832232c08f115626d447d89c5141e16840db846511851626047859f101620d42df858d11d6283c2c48a0c906b202c3e7882d826e5b02405c08f115626844da85410d591f3e1f983f10b7220d446046ad87e60fbc1f885b90d591636299859f011e5b0409b850513f611942ae88c3036e23ea282c5b90a09119641f808f0893254c40089ea811f0fb41f7858d0aae1f3c405845d08925b04a5b84650a32146c6d1808f131624ec38580bb223a4ea47b9408f8b1a202c2cf855b0a660fb41f9808f105a044c262882707e60fc440785bb11ae27e2416c8d7121d023e047880b901611262c68557089222fc2ad88a502261f3c1f683ef2d8252dc28c851b02a622c4385911d25323fa2405c58d0ab6155c29983ed07e60fc424c89dd11da166c08984c5104e249c4ed44658b1a155c3e784651406272c2999173107e03544a889e70d4e202a232c58d0aae1f3c3b388d90a660fcc1f888d71076209c40785bb13f1023e2cb87cf0b1a14cc1f683f307e251bc047866d0da61192224c58d0aae11242ad88d48893163429988d7107620b4406858d0ab614cc0db83ed07de23a422489089077166c3e7858d0ab614cc1f683f3098a130c08986d3011e243a3e7c8ab135222ac2c6855b11ca155c4d78533296e25ec2dd88ab07da0fcc1f783f110764b1406a848f103e20a43e7483b87de0fc41de83d512961c2c3538fec8b1b22bc2de88ab07da0fcc1f8858d117a20ec4d280b308ce204440785bb135120ee45e85bd115e16340db88c501660fb41f983f1107616ec47148c5aa0e23b245ec8ab117a270445e8265119922f62de88af115622f44d488af0b7a2314475c5a70ece174a45ec8eb0b1b163445e85d291d71a742dd83ef07e21abc40f848c917b22ac45e87670b3e269245ec5a10b3e2792457c5bd0b4a174c24c88af115623ac3b394b72a0e23bc45e88d311620f1c2d0890a91df24a448a81b711dd24a60db88e091d726a445b81b711ca52b41de88ea922b0f1c47548af893222ac4e088cd036e541c48448ab915622bc48a49278b76203a282c3f307de1412455c8ab115e06f445e480b87de0fc44938491103a202a025c5a50095249e1f683ef089124762de8df69237074400b840b09d522be457849913c622ac4ed4919808e162a455c5bb07de0fc44554917885649342eb80030821236e2088652915f22bc46d88af122b06f44664913a60214a246dc3ef07e220fc4ad89f5243a1a9c2dd91e890030fcc1f888da88970fb41f7807508951196232880109851126325844892230c143e048af837a0f5c45781b90b3e20fc48883c1121620fc35885bf07da23bc34f91c70bba261c48989eb0ab652c40a480dd11961de40ce801700824292489c3f307e216e42678cae92170fcc1f8890a92230fcc1f8894f0786242e2dd8858920f0e8495b48f18a6623c2457c8bd0b7622ba478c3c307e60fbc47849018e1223d6ad893fe91e31c249ff85b92b6123ae8d5882111a1228e3f288a291c7541c47748dd87922f3a46dd21d0b76133a46cc5a10b36281a282c6af1066141246bc5a107da0fcc9f586df251923560db88f491a316ec1f783f10d3a12322c4c3ed07e21622462c3ed07e227e44ed858913e923061f983ef0e12143245ac69d179d22be1f783f1117a22dc46688ababba1a748f4483b9076119a453c3f307de1c4c28648a391324ffa42cc4cf2355162633c85888d5b1f9435647cf8b36044c26246ad90661ab23a7c5c127ed1d1e1d7929c8447441c79a8223210d1bb637691330872454a376c445087e447a357c3f107e61f922b5c56b0ad21ab638485028d2f1a9c5e74663867e0d1419c8b0e8cb7169c3ad464f80ae10d497692eb29f10bf62df82fd036117f623d90508bf31b7c3728cbe8be70e741ed45f18b261d1ca1545ef87963d9ca4f820507221c14b0882a08bdb051ca59819b01ba03840e845e784a21f3a2efc0e505450afe91291aa846708cc0888119168108ce588811319a1083611982be801300241064135801204d22eec00913051756004894c80f7002403d44dd8012198a1ddc00912f90e6600485f8864b00242ee400b8012002a184c00912590aee00482ba85fb002448e42d18012244210ec009121507560048a1c83a7002447841d1801223aa0e2c00911b1035e0048858803f0024376401b801217ca00bc009003d004602189728013006c10d869700360e6400880090436035c0e88373038a0754a8780110012006c10d80d706e617b42ef83b5076e0bf43488935137e270c33d801683a3004406b8009115d071600880d70012006c10d8370802f006c0e981d1218e40dc110906a80130024008c1d30036074410e40098036086c34b801b03a2074c810818d0326066400b835b07760024819822120cd) (ReplayFast.packedGroup 6 0x6cc0d88d0701ce0b446ae93db113246848e591f727d61b4c6638d650aba21122cec8c5051623a40658d53016616742df83d5185a06cc0d882351a0e039c1688d5d0e1616ec22793db113246843f28f5d21c6472c9f584a50072173c2e886d309da3592233c3ff08cd23b619f928291d31dac35887b121b90a2e46280cb11c20f5c14583cd0d5e36d49058cf52c261b848fb8887111a223c8cf87d50f8a4f6c69b814706be21c42f78c3f17a202c40ebc34d03ad239637086df19d9238647081bd0195229e90e8db490870f04453428b819623843578ca70516210a471d1d725aa21ba145c3cf075a168465388c5076209d41f0920b1a6e0cc467a870b055a490c145888691c3032c0df8d6c88a7114c41e4001800220f246cc5f118c9235e3858c0091ab19341a6873c845f08bcae648d38e16109a468c70b1a41233605980b11851231e33c867b1851231646288ab16d5231606581bd01d11b5e90e8db6811f023c36b410f811e043a0fdc08f03f520f6047883c90af023c42b48c3811e46f2000c08f00011dde047877691831c2c69442bf81aa04dc99740e9904e032c4558b35057e2da40748af10162475c443888f233e1f14437837d23562d5a074c25707620f348b996c101d24cfc18a8047072d0afe4558b0516d20f2434f8b430c960afc5ab48bf8aaa22f6325873a916f0f341d8825725fa4cfa458c111022633b2457c69f0cf249bc35e837906ea46a2455c1b70195229e1df8c64904f1abc4134843987e52e46da4827819606dc5b3480d8b662d5a405c3ab1c0120062b293168d5f06fc06546ad988232a4a5c8db68ad7153c36f8adf27d511263708dfa86f70adc76b42dba90208440339346819711240658a9706f629dc1cd82db158a16fc6168a8707860ccc385856b113622843ee87f510864a0c09b857d14cd0dee1bd873f01962a5c22482db073e16fc6168a8707860cfc3858ac50ad6226c45087dd0fea17cc9418a5714ce476c1ea82ab2a2916261ea89b1036204fc10e437b85b611246168a870e321c2c065876b21c50b6e0658a97037228ca065c449138a2b1c06582db1ef229da16dc44923ee221c3ec96c1185a04dc54383c707d9032e56383ad0b4228cc1bd8a57019629dc088834f23ee1b849fd888d11220ab43ea8787150e51cc16d81ab148609a41ae90930f2a425a065c3cf089216fcac296c1075e250c1f08a8707a2547492f80cb0e321c2c264cfc9034a3d721bdca33079e0ec456283e10662132453b811123ee4fec443837b233e15ae8d58ab4899311241e783b10b7e5614b6083e1062a250c8cb8a870e321c2c264804723b513265218a8714ce0844b524449958613242248a6715860f342da81bb1466482c53b83a50ad6295c2c48ac70be247dc3708a87110e223413a814706be467c3ea83851ece0ca4521870503b60d34a2687608b132ad40dd8a33076609d49068ac5150e48f4521456b956a0f340dd8a33241629dc2da8257076221c499f920d150e0cc41e382ad28561c2c2f8889b113a2b1c3ee87852c360c2c5628aaf03ea1a749f380d50f59112656184490993070454b4449958616d40dd8a33079e482c53b83a5158a112452b83b104ea483454383351485112634f8251003a0d2415680d529662a1a0f5c1eb173237ba1f9c64b231d0fc606a94b08353185c206408f811e16541f983f1038206fc26488b7297a06a4224889912960f4ca158801130d13261e78449811e06fc2ca83f307e252f4264856b113252b4a1588c3131e2324224456b8992023c1f983f1297a2264a1581bb11c252dc47d44c9811e165429f86ac83530fcc1f8808f297a20cc2da81bb038223944cb8393119204dc4da88a712f5023e04781a9137613240dc89028993023c40584c90662023c0d489bb073e0f0c2b544c9811e06a44dd839f0786132449583510ad7481c04781a913760f0c1f983f1233e203ca1b93ff0b361c143858a0913fe26540ad96008993023c26489950ad6231c046808f035226ec0a383d3295a06844788a088ad7023c0d481bd1375132604781a913760cfc3859437113622843db87f5037a231c26489570726265c50481371181132604781a913760fbe1cf928287db1c2c8e741a9811e06a42c489028353203404781a913be167c1f686af14110fb604781a913be167c2a286ac8353023c4f783ef0352282450a87090a8a48543568e9f0ad506a604789ef101a13244ff83ed079e0e4c35785c10fae06c4ac28957035203740a980170d4e0c9420586b11ed9203604788c7101a06dc481480d811e1626455808f142a1c244f788d110424852264c08f0992240c089859b07da0fcc2c488270a9e1312357c08f07de0fc43eb839301aa27bc4ab85bb0d4e1aba2c4c08f07e60fc440644c9879e023c264920b12e113262cd808f0dca132441385891157541c50448a58a0a06ca24bc0d5092d20ee33288b889930fb41f9811909911f3e1e785c10f9e1f5a41bc5c103a606d241ac09d033a55240188016903f09441a4480d901e202e2dd89ee8f9f04d40d846af8d5e207c24b450581c214122c6d4b30906141606e801689070384a5444658e12120a0d3c1f7061d023e04781a708ca166c2c68537105a14122c6c5b90d5e20cc04781a72d8204dc28288a70a76260461688e8811f069c04788ab07e60fbc4d089b50a6e)))) (q (q (ReplayFast.packedGroup 6 0x26361e486a713171e9c3b148e1837623842e18b2f15fa2c7c59885910d4e07cc2278bcf2b5a03542e081b307061dc459c94190cda19e4b268b3a8bcf179c5984989ab5a17124c3cab90d3e298a4c2c69f1ac1260e19f8afa930358744b0497f8c66149a41bd481106d25f687e9164845b08b481f497b8d3a298a41bd57b2b1620da4bcd25b2a0609fa4bac61105ed25c6a158b248077095c1d8803a8ea71d4c342894085bb0b7413e49698d3a2c0a403c4ad100d25861e79507296e0dbc1f0495f8bb648c24aed5452d7120deabd955f106d256e00a812a92b312b44a8894f0121255e31e930892ab09640544953a5364c9c3ad49098ea224224a8c037006613aa4a7c05b00be4fda347d221129d185614186150d1d253e70d894d849639cc122403b8d8e00ec13f422fa066419c11090ba844f00540039623106d088e111822f1e06089c83d494b8aee160424249498bae4d724a3d5450a4d24ee7c582808433298410c852c8c2b0a0c30a827c8da3161c3688396859b48e416648858b56221249ac4ad0a4e01a497049338c6614b215dc5ad057520ee2d9848f889e123a0eac83b03a924c6a5b8a26925f4e8414048b3877215e42598757116622e2489c1490b82244c96e492d84ae37c2495c037253524a601b80410339249ea758a31022229d248ad25b0c1a3b0a487d6691451242e1a9966692130a0c140803f0e85240e30c82488cc7029422d415d82ba198a47bd54308b5198e33188f691f71524639415d8cc623ea0aac15d02aa005a47dc35306962c3247bcb1f069e32c247ad52b04f923c61a28b9a91df15e49c248e98a92154c518422f845e088a472c3c311c30f24b3846ed8e8602a2333c6ed0ccd231600a84b51281050e0a6814291671a2c37f47998f324b7a455c45b0bd2178438b4841871a56143a1477f8b820f540d981b102a60872379c70b14350e661a193f28287050c00b437fa43a2a4a16bc793243a2d6a12ac065002d0326649852a805352dc2e0802907aa2104a5681b30362039c0a981d3037e170c38e933f0762095c0dd8a27145e09541b782dd0192464a12ac3b104ae0e640f180c98cda09f405580c9145a1bcca168810805352dc2e0837f0052541c1d883cf0362465c1f08137066206fc0dd8a25144e288c15683c503fb1c2c959942a805306fcb3e837f04c607040148559118a59fa014d67d038252dc53f942b11361f7444c87d30f3e16d438588b314be1654a5683bd0292086c455819d03420434198836714de0e94156946b05a606ac16b830b04aa181401481fd0efe023a455d67d2cfe22ac46248d18a661712466c5510b89231652f8a9b152a16d43c9926b24e122ae0a485c127ee209e64992e08f2b1a9cb1d921c86ff06fc3ca967d21020704a5880d5295a0ef4a5b8a7f14be1c2ca15834303ee226c44e87dd235a4fcc1bf82990d4e2a4a3cad4b70b82541c1e781b1026e0ec40df83e1066206ec5138a1f14461c2ca1581f708951abe051887d0766032c3b388ab0d5e209c3ca82751a6d1e566e48795290e23145e848c78e0a4672457c3b304e922ae051887d0ece0ecc45786af1b9222ac5b3948710e22f4469b88c58c9a57446da48af814621f43b380cb037e372465388272d621a7c69b870b2b2a226c44e87dd235a1e5c50d8bd0904f21f40518767104d040e00a8103274d21f647080cb10fa06f46168d6f1a0e357447b8d4690fb06f40db8b348e7b152c372873c8f2b1e5461f48138a9230ea3cacdb52972329a165c85507360f0412882cb1b551b363668109096d1b06345868500351ab63858d0686071c2c69c41f38b6a07ca051c303014623146e68c2d1a7636e4ae8864b1b2116761e38c36889755b444d430381461abc6e5428b8b4a172448c40a3918a167414596c1014645cc07382d1185a0eb42d080cb093a3b6422583031a7236dc62093db016222643cf91a103564facb54810d1b7e1b4c4744303918a0a2c2ce80a3093a1694b6085bf1db2112c8b980e705a204fc42083cd0d5a157448d81d1081623a40258585095e482c3ca95e3090a00c418146ad8516028c2ce88c5093a5b0476c844b079a08d4616920b11ca1a648e590df216a438444788d70ba2070c436867b218210ec360444b8b7e5b048b980e705a20f341d88257267e1e5c06495472ca2197413e804b00860c0a051c28b102623142ce80cb0b7e45cc61680d501461ab4225855d00961ec48ef8c3311ee3002225c87d110e22348cf87c90f0622bc65088d319061b7c2a5844a915f565405e8c0090fb4fac1f6d1d71875028e462828b0b3a204c02396c1026e30b48b983cf07621e5c45780a311ca472c44387d910fa32a469c8cf707920fb2051cc2d0b7e1694a9080a5014657bc2c5487d91ca472c443888f0fb221b443e8c6518aa234c911487d8d3e47ec43e48af8f2e16fc2d29173079e0d94457855d239256d4aa048af87620f3ca9080a501460ae41cb487d979a2e849f5921b2b29204e2ce828b118a032c1e79173185a08d44098ca91b4e34e443e870b18821e5ca4096a517a5204e145859d079e231411a8c2d0b42032c45788cd0d2a231c86a88d310262342457c28b0b3a23148b980d5185a0eb43cb88af0f6249bc690923d1b3522be5c488af1781167606581bd0b3923a62ae840b09dd1676462828b11d216742df83d5185a) (ReplayFast.packedGroup 6 0x1ea4940883f15fa2ce434f83c91662113c90e93810b76227406a80db0f0a21b4246852f09ea11ac21089a48a5f2cd413b8b2c88d74b14963932f071a05640a9898e84d70024235826b0bce14bc1ea8a248a5f0f0c2ba869d0a5d179e1e0869f052a15d41e98a270c4a2c922bad2c501aa4e0429742bf8e32436a14ac33f2b2a22843fa889d235a226c3ee870b25060de41bb8295057e0c32235c009107e11ac584839f16b61a9c90e889d11421e143fa849316d252dc4768b2a892709dc5a3446b8166002441f846b09262c0c4c1839f1bd5124e358869f073e124c44e88a110da1fd4941833114860cfc1a8815d231e2b440f086450e52558c86d4493abba25d2235c83f296e0f4c96280d509260f0434f846b27022d5a249cb0307864ad2235c83f07a64b1406a839f090616fc0d88151038a037400b94b70d6203b4131869f08d6086c0f18089146640e477782810ed61d442e890d91bb642fc30290b30a82013a235c69f078246ec1a8938115b10b2e414840483b31b4ca0440b3801202cc59c81d904d706f451b41d9907e2bd4584825116720f041ce8b531dbe167c5ad921d0b761a9c44c88a106921e7c42a877b0fea03540d5826b0556267c963810d0596076419882ef163502ce24980b3165e02d60de8a2c8167124c0598ae7145219f405a846b0bce2bf2235c9b11662035422785bb0d3a167c95e846a816702cc4d880d507864ad4297c1bd145d02ce0598a21155e2b82059c67d0d62295c06780b30d3e3d62249c83f09262cbc5758b01073a0f04128869f093e2c8c18287ef067e17ca24fc83f160252dc1e98b4f258a16e44d94493892620fc57e869f07922b9c33e88811661124e41f84930cfa2b84576921d113a21b48c7864b15d1124e41f8493073a295c1e0869f0a5e4b4c06a92c507a602ec24f452f84a21f2c42a947c893f0e7452b945510aa1fc443585f3134e290a233c597089e119a249caf515ce511457642d386ea1d92160c10d278909de2db844f0a5d09be9ea84a70ae9002624f82c104de0ec45b68b510de60f3412b933f0662167c5ac844f00122dbc33c83ad27c6223444787d5102e512c05581a50d8e0b7413e8b1903b20b4c13b400996da16ec34e87ed113a1e1424980d500121eb2379c2c116a22d642278b6d160e2d642dd83c90d421d8c5e7889d01aa1e1424687d716ce10645a24375913a46b444d87dd0de509be5b68b5115e619f43e38a35016a2d6434e94430d7a0df41ba826e8f8f1f1c5b68b5115e619f42cf80bb16b2512c408919f0fdb1a742b6839316cd1f1e5798b6d160e2d4433e859f075202eca2a87c70fda2872160ca8715be2bbc12b8b3716da2d441ea80e5132e0a7c5ac8067078646ac44c91a1058227fc083892495df2db4583877114652b7e59b8b6d16a22bcc33e944516b12b1e592871316ad2b163848b049587168c2764ab584f20922531ca630855228e25388a2955f18945764a97874a51aa543d647146929de1dc875b2ba65782377c6ef2bc1299e1dc868b0c161d6a531c04914c12766b45870f13b1298631c92210545295e57e94451605290e592833f166128ce358869f21b9260e4c18afc944b2bf40de8a22943b512c5ac40b3816602ec51049698d3e25a250ccb572d82056c4bad595164923768b98b0301aa16eca094647889e2372212c93b072225d2210c6470c961092160cb6d16de0b0459b441f883e10840004a178b561bd4a934a158d3a283e384875c91fb32bc09c88fc941b097400b4a0b82721c4c8f147a18f42478a265c82b09950a5e13f82970eb5282637294a293d732bc47ec713286521ee384887a909f27ac4274481889e1a7424092148f5b03941e783b104ae4cfc95c87ad13ea48bc91688fd0462542a503c1af29ee03f24fac0e52b7a265a470c1bb13ea23841c981bf145927fe5ee81c5077248bc1fb49f5837627d42e088e107aa06cc06a94b713fe113c0df8a27140628da4ffc1bb13ea27fa501c3c7116927fe0df8a2e93f719f46bb49f997f646fc60645ef86ba17ba4fac5c10bfe23824f7c0df01c6005a169c2ab05a527ae436942e90171a8440549e795be490a4f2c3a9017619f44f287c728a9278e1e2947a91c323844f181bb1601278e2da88e103762d4c2ca8793113e208c2e285511679069e8fb870b16260ebc8cb83e115ae0cc40d348e193c623844f394b70fae03540dd8afb160627a61e392b493cf06ec58449e58b22208c3f6946293c706ec47087d701aa16444b685b516b61e4c44f88230b8a154459f49df8ed2368a4eec1bf143d276e0df8a2493af16cc4c6475d8b6a1e9c3ae49d5811209224e7c341034d272e1e496588bd7056c2f5483d8ffe20f24e1c5530a922bba4e0c94318a126fe4b48b088cd319a422d49bb8dee04a4ae446698cd20e5a4dcc5530aa215245a049538082254a459c4ad116525b61e4896c83fb0f1c0fe474787961d1a17ec3d305f926d630492348c070f1c4da402d8c0600b244bc587112d0b7699f8257079a0ec416e44878a6a121a4dac1391789247e1a2891e82370f544ea402b8056046a4d9c0d5069126be0548016935b06ec59649a984b2096c22d47a584a21e924d3c6a10cfa1af24d2c66d0d71268601980fc933f0e7494148e1838223824cad46d132749149f3498f838a0a0a3d2c3a9055a1e92470d4b711c1)) (q (ReplayFast.packedGroup 6 0xc9415683c70d3a1d947a4889b068e48da24bc38107e235b220fc5bb152d0dee1aa83278c9a37a2164c3931abe35b434e9618858f15143ef42898d3e582206cc37723f10076308801d1b5231141ce828901b234f407281b90726265c5b68dc9028a04fc1928f4917aa0b1619d886a81b3007414488c901b10abe2dd86a7233e1f24a6187e2851300746228cad04a20e743e380d983722db200ec611073e007461580d9055e300c14483d501ca52b44cb8c3f028a04fc1928f492aaa21aa157c0d9003a232414440d9803a0e7c5f383c101b2300c61a88812355036600e8be707820e7c61a91ab11421fd4a1d833101b20a260dc8af281b30f4ca598147295a035461f879503ea561c4c88bf6803b06e41cf83d70166007407283930bfe265c2d780d907860a240a2813f064a3d2415788a10fea54d41ed42b1876e500a157d5dd0fe10a9e968945309090a261eb8b2916ce54dc43540d9932e04dc2ff85af072603941eb839f29662d9c5ac83c32356226c45087b70fea0f6c20f80e529661a2200ec2b1073e0c9c3588647003a179c1db869f06f621a41eb80b30b5a1dc445c866d0d7900761e1839f07ae03b4b138347011a0dec3e0801d0b7658a200ec69f07ae0d1c10d8251073e508c1a4889d235a0a440e58051003a0a2465d401d84a21a7c1a4839f066634ac06c801d055e0b14164877d058e02dc24b82a68c8f50ec3f7919f12ea0dee8cf88a92bba34aa193cb07165222a43f788ec85630e7c15894b307a6120c0a380dd064e0d6c08e89c906f50c9e8e385af29660354a5b832707b219c43239423194d19c644e88a1235a1fd429780bd18ad191e1a5898e864f50ec3f787c9237602f465342a79e723b441538eb085630f5c05985ad073e2c1c1e98483296e0f0412896130d3e1ac45ac8b67003a508c1a482ab1132226c44e88a101aa03643db91ad0fea06cc0d6829107b6160409b815103ea0cc4192832708660ac420fc771108e525c5b042b190aa23fc58c82b1055e1df432382c5016e19b43388677090a107c968904c905f10144178776917b150445e498faac2315a4c1c47f1e911a261a58b1885771a2415d461187ae11740dc80b287c718441f1869292eb577464d4821904209da492c91329610a5e3e982970ef51f463e880cc852f093c14b47df8e124f7caba47299a56345c40d8d368b3b1a9c4fb430781ba023408e819a860b02341b085ec816700240598da9032e0c142498c910ede28ca182c695188e0c1a0cbc0b31aaa36a40048305092632441cf81971a46367444095dc832f124c648869f073e0f041dc873f238e0f4ca5985750b5e03546ce824f28461e54a878925114207d466e82bd0fea065c2c6928317860cc44fe43059b5230ac1ce83050f2223246d289771a450c161e18c2b073a3244128869f0aea348c18287ef07b63674aee85bb113a0d248d68289052115d68e394b30b5e26ca059c00901661f7c6b98d75075a51b4443919f2b42596c63b8791119235b46578d088927095c39440b380121f7c059859d0aea124a0a1c0bf038a050c04081a08b3b35cc609867d09262324ad08d5f1a121a742ce44939ae631dc34f8492920b076c81c44939ae62ebc3b8947725824372059c7df0012124c2ba87df001235cc63b83c90d3e1ac46af80b31a121dc4385938123160354a588718816702346af85bb089e0d84a5b85ed1ada02cc6b344939ae6304c33e890518ee124c2cf8791119235b46af8d090d3a512c9dc95c2920b35cc609867d0d3e124c1d494550f82467c3e480bd01aa52cca588d092b8635b2267c4a7099e570a46ec69f06ea5652440d19111d921ae1e196448fe336d46958713286d1f7e00487df0ee21e4446487192b12438a3efc7df195a1ac46dd86a70fdb1dc486e47e781aa4ad23efc3c30ee228cc3588c9b0d3a4e0406a94b32962319c38c93e48f8f0f0c3e38d3d067e568a3e3d1c7296636ec2d780d529551ea60e280fc8eef0e94afd4729932e23241ea80e5027e05144fa81c51e911bce04080168c8f0e6c42a877b058a576a2f3c33f18cd15d64cb83d501ca04fc0a289fe852f0ee414b40cd82320332297c34b0be5125e3bb94e0823b04740918016819b1b9406644938176304a004c0090939108619c93fc858304dc10ac5b90e12511c3ef93be834f16e43849495288d02ce2cb87090fcd0026059800904ca069c059800922e620fc4e280d512d20b045808b4b16aa0f242dd876311122264575879f23420852160c83f22e603544e284f50842125c1d685bb28da2c0c443919f143108569f0866d23961b4c1d685a10dbe490c5a68b13234a0b0410a41a7816600241e791732d8220fc4e280d5026e069c5a98b6916b62c24353921d1042124a0d3c49f12d2125c5a78b0116aa15b42d08899113646843ee9243034e2c4c4a18b22892f10841d68496893f16e42dd8b56892f51b4b2d8887103a2372210c96916ba191c585426b920a4ffa0e3c4190d4e2edc28181370ae6125c99740db84a252aa05ad583289d02ce00480b301b62cbc05a8b53073e20fc58083c10b7e2d2c35082952bba2c8c45083d30906127c3fa81b1049e4a0c0a883510696071456b91f11625036e004826b01b628a459c8b310c4a1a742dd8afd136203549c093e7078e1e1458f889d296e15b443e40db84d6002405980ed038e) (q (ReplayFast.packedGroup 6 0x3ac40c08fee8733162c3a9899a870326a42c54197829605040e24011803a065c24d80c70d1a47f44f68281071a00441c0826185ce059a008c01d13da0e3434680c7050247f430c83b904ea4dcc90783e9002221cc07e87812a8a19742c0813d2a0e551cac4871900922e148b38f330e1e09821c0c01d032e126c4f6824f0772031c346920316b22db45838b19074a16ec353921d28d62274594886d286247ec56e437b913a46b444d87dd14350dde122942504990d2603381a0868316ac53b4197803a51040cb43138eee1e2439e430fa9624df4282430d8b72282a169c36722210abe1d182510b390346b5380d103a2552a077c2bd023e501203dc5b90c061c4c09c87a0803b007403d8d7301de0b4c1b29471195a0c3469e82af17aa0d0c38595071b761ac438c948c85a703bc03d8c45003a35cc5b682af17aa0c3469e8341078e1c2c1698cad079a27d42ff8393132e093c2d78dc9026e1d8408b85451bd2226444d837711fa21543ee84a7061e370c11088752ba50b4e5ea8d3d078e1c2c6dd85bb0d4e0b4a186c01d00f635cc4a180ee855f03bc03d801d2ace35ca077c07b19f2311400e8d7301de0abc5ea834d062634f4156830d195a541c4cb8d831b910c36156870b061a0e62189c07b003a35cc45780ee855f007403d8d7304da03be03d8c4519f200746b983b316da0d3c0778bd5055e34f41b7870b055a4a8c65693f3061b272c3ed42af80f603bc83b801d1ae60ecc15792a3296e03944cb8dc906f60c74384903c855f01ec0779077188a32b41288dbb0d6216ec3538349207203541bd40ef80f633e45b68c45074600746b983b3286234f40778cad04a236ec2dd946a81df24e41c98dc880f701ec1d980ef055e51c4951827506620c4c5fb8c03055a1c2c1e38c35237e226c3ee830c86270c4c03d82af076603bc13a948728e20e0434e8ce71a56076c38584970bce4f04ab9903c8bcf339c3269241218e2e6433e8ded1b39125e0ed945324824c1481e4381862601ec15783b301de09d4a4394710cba1934864922d245e07b49149241219a1c2c65d437b8e064dac07e431380f60abc1d992a3066203bc13a948728e22e8c1bd889b0fba0c4a1bdccaf2a0e2f42189cba3078e1c2c1c0830d861a0afe09b8996855f01ec07782af06ca179a157c37b01de01ec323835f092e01ec077864706be0abc633870b2a0e1ac414482be855f01ec077864706be0dec18982af11ba32ea157c07b06f603bc323835f06260ecc3588289120a2e64a298ded055d0c4e35883128c8f01ec2f3c3b3200d125e5f38b7d11ba300a1c0cb97055a2e8a1bdc0ef00f609b61d9920c81df01ec1d9874501de0b0c1e7919704da0a1c95185ff0726265c4a183310b5e1c6409b834706f65624430437b95ba2e8c5e48bd12b120f1c8df85452c0a23f46f4889b056a129c32487dd0f6e1e0caad8bb70e724eec3dd86ea868f484493185de84db01ec07783cf232e1ac4144826d0626193432e90c886270a245be8b8b17460d1c5e4426d80f60a2435880ef079e465c15b94b706ae285c2b0813d0cba55bc8b1422f86ae0adcacd8657271e18c437840ef80f609b41d992a3066217fc1c989970b5e04dc07787190aca298cac48729078e1d8445087e1061a0ab46738cf51036334a077c26d0bfe15fc4cb839301ca01ec1d992a3093616b439f943109060c4c0a8831928b6097419280170bbe03f49169287006600dc09e856509d655bc11780ef1fd509b603d826d15e62fdc5f383cf05120f241bd8c03055a0cdcb0c8c3f0b8206c409b870b256109b603d83b304da0f3c358828907c20cc41c08c571976339c1a3c2510e16436c4f983470e310e0614484970bce1f5c06a83811936319c64291bf0e16192c2aa963c87030e8c12883c906920e042dd82ad1a55179e14487192b12436a24bcb0716522d6420fc251083d09b603d849b0b5a0ecc1e5943128b652dc35883e10662125c1368c57172e590467a426d8512584c482826c892f125c58c426d869e2e2c5e882510792508c2a288990fbe1b4c136866d1bd9125e56e8b0703b6490434f92c120710d1e06a87d6855f0abcaca8899113a272c4368cdd134e339a157ccbb1a4634ac1d180bb0cfa179a059c9cb113101ee00e807b02c202cc2d682af0c8e039446482b11a12357c3368983237e1a745d7889d10da56cc6a442af80f60584059801d19920d1c15742c9811a4732157c01d1992304c03d83a918ee09441e4869f0aea342415695ed092d01ee00e8b3700f634241e382c919920abc2ff8393132e16bc6b681371abe1c4c34e876511361edc8f195911acd0abe00e82c919920edc03d8d09078e304c63b82510d3e357c35886710752355415785ad0f820ac43369455034a54dc3b88757221a25bc7fd467198260ea434f825112221842164c01d00f6342459b8337055a0b2400e807b1a12304c63b89cb113257922f3c5bb0f8501ee00e8b37296e35b46af869d0ce20edc33b85ff0aee1dc42f387090a8a211c03d957c8cef19c400e8d5f0d3a52dc35885e68ce300746af869d296e35b459b8cc9069e1c242b6889b0f0622f46a44647803a357c358869d0fd918461d4947e86f70ecca5b9431187e0dec5be45e79ada2cdc3b88545108e15848b8434781ca0e4c2ff8997119235b42d78137028a04fc6848d5f0e26) (ReplayFast.packedGroup 6 0x244638490c290e72c9c439870b219923860f98a268c931a74324486190ea21844a181bb122206fc9a84861858621d411794b70efe23840dd8861122307cc0df8a2691ff1c2c39d48fd837e2952474c70b090d23760df870903e6121c54148cd837e296a454c1bf14a629348df8a5890eb0b0ca38822e90e72da43268ada909f19f442785c484bb468412e81bf23ae2a2a409cc0f0a6a3042387c53f10250b864cb8145027e232407283d5010e023417046c581ca03f4348c32509350f8e1db877105620f8c3ab461d8a92354212ec1bf1519037e12e80df08ae030405442bb8bae176415d42078106081c03645e5ad16276438786c50c3908b6867822d1de907962e1856105c645da0abc15703c90d66382848685c32834adc425f8aee15fc1ea8129137613c4022869105c2097a0f2c3592be1055e10293cf02ae0d640a8825d002e0794aea85e487ef03941ea8257076a2014063952307ed21a612b83b529a921862998845037e23a2422c4ad2b9d1bce04386f28f13021c00b45478a6a151c64146978a7e32a22f5c44d057108be0e0822f0bd61a5c3c48c59038208bc2f586970f12312ca838c550e1214fc628869d0b2a1d723efc7a7195d1e267bc87888f4307cca78875c8f130c1c62d942b113e208c2ca8c710fb631b234bc22f038217ac34b81bf14b91aee38682608d2f3de434b45eb845e07043c486bb079e465c0dd8b0916062b3c32692272ba21c1456285eb15f51e260dd8af88d7706ec57e4697837e297a2bad3a12a5509b62f195e6845f21cc35d9507045e16d434b826d07621e5c13a85950aea1a9c90e8845113a21b44c6853f23f62e522bacce9172632dc34f83750f2509b6a8387df0d4e21143d0921d113a46b435383c904a21df4405857519c209b43c448458b6a33dc4228cde90632fe466f944f19f91f7e1e48ce917e21df466c4697845e21cc35d83c92a0e20c41e785c310c2368c1d88797018e0f841988769257e47f4b5b86d307d24dd407e878101aa113434b8ce50a7e1f7a430c22f106221cc35d88610b6a541c90e889d235a21a42ca898d10ea14fc5fa4875879e170c05e80d5268e04fc0a2832502ce063407e4869a43a227c41185950fb63352430cce917e21a7c3c98251113222742ba91a1235a32dc8eb8a0519d609b45c946bb845e16d435d88e103762c4c58b8b15108b164443446bb879216d4439822f106221841d883cf07c2368c2e180c7108a4874353889f0ed24afc39f91fd2d6e0fa407e80d5179e1aec97389b9089a170492e486190ea2182440c59510d121d62da87d701aa21d490e86a7113a227c8d68881017a1aec2a98ae2910306ec58d487599d22fc434f881e90e708bc0e08ccb0b2a1e4c44f8823198a1f6c660486190c216c42ca81bb162a21a629f898c90c306ec58b484583762c52418c1bf106208bc0e08a6f2a0e032c2d885950a7e1e9caba4831845e1f0240cd5b72d791f060dd89da84c30d0ca0a422f838208bc1308f790f81203669c91fb17411fc629f96828f83170c3b883070d621f0438c87ed8d5a462c3f1c6a713091f0618387c08d5b1c2435647e18b2a1dda3e0c30f0a6616542da898d03e6340a2d6c793195e342a130c22f03823de42ca81bf15361e4c44f882304c200a43e0887c84c32a6c3c9889923420f242e18a4f0efa0aa45488a9d04c216b415847c18a7e16d42e246bb904620648cc85c48d1b0d14a1442618cda0f2454d9419152508be3e08595038208bc35d8261243a227c41185b30b861dc4423898884c316cc90e889f1046098447085c526b20b8cae9866d2a1109861e7921d113e208c35385b30b8609842e2868d05c6270c3e4c7d704a226ca346c5330dea574c09088450cda14143eb950926b109868fe868d04c25ada35dc22f0382165435d921d113e208c3e447db8b6623323e4c5b30b8a15444d647c38b66171235dc3cf075e170c4e6422f83821f0c0dd8b31076e170c1e78b5b232e1ac434f879315b22274326886d06ea1aec592866d296e08bcae9856126be458a3e3ccaf163d1f0e0e081bb1662170c1e7919715b22d743b48b5b1b4627c457647c18f8216cc2ca81bf243a227c41196930b891f060df81bb145d1bae19f86ea8f7714fc50747a197ea2fbc29f87090b221d723c4ccb513c62e423bec5b50d3e19f461b4121a69e048408493168eef14fc0f9430787a60adca59835b028e3b5c24183068e531c2418147038b622032378c533061f0c3c091830f0292021c0ce46eb8e1a24da344c6d30fbd19de29f887c806300c496546718e2632bc74f94fc8caf32bc542464985522d7201cc6fd007226822eac2ad078a36ac9b145078dc21ce443b88791062468428345678b52246a273c5d501de0c9212dc703054d08c678d8f31086e3c320bec385269500761c2810a80230104208400b803a0ee424d868d23fa05f4b5b89ed071a002c17383e08017007424d817d13da096412d838d0772031c34692030b5a4dbc35896b723fa00440b0937307d203f4070800b09ce007c118937512c25514b4a423186ba582c11f823106124934afe44e782c2159cab78fef02ea3c9a005c12f007e139c00587810b0206c20bec01d2882126a0bdc17b02fa0614758417b9fde05ec793430d861a191e74f95c28bcf030ca8945af87a21bf22ced21723f5125e001812a8747)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1df46df42ebaa0e33b4170899701ca232409b813f1a6203f415693af03460cc40fe42b1aa0e36bc2da898d0b8a328442488c9233e36fc8df8d3084df35446b294b10f220354639896d1ab5055e06981310b2a055c29f826f056230c464b89e51b610ac62d8898d0b8a2124425919f103a1204651426f8b6223242e288491096467c40e8caf1a4e120469941578a7e36642d88157131a32320abc5b111921f7c68f40d3826216540e080d30b6a055c158854904dd0b2ea28888684df541c13782cb0b8a212c3cf93d5186626345f242cb991e26346cd42b1aa0e042c11788c9197215240f941578b6a055c29a82b084df0b8407280fd0156171443193d282af129c29a85b5021608bc4cb88c9026e17144258671297a32dc2278cb481a709bc2da80d302160b2c17a815705d50bd6a5994b701aa354c63a896d1ab9055e08582cb05ea0ca46068c1102ae2f6a194c8e527aa1e748cf88ad0652340c3d28c7086531a9c47d42f59a9e3404605841f18dd0bae2da85c50652212c63782f517b5034e08582cb0f22354c6088d5d01764f54227879d0f461e7c40788171096034c25d85c4859708bc3c88cc684df0bac08582cb0a6a16c413783298b8a26344258d4f181a0bd63cf93d484df31bc5ed826f18e10bae08582cb0b62265c46481370ce23404681826f17f50b2e11788c9198a23a4658415787e225b2098c595038206fc0988157057a2a54164d5070a7e032a15ec1c1037e042c29a80cb296e541c3c88a7f149e29bc52f89cb11320dfa059ca850166195a157d5070196129c1e782af06be051c13a838506521c1415e8119071e121c55d42bd890e29ca157c4a7055e04641c78abb11d22a32157ca6d11d229ca0abc1c1037e04c40ab8a95157e541c0658a151565097634e875c82af11740988157021606fc0e082af037e541c065810b037e16c42e2884b23420af42538829098e1ba436d88f9119a1e7c9e980b7119e2b3408c84c5109220748cf94bd195e0974a5980d51576121c34e89a308a2100c388883c857b29f453d91d714950976424919f1096097445442af94de2a742da88f882af04c40ab83b304ea04c40ab82a9837e541c46e80ca82af07040df810b149e29bc54d85b50752055c43e94b70f2229fc3fb8a5e82af163c549413182ae0b2c09842999a761ad462141318b6a0a6409883cf05d60bd429982a906be051c16481a11dae021c15e858c855304c41179507055e508c44c91a105520fb46e042a9826208bc1f18a13055234d21f1d5070e1d0bd61e785c305ea0d661af816685eb541c2da822f0a620aba175c299026208bca8383cf05ea52cc1af814705d614cc16481a11dae021c15e850485d70f242da8359094e0baa1acc119071e1e9c1a3d21d284636f217ac5b507920bd429a87b10ec622648d08dad1a76272c62142f58b6a14c417a8d39188202cc36b42f58232129c1c78dbd11d234fa165d5070b6a0a64098822f076622bc90682cb055e508c34f85311132227438789cb10da47ec5cf42af987a36c469982af1b7d0b2e2a485b507920b2c175c7b113150b2e16587a7284632bc69642cba43a0b2c44c42b18b8a0b2c42542998262097c14c8ca5192e328ca838ca117c60a7634e91d72c92221a14cc25f026208bc08c95070b6a151c1178299045e129c1c7858f193d0a6647c8caa84bf04c4a8388af04be318c3bb8ca084bf152412f826711d21c4c3d08c9c84cf31a421387a084bf234c3d08ca882af04c40e0815683cb0ab419c882e82af16d41178157296652dc0a383d301aa07941e487e30ec6226444e889f235a208c12f82511b5602f414c82ab1ade35846b481f506b20cba12fc8130b8907966398c710b1e31d20abc5b5045e07940ab94b1295a03541de87e30ec6226444e889f04ce46b4411829d24e230220abc1e50b6a097c44c889f1046055c133429d939602f46854267981e272c682425f8b6a16b4a1186d683cb0e9462d8bdb18e631c463c88e5055a1a748df8899113a1e7c3bd886d27a6099c35e41578b8a49c4b51410b8b2a042a098c2e1132e03940a2813f064a03f2085c3470262042cb3e41318586042c11785c3068e03941c9813102ae159497387710cba45a40dd81c11672192c59641318586042c11785c3068e0e4c2da877103ca56440e081310b8a154c29f8b3483cb1c640f281c10d5904c6424884b233e4684098825f03761f1a12fcd71055235ba107cd4b1a8646fc67f413193f23052085c10b058608bc4cb813f028a17fc2bb82e107aa52b41a385c30262037c19282d1023a1dc414e825f041e170c2af8f7f034a3fca12fc145023a0b4409f85810aee15fc2b3840b032213c4242902505d6097a14ec771076e564415887570abe11ec0d182e7204904c61a38131041f0704161822f07aa52b43f84131858608bc08588c907aa17fc2bb85b501ca0d1c2e183e3041e0a7423781c102610a760e081f317f5083e0e081f31a1904c60f98d008237170c24d410b858608bc1ea94ad0236471c15b94b302620d6ca1f81470afe039ca7d811d041e0a6c14e810a82370d1c17a82c3045e0f54a56811b10f90bd6161822f07aa52b433b411b868e16c43ef81c11df9042e085819b25e6046c01a82f48897112c6574347858621d4117886112864de41c98997075e4a8c2e183470aca4b9c0dd871910e6) (ReplayFast.packedGroup 6 0x8bc1538b1b0b2a043c58a42a782360fdc0854039802613d416487450b861da417182c30236070417a82a701ca17fc4cb8f470afe00e41c3865f245a48bc37d8800854f0b242c98013060a0bac27a82a6860b0bac58442c99322165417a853f0b62004c2e28849109621348cf91a10f060b5c16483b107662bdc5b886490ad90b2665787090ada1a6c4df89972546177c18c8331165622f416442f58b2a004c4e9853f0e12097459842e38586170c34c82e30ac21b848ba42eb879257a2153cb03158a0a9a16dc1c116690b266578b2084df09bc8fb425f8292067200fc7e72961004e00c84930b6a006417596b10762004c2ca85c30592541c6d1920d08de1ac438c876905b61974070924d0c86046c06392bf1bda27b43358281049e007c9d08a9704be1e046898d150792113445142eb88ea004e00c84930025099e2d584ed12a613a2009c0130aa216d400c96b1076216541649507241a099c4eb85311a5a0cd45e542678aa207cc13340138aa216d42ca801903820b2400982eb07f231c42988d60802700642a882c90b6a004c2a885b50b2a0c140e0845105ea342c2988c5a85eb16d42ca85510b8a212440e919f296e52cc17a845501aa10642474475838216542da8c6d1a8626343f882a92cd511be1d883cf07c24d1c0a2813f031a1ea222acc712aea3572228c5910aa207ca225c39b2869107e389844a80e714e403944038b2e25921c8c3910ddd081e2cc941c83d713640f5414187360502071c0e3040d0fc62cd958e87db16e4a4b43e3937255ba1c7c0c310d10c1e4648306870b08bc62b437f858608ba1a3c4f513790ca639f8752860b16540e082eb0032124c63785b51aae508c44f88231a9e1f0c30e853f0552354a175c1c10b2a0bac6b185b30032124c63d8347131a227c4118d4d24e214f46b582a91ae10baeb5580188593124c11742bda46a14b2158d45b24810a6634d838728bd09be90d879284b736cc9218ce284a759b485e41cd8d0227ea0a7c14f239905061df887e81df050407740b3a59e04ca00cc0b300320f3c0e695070d5e267405140b3816600640e682a910f907562ac84ad0b82052429492e30c7a1cfc92e8455003e5ae448984752b4e0e0c6f641cd839a0f3c2e18359037e16543f080191506043c54541cd8b2a00640e081bf15262a6c087c53f1429034e19c870d1179014e0c881668033006405982a90b86014c06981c103aa073408782f4839b34846008c6507921df469c40d380a6006405985b10b2a096c06994b30906051c182810f01ba03bc0e88017010e17b40ce83310a661714424884d233e1e0c38493ff0e761dd43288b8281a716542d881cd0e1214fc129898d01a62794696425398c2097463441cd9a4a1c2429f825d1a39043ea598483028e0d7c06e80ef0f1217b2029c01901660aa43f085950b6a0f1c0e0825b045e0ab4137829906721c2ca158a9703fa226444d889d113e04dc3cf87dd0f0a208c9a3830b01aa014c0878be512da30ca087c1cd074a02ec12982510356043c64c88090fb64a7c41d429998521ad4647426f98221ad463a425b8b860752101c13703fb0ce415681fc83ab265c09f814505c21b1200cc0b30216037c11781ed03aa0aa400c88d90be2080c69440198166042c0f681d501be0064117415782ae55d20f6c5a9238e52cc2418147060a160406e84e701de096c00b81d1010e58820eac10b0166037c11781d503da09bc15485b505310aa62ac82a884df02cc08580df045e07540f684f50e3216c42e1876903821ac415e93c705b60ac44408d2e83db31ac64f85952856227c41187db19110756137810b0166037c11785c30d6207040f685b507920754a8383b30f6248344568899113a21b440689cb066a2dea0eac77103aa0af20f6c1c1021602cc06f86b1045e170c27a8719057a0ecc343920d05b607b4158859505d634b46028ba50e121a9c16442eb8b6222ea164c1db20b50ac62d88caf113216544e582b1066a2dfa158ccaf1132272c389869f211207dc5bc853f05610af638c87710fd90ac62d886a10fd5075639f85a903a90abe1c2953e84df042c05980df045e170c35881c104de0abca8383b30f622f94343920d171207b448242af8e7e16a463a877103a909be059810b01be07042e184f50e3209bc1d98687241a07b42ca82af18c231a421382a6855f042c05980df045e16542d884f50e2632bc44f882311a20abc34b8be9171a076c82942af8a7e1e82153c53f04b909be27a87190d621dc46388c790e1252820eac5c1295a05242ac84ad0a524b7492e83830c7a075206fc5a90bfe265c07282e101be09bc2c08145027e0b440c58325081601147a482a6855312b4492426f8bfe265c06f857f028a04fc2b34203a43a055e47388988263261c353869d14d500762bf801c81a726345fe40b38262034c085815711fa06fc0e08aad14ea2a54a8380cb0406299405994b301aa25b4559420382ae04c406988fd037e080c0e08a952a0e032c32b85b5028e17bc5208aad0b2a2afc164884e8407034c0ab81bf0b6a070454a8595113e208c16485c482af034c0df81310b2a055c15e810b040622bc1574203826216540698157057a0aa20abc2bd038206fc0858a4f14de2a442da820327a9034e09885950216034c0e0815704de541c6d08c3b056214cc1758ca10792)) (q (ReplayFast.packedGroup 6 0x1c2c325963e838f004c6ba883f18f6055c2998d4d0b721c24aba889b113a358c3db8785038d055e6a681571ae215040ab837e870b16dc3b2889b113a1edc3c282c90a050dfe6bb8d630d3a35c43b5870922e247d48bb4157802635d42de8d4d070a35ac3b585d306fe152c0ab437f9a9a0e146b5854b002635d43b585bd0ba60dfc6a64385802624f46ba4157802635d42d285a3082a4ea48288281002635d42d28d59182e055c05d8f7686ff004c6ba85cf0b4635ac2d28d5907fe44aa1a5c38326e10c0e00981bd1a110b6e00996428563004c0398d6d00260b6c684800b19920f1c15842db8026002c66488c918ee0f24158c0132bd235d2153d21d2322112a131c83f191508be76c924d261a59940ce41edaac246ac6578c60821f168405d944f0d02113c4478891102e1e1c23693e9035501ce009807303da043c0058cf51b960d2c8fb888711261f643fa899f194e23244cb8d37021658aa087c1ed185a20fc03982630696210c11785330aba043c29782b10fe6192c3c1873d0e761c2c698422f985a20fc131834b1086177435887b1249a0a9c11782d684c7210c1cd41ed84ee01cc4c880130016098c67d83c327fe37f413588a119de33743fa81ed01be57dc4cf838484ef26446168719107e177413b924d05b509de0398277185a1c6441f85dd0aba49341814277985a0e744bb8cbc837f1c6440d407384ee01cc0df8013078626441bf8dcb185a20fc69d829519550dfe1e185a1089106fe009827700e61dac0df8bf7092628cc1c241bf84ee01cc1e181bf185a20fc1bf41bf8ed60f0c2dc83eb093254140df43eb87864ffc44c91a11bfa4f8c24c950519b501ce13b8073052e004c4c88dcb187e47dc443919f0926229c6534297802633e2039c27700e61dac67e8cf71bfa5414678407384ee01cc1e18c492bd23102039c76b185a124ca828719021e1a6438485b9231a01cc3708dc684ef09dc009829700160fac2ae83f3078617746168493249a1c64181837f86fe32e2181c3c30e124ffc44d88a10f061fd4181881b1d6a0fbc62643f38026002c1f5855d19ee1c246748cf70bba30b49268719103633521f5c01300160f0c2ee8c2d0926493438c82db073732e467b837f852a315216dc6b107861c249ff889b0f6e1e0c16d83030d3a456420c8cb3052a3132181cccf196e0b8e19f88bc85b733a46788cd50e9232f214bc013001630b424982db1322043c158810f0b4e1ec414b410f873634e46548dbf021e1f4216dc0130926002c2d3855d0d6217749268c2d069626443d882a705620a5e14b82d7878634a414a8c98852f192c1a583c3073646ac44c889d10da0fcc35c8c650cda0ab414b42b18786345414a8c82854f1c641818d8f22de4564885843d06d60a660468f3a84ef0a645fc8bf500260f0c9ff889d0f0a002c5f8869d04ee12645f7427797e209dc5f642998026002c41f8c2d13220f0c6208c01052a2f92137c25d12fa43f4881872b23010976369885121fa459c3989104845f46ac45087f50be5080e2a5946683fb004c53c834b153107ce009964a8383350c63686251a8106fe6758ce1292633ca0ddc5bf0b11055e6bb8c170cfa356208dd5830e95043e19c96028217004cac440e98cf619e460540398d3e1a9c6de40298026591c54c40199abe004e0e08039005203a400981bb021e0e4c5ab80190b2a13145b48af123ae224441192e70f8503a601c8029002606ec087839305b500e601c8029002600640dd80e904ba046ca5b846e81d3004c0dd822f00322bf413783f8807306ec0878029802600640dd81bf007203a401494b70216289c2f887c08073004c0dd81bf0b2a14fc4708039002659f40df81bb09ea0f3c00c89430f8247dc26c888706620d348cf92a313ba0a642b64039802606ec0df8a23045e00640ab85f1126203a200cc013003206ec0f982a7132e17fc1c9810f026e15dc16d8b6b16d2131c0fe84c5076600e457895ff0cba0ac456d41f3802600640dd810f03e60974a5b820307662daa12ec11b0376097416b8b2a84bb06ec087896904ba0b5e0dd810f045e50ac0fe8899026e114458289cb15e109762da8afb15ca1f245934203821e52dca188b0516d21ec456d859d0901046e0dd810f06fe046c2ca85c3018e0ec46d192bf050609641018b050e062d5c973898c84070ec44b0960b061107ce0dd80130032043c1bf811b0b862cec57e877105b60f2416b83eb296e22641718b1e803306ec0df8a37145e1a74b3e83cf037606fc2ca87bb019600a4a5b85c10216080c5134013803211d42478871003206fc0098029019616540f98777151507ce0df8013003200a406585950e1214fc12e81f31505123e00981bf15262a6c34e84e688eb06fc00980190052032c2ca848f08ea1eea273c1bf0026006401480cb0b2a1eea26cc74501464d4443d42038362080c3e044878fc6121a153c2a706fd13164cb85ff0b061312263c013021e2c5a262c8b70f5900e6009803907262c9a25dc0c70d8d123e2ca87bb12f629aa243cc790d3a31c2240d21d16ae52dc4b844758d4e261a237cb6916ae2bc44058b0488ab0dbc04c4451879e4eda1fcc1bb13a50fde7b881a51fc506b69268ed900ca06b219ac2d1035d0c1627b87e485eb4c3492682eb80ca03f2171cafd161e596457342c98ae61232087c0130072) (q (ReplayFast.packedGroup 6 0x27148b980d5107e327c00f8cab296e31ac4f484991929007e14c807b138a5b0409b883f003e0a6403d81152d810a6603d89c50b7245cc06a883f192e32941d6869d09322654646407b80020a6403d883f078606e45828b0306fe2bfa14cc83f18da01ec63a8709093231bc63880cd8d3a208490a407b800201ec0f694b7107e0a64639855718da1554066429980020a5e0dc81ec80f7000403d81ed8932002203dc1b900f616fc1e981b1296e20fc63a8c71022b04dc05cc70907da3a7c90a407b907e16fc62d807b035e035463889e9093231ba03dc83f00f6239405c40d9868a036205cc83f093231bc0ab93e3110e467c8d58c7080f701ec41f800115fa0edc2a780b90ba2033641f8c5b0e161ac4243916f18da0e743259162817320fc2d3800115fa126445c875718de31c433686d3089e31b41ff8297080501ee000883f097204bc57e8c5b189601ec63a8115066e0db42a7870b1fa2146c7ec40018932000441f82630172323ca8394b1019a31ba05cc69d107e30b462f80b92b86226c3db874918f9000605c8c2d107e165c0008c610b76113c0f68c65094e0a644728858853330b463296c1138a04dc0d38c6a83db541ca5888e501aa22d2000c83f0172000414c8c7103da32642ad830f18a20ccc1568c7f0c960c4a0f6c83f000202e414c8c71078e30b438981ed11361e0c1718c7e85335b04a8389c5026e326400fc1a7193d00061e38001003e1f9c8b94001889e16ec34e83c70172165c95a80d52962133c05c883f0002320a00fc69d078e02e441f8299003e31d214cc44f0b76165c26740b9907e02e414c8c97107e02e414c8c2d18c60f1c1bf8ca12962126406a92b519190a662ee8c2d107e1574154924d0e320a646308c65084e206a14cc64b0d62073c64c870b0a82459c32e808d0baa22f40698331239231420e7c64b0e161a748ac916f22fa10f414c865c81731774616883f18ba32041e3870b0aba0aa424c8719190631f4358924d0e8231fc8ac85b927fe167c8b7844f060a2262057cc6d0dd63172000c39f07fe113c2cf87f91022119ca0b80b9015e19bc33a91ab0d3a16ec44c889d0fca073c3c284a90956123420d841d000118162ad830e819b035441f85bf0786098caee869d113222743e987850c0a325439f85a718fa26ac5e78c8f089a52dc2c58c5f095a06e464680090ab60c3c0668c4e8c0b098caee889d0f0a1a7406a883f0c0a323c4d58c7c8c0b52dc41f8c5f037200242ad82a9061e32346e88c4e8a0f16e438485450a0d17569eb8cae8b331b7c2cc955681b31c2c1e386df0d1a45b406c88768b633a7c1f6437f8e120dfa1a4c6e10dbe2fca10bd5690692085a166c5a1059911962a284648997175cae043f98cf619e45ef43eb87f63ea46f243d98e323c02181c4e90cbe24e42ce41fd8cee0fac2d883d9296e164423a85890e120dfc2c04029805207f419f83030cbd07f638e802907f206f40fe43f980520fe41a88535056e0cc4a5994fb2a9a03540fa86570f2a13b21fcc1bd00510fce384881a87d705841a983eb0eb217c21f5c1610cee19c41988353069e164c15b800b02ae52dc00c85b507d6221c8e593e10da64fe42b9867b0b510fae384919f242a16a21e2c00b0ee50c860de8546858311bc2e185ab0bde1bac2f6407d8b421082027c1c5002e0a042fe8044804b10f4012821f00fa1814190804f0f1e1e3492c86b303be4eec2ea92ee852f132c40a403b852e00ec67e82c1138a332a160c29703722c6c6168cbd077e0b0467b87912962316406a81bd0dae29ea160c1b916360f5c27a807307e500ee01d8b1b052e0b0453d81b90d890b0601d81b7163500ee1e28a7b07f20a5c1d6803b19e2541cb6082c119ed00ee14b803b2a090f161f58ccb052e30b465e883f18b20f1403994b101aa1b5e67484990d4e4e0466f46c584ca332a009c01326dd0a2600982888017004c00540098026002235ec01313c104f6009813c8d6b004c83b46a18026371234bc013188d19de00995368ce3004ca99466b80262bca32fc0131511195e0098a688c93004c58346258026284230ec013159117ce0098dce8be3004c54c45ef8026345a2f6c0131b0d17160098abc8b87004c6c645b5802635b22d9c0131b9116c60098b368b5b004c6ba45ab802635222d4c0131ae516760098a788b2b004c58c4593802633222c8c01316cd163e0098b288b13004c5b6458380262dba2c0c013168915ce0098c128acf004c622456180262b722acc01317a1154e0098b968aa3004c5be454980262e8a2a3c013175d14fe0098bd68a7b004c5ea453580262912298c013177514be0098dba89ef004c5e444ed80262ada274c0131469139e0098aca89b3004c65644c7802636a2247c0131b8512060098d3c88eb004c5ac446f80263652236c0131b2511460098d808897004c55344498026334a20ac01319090fbe0098c1e80770fbc53d803b2a0e0fe60de8cca8077004c67c8c2d197a15742df86af07e6332c1e791730e321c24ac28caf113246840098cf90ece33f49f0866d14f633a41a38cdf1062189401d8c5887e706f453d43ef802633e4154826500e6332a1f5c01304ca33e21cec95f24690e6eb3791c486ff1a7420c85410709071e00981b90011055e0098d7502ae071c6b8855b167652dc6868345107e31ec2998d4d1aee) (ReplayFast.packedGroup 6 0xc34ae18d451132226c44e87dd0f0a180c660849902f6006c42a8d43000216fc6a0844f27ce167c30887e501aa302425280cd2ba60ca442340ab82b2054c0bd801b1a8633fc09b80010532350414e889904c6215405581c5181219f41d49454853b565467f42638b7605ec000869f0792006c44c889b113a21543ee878527ce0354962838d0c221c2c1bd8c0914022e9c8f88cc0804305ec00d825b0292351c000869f026e20fc3588ed91a861c6405c8d450aba1264010425b84b605ec2df81af01aa06c41e983bd0002098c95a95dd0b7622848d887f506f20f6c14c833f1a1d0a6624c817a84c70a54688425b82f616fc0d780d503620ef400d8d43256a501a119d2b51a810866a5b883f0bba52c40a4830f124a037410c84b5002e1bcc12f81a1007e0dac4ea9395073a14b2107c17b185a0a5a0bdc17b082a083c1f784930b0213140dc85aa841f05ec20a800b08de083c2f7888b0b860a74228420f801611bc22881e98596475a0bdc00b08de05ec228921d113246848eb89df07dd05ee005876f0d3e0a1cb0641078cba1dcc86740cda58a0ef41e984990002006c083921d1132468406641078002041c14a8d0e820f000448382951a3503366a693e31a81013e1e082948043351c1078d431a8216dc38488990b3e113c8ac830522dd007e325883f0e8230b4358801f29621c6486d872721ba174485f401f8c9620fc3a085dd185a1ac406e90dd01ee17447ac90bf034a1cb43938fc521b2436c0e8811d2be5006e0009173079e271406a801b232e013c325801f2a0e1e5c010401f907e013c325801f079e006c8cb89c52d8203342d781070d321ac43a086f902f5041eb60917301c2007c066815f020e013c32583cf0036465c06e80d5138a00042df85a3008e008455283b1093223da066c83f0d62013c32583cf0036465c4e28001019a1be434c812f0d3e05ee1198ff6809f0f3c00d919722e6037407096c103d2541c0a9830901120334097817b03c6013a0bdc1e92a0e0f3c00d9197019a04bc8b980dd0612022441f86b100020f2434f801f01aa2714b60825b0e0a146c3af84991136227400482990f0646b40bd8737017a0d2461c40cd808e033212dc69f0d32436c3858263017a207c86c87cb0ad216ec2fc91a104b5098e5728bff17d6301c1a7856a83d320fc358800107921a7c00f801b22e603544e2871904c607a486d4263907e1ac41e7919722e6037407096c11b460ec43cb83e10b5e0c54aa1826301ea090c7c181a51fe9098e19885af008e20fc35885bf0932002422d8de9154a168c2e688b1074507a61e487090e16235c0f488891a75007e00d9431076252dc1e7919722e603544e28001003e00861e48021243a22748d680bd183a308caf48bec804336146bf95e9199d007e00089c5079e006c8cb85bf238e50c41d8835d01321a7ca5b81ad107e1ac48b980dd05fa022406a83c9003e00847779095103e05fc24f4021986630e4af48bf0803f0f2400f921d256a22748d680bd093230a200dd17301ba27141e796c1000220fc2df801b035a00848e382fd04c60c4c34f82e28627192c3268bbf079257a44a18b8e85c720fcb60917300360f3c0d680210b7e471c06e82fd04c61ac432e80f91e6207b40bf9101063a0b8a131c6b10cba1ec4199914f04c60c4c79884f312861a0c7fa81111729098e32e8262862705d40bf8ff52202010401f8319225e41548418439043e2ee2131c68315b5008600d883f0d6219748b980dd01c25b041e780010e3200841e884dd012a1a7c18983331fea3cc48be817504c62b1a199c64b0c9a2ee2189c65d0e120b8c79d8ff90c9619340ba8ad485c71c248be4021803645cc070883f04220f3c0d686b101ba0354b60800101da04fc16886f30042126438c865d0d3e0f241718683256a2f041bf833285c707a4844915922fa3cec316864b0c9a4a4a0f4c709118101ee28b8454803720fc1e794b7106e45cc06e83092a0e19744e296c10b7e126407b80f905c6173c2e88047019a0c4c00d83e104de0ebc34c401b808e0c4c00486b10cba03541ef836f00f6116c2c584b30a3e190c00d81e920420ccc2aa85e520a25592199cbb3173a27a45da407b8d6217642f0840d05f217943a0807b03ce24ea03dc6952aca153c6bc807b18350c4e29088ab0b150b8ea5b950726b64cec04c429987924ad490e8899113a46848d680bd184e4fac617426395b62c9c1ba921c822b4144497407b8cfa434200fc4190932174400485432289000603d801f008e0004066c5a322e6037407085bf296e12b424c858b08b6188c2f485e10e2e1ff2000c49900f60f3c0d68115138a45cc06a8001107e0024066829904c6326463f870927c615143258887111a467c3c18caf0e6a318437089c085330a6464787b127c6113c2dd940a85331ac42a285b7053231f43a08679075a466c2b6429988321a742e89144822b007c03d89c5107e12649e18da30d2a0454066cc9f191232ac38480cd192904561fc90d6803f0c4c41f807b22e6035408a84990002002414c82e3003e1a742dd83b7296e0ccc62f43b7991e0cce4c993ea862720fc03d917301aa045424c800100120a641718c63003e52dc65042e385c627a464642e38b7648ea14cc0010932002408a883f192e007c2a793eb0dbe326444694b70f061a34630411580f6)))) (q (q (ReplayFast.packedGroup 6 0x4ee0e3811d840600ec1118d57041e0474118830f1b4e04ec02a42318446083c6ab84c70ab6157402a8da68447080c7bc803a841f03040de8d568407080c10782030446131c2ad83d70431088e10183d7058601cc101820f837a0302101cd572a0e131c6ab8203185a3492101cda7055a0ce4101420d84ca0302101c4c71b065b0209dcd57027606f406081bf855201ca09dcd251aae131c2ae81bd018217741878d7b249a367c0df8da6823b30b426340558406083461680551a660cfc4b1405584060834616883f07ae13d413b80550d6213d438c8c870f6a34641cf87090ff60cfc5de836722150156101820d07860f5c27a827700aa04dc2d893fe80ab0f0c2df85dd12ce06bc1c5838301ba047402a85b7083214e4253890080ab0e7c2cd87fb00aa2f2c369836705e501561e193ff11361edc1f685390b72129c384850300aa1e0c44c8829112a519c2618735067e0d4409d8621086e1e62106c2970407002c2478dfd0be506fe38681be81b7002c2f940c181b618740608acd138a2a6c1cf82372375036e30e80c1159a036c4e28a9a81b7032c1118791296e2a2c1df861d0ab652c406a870b0c3a16fc0608acd14d608dc1068abf157204c42dd80db179e29642278ab123fa012c3698202841b18740608acd0b4e1cfc2df820f04622a6c0dc8a3704b6032c256820d029252c42c58529014a4bea12dc61d01822b341078231153608dc8dd861d01822b341078231073e2a6a11bc61d067e0d4c5458c2d146d08ce8dd80ca846316fc475420f8c3a157451b80c1159a271493d420d8f22088a060c20d01822a6c30e8231157e13fc443919f046628dc616820f151508ce060927a84631874a828223837228da106c0c10e8a1daa072d4b701950306072803b0dc2030451b834f02221684106941115150836072803b0dc2030451b834f296e032c2a2946881cb039455f80c1146e1874b6081371286153c06c8a8a81cb18744a18a8b01ca08349e180ca841b18741d685a101ca032c10691a50da61d2c443919f041f4f6c55c420d8c3a039406584ad078e168c1d6917301aa0f3c2df87cf025213743bf80a5157204c4358858b051616ec9ed8bcf1be62ac4230919a81cb030451b861d068a0f1c17d83af075a1684b60917300c213d408d96051bd2057c36982ab02020bcc1b187ae81830f3c060920b0075030630e8c2d1516541c06583ad0b421b8408d4053869e141a00fc053079e002c00e80c101ca0e4c4cb819107a2007c02d80950ed2059c1f382371105007e02983cf01820e4c0d680e50016007401080fd093611f43b4801e8323265c07283cf00161da40b386a307cd031600587688183002c3b4823280a7002c3b7823300161dbc1ea80e5018248b491780c504ae0a7c1529221003a008402996b70935014e106926500a50316060801d00160314916923f0ede083c33d90d68183007401085df09364884402800b0ede03048ad80c50ede083c33d8190841f15cc0dc866a83234f848c3888f08f621b489d84370d71030634e80c082171da428b40c58b5a06e42c140c1803206e423a40539dea42e421f90ce803f1594b5f401d803e002c027801d060e014c34d86b109260b844cb9471028a04fc0c8876f0246484431d82230a7e477c2a84053803a007c0058f79018a0b8414480c0803b013c00f800b00a60b84043818f032a066414486b101820f3c9a383e1036200742824053803e014c06286b10f220ac2062c01f02160a241ea80e5132e52ec07e82d1018a126a085c01f001603063b790dc80a7007c24d801f009e002c02980c501820b44085934680a7007c027800b01fa014c085c5052a0e0f3c3b4855f055e0f9a029c021003e03f407286b10512541c1e781ad009e014c205855e80a70f3c00580530362252c08592af09964afc6d1410b8462042c21f8439225d042e8a784452231013e010801f0016013ca838791029252c4492876f05121ac407080dd096a45c437980171e7a24a4221913a809f007c085800b0ed2013a091c0e50d223d22027d3c72c6a02646eb813d009d042e00f82b1003e002c3b78021060e042c107825b034647240d081010246051476c82d10a0a0c94b5f92e9264e15d212dc00b0ede0b84119c2892c19083e00f849a82170d9c09e8719009f042c32e9184803f083c2ad8c2d009e000441f801f0d3e08cc16b92252ac108ceaee9217231d083e010801b0002007c34f883f0d6242fc2ee80ab249a20fc35890c90cba0234859843d1ddd073e88c843d1e1905ee0bd90291dd105ee38f8443087a4272066d52f019a42b422390ae819b10f421f90ba809f006c05584990bba30b400d8001107e00843f186b1003e4934027855d0e321ab48be91590cba499c046913908723cea055c55b0431013e41f86b1003600043f18c2d0bba49340108719009e3574384854122dd013e38c83f30e32073c683402182f6000401080ab009e06e4107404f819a02ac0bd800100420f0412d8137003601cc0278d1527fe1c242dc839f113646ec3fd87b706622e74a23808d2906344a027c17b0042013c000420f8782083a066c0ab02f6000401083c104b60524066820f852a2c82066c1b9004102ae107802182f6006c00083c900420f4c9628d4301aa0a64119402182f6000400d869f04b633fc0108b2d1a8616ec0558d472a3a) (ReplayFast.packedGroup 6 0x251405741198232034c19d83a110d5048e0dc8b46823306f455540af84360f5c2df85ff185a17740698719042202bc0fb93ef20dd02be6448c81015e320a08bc02107ae02ac10741119a960084547410da49a0034007896a8207378400440e587f605ac1f540e1889204642f640d381a6008468c40d38bde2a040698cff0b7e5b0409b81b71642541c68a89c51a360eb424e804b0aba085468940db8aae012a069c1bd1501029e05380b7ac8e00a2053c00b13bd00a605380630be20e7c01485f1296e08ca053c65f016e018c2f8839f00521af405394370e3a22843fa88ed0ee2195c88887910e3102de069806301b614d42f8865f073e02dc06040db81a6197c03185f10d7a029ca1b871d11420d9c3fa81410b39034e069835b0b3a018c2f894b71322032a069c62900c70f3c069865f00c60d64274406381a6197c00980630b8a250c2ce80db09da1a74072856d1132226c8d0878323ee119427386d307661b8a06dc0db0cae034c32f89430b3a0d3c009876901c213b490a889b0f0652dc06585450e7619340b2853481c30ecc3828709233a258406540db81a6197c4a1859d069e029c009942311361e0ca5b80cb0e1222f4225406381a6197c053801300c6226443c94230cae036c4a1859c81b7153c1a786e511aa1ce4463853480c7044c2cd8161105246849f584e700c6167450480e480c71cfc2cd84b9079e1d1c1ab80db0da6479c065957b067a018c14d932c81b70d5c15b83b30e7e0f3c4e395d705e25764939812d0982136c31f80db06921c5413885e9040a4fe408140dbaaf60c7c11340d3814e004c38583c70ec2226c3c180d30196541c2748345117e112a069c0a7078e1c2c3b0889b0f061f7417d801309ea1c6406d8f790b3a034c22540db89ea0f1c38582fb09d20c0c1a286bf2ab6247c09c83af064e37a415581f50da614d4322836304964064a7b82f2816f17c419d8deb09d902d637a9678815b0e941cf8592814f16ec276407d814e0e5a02ac5c101c25562009c01300aa4aec0604055854e1204009858900aa0cdc15680db02224fea02ac0130b120e8c01d80550182002c4e84055a576004e00996470181004e1538481002600ec15680b709b2004c03e803a8027004c00580ad054e12041b383650ee614f402a951b09b101561538481015a0d942d483bf01b60eb40058331002601541b383db0fde467c2d091d910be1b7436a853d0ee6189414384930ace19cc09e865d22fe421c0fc885710ca4f6c35440558d621e443588013001602b415385b3016a0d9c1b2853d0b521dcc02a85ff132e124c17092110afe15dc47981eb07e902d62d986b1015a037c2d4836909260a9c240803b03ca123c06d86e1074e0ab4358800b015a0cc435a80b50599037e1eb8072816f02b419882a709021e442d982bf022d004e0fa80ad06620a9c24080130b6602dc15f841e816f004c2d982a70902036c05680b70b520e84162853d06ce0ac2009c00b0f2202dc3b784d9015a0a9c240870b00fa00ec1b39329281a004c8c5407d81b60a9c03e8480816f002c05682a706ca0da43b4853d2a32084c412822c815b02b4060842305b502b609180db00160a5c2d982a7090232bc44c91a1015a1364a38933f007636b49f0848f016b037c34b40ad824602b42b383cf242502b61538481052e16cc657889d235a22648d0879f0246036c2dc83c70c4a09441d580b50b424f848e5877b139619fc33986d305560ad4159803b075e0bcc08681270356123c05680b7094e07ec4db828f0522122435284528247048c005876f0d62051600990dc8247002c14b85b3054e12042d4876f132e14bc0a2813f1db20a2409184190a7a0cec87b4297852e1e4426c42c7801651d214bd507077a0a1c14b800b058d0ef61438012854f0ef416383cb054e059a1dec2a7077a0f2c0b343bd8b5206e42c483070b520edea5b8072858f0b6c06042a7858e0a9c2c483a3837216a2153c2c70b520d6c1b0803b2c8e14f406088c90a5e0a9c26c42c786be16241ab803b066206dc060819101b652dc26c86e1058e16ca0b2c35d01320594a18431f85360c7a1cec3d32a1e06c40a8884086ff471c3ac437b94c210ba199c33300110de612981831e990dd6924924a8693176cb684333825e378a192c5a700150646192849903210c9641f849a86270c4c1928b81178d0c9633d867916ed0c4e08e8b7f0d022f62182c2c311b50bf6313932485c705d40b48fac85af3acc0b18ec0859735f433e8c228587194c02091a4855f3dc48a18463222506160c28fdb1fca11047f14185830a3fac21a8fde830b10ec0c242a5881a414449f429f9eea3da421b8f70853b2aac54080d9154505ce0b9817702f2439c87c843721e105ce0b98fe31fd6061621b8fdc82e7060c7e7843b1fa505c62e5851482df05c480e90f102de3c520b8c173202e05c477c417382e6061475d42998e1617ba0f3c3b50bce079c212827c852f1dbcb0642958d3a1a7c5c34289804211b213bc4351e35098e1a988f084b70bdc15b83708443088476d425989be4c7211bc021168d08c61b882ee844305e40c08ea91d5e088475342238c2e196a107c0551b1d0836282932e8407507c20791c31bd902a612c80bf0152116430a41c78102021c07d80f90dda1bca09dc54f01b1047609d8d57098e083408e81b70011)) (q (ReplayFast.packedGroup 6 0x3b6426b819c8463161497c851f065d089e00583b904460b9c13f8281071a03dc962417582ea05e479342238afe081c005832504271d442e94211837231e2107c6b1090e1ab48b7420b88ee116c05280fc840f0c9400584990b8e1cfc103838d13520e0416c8a47252a06c2103c3250772002c2e888b90d0a1264a6f85c703f61cfc103855b118a083c06180f708ee09e40e2885b0b16291c0b896c500da22cc360831704160b7c118420f864a0ee400585d111721a142e384990e7e09f407e82e71166198c2c542078042081c13e82f523a6199a103c0f708ee06bc2c5820585b2291c94a41fb938a002a0fcc0fb07d209f20fbc007001e02520f8c64b004107ae0979697070247c20f2c32507721cfc00a84b1073107860f083768387002c3b38098816b04a405a41c19dde05d47e241a7a536088c208418b801602da054c3250b4e02da03fc585096a255400b4027806a017c649930d262a16f42e88027076a0784049809509324df400b81c70e8602a42c2828311be1d441374027885e175c01a81f1047a178c98685bd00be4c54649802700fe062c2eb85e30e0209ba03fc5a3095a247403f84ea804f009c92d93a108e249720c5c3b9006a07c40c587510dfe0a0c48e880702021d0a0c5c23d04dd059e120865c8107022404180f901f626ba09fc4190041048e1ea924906ea298c17c958c82331c240654117837a1ab2070c0e106aa0d441a18b1e81c3098c76340db9216243a06cc7fd0d920b0a03cc0790041034e41f801f0025033e2f28020815f142c2b7850880c7029412a404b8aaa008605780210b56012c03184e10b7e1574070404b804202bc0258d4d075a036c6a38d450b3616ac36f80d92396034c4468c2d10560fc4596404b822e008405780db1a8e16ac2df8d4500c62a3c08c80d30e261c6429c8123181202c47be804b019d048e01080af024631b449685ab0232034c1e385a701b6351c2dc85bf1a8a166c0f28cc10bd6228a091c021015e16ac6a583b901b6351c08c80d30e260f1c2d381170b7216fc6a2859b0d3e133c02587191a820a9429c93d108be44a208cc021015e018c2d58c2d09c1045e01080af1a9614cc01080af01b6351c2dc85ab0b7e35142cd8117185a034c35683c7195e0794451889911362274660844d23421edc3c191ad27d60fb41308d4d026e2e9c2d381b1265e0d9c15c83d501aa31b434f80bd0526302417f868927f1045e06d856282230f1c0c540db804202bc2d585bf00c62a3c270855b0f22012c0e040d98dbe046a031c0ed015e0444010c0630232271406c81b71556008405196c1026e045c0f580db110e467c657894301a5036e06c81b70042271405180c10e12036c43b919f242a2a8206dc9c501b206dc55593e10cda472c36996c1026e0084051811703d61c242a285bf079e4f8c8eb8a9f14a2012c0919197138e28fc13080d281b300844e280a30b7e0f3c08b80091692012c5a3853301b221dc44391f723964f848eb8b110da619b45748123232e271c56a86bb01a5036608b8b3f233e045c4e28b470042196405140218042045c2c081b70896002c23785a107261054a5b8451079e17040d8813701a60a6421093db0892226c8cb87dd139e14c2010c3cf0b8206c409b87d701aa52dc0698117138a04fc2d2804b01b6011c2998515089a008406c8b4714062cfa06cc1b7053900861e785c1036204dca5b80d3022e008411b8d8901b2365a09fc119093904f6b378140823300841324117aa0e045cb1a811901a60ab419c8063138a5b046c182048233018c08b83cf138a5b04a8283e5040a04dc66881a719ad018eb23828900c5045e08b87670016128c08c80d3022e1d9ca8385c3195e226c3ee8899105216e438c83cf03ee0f1c1d48299076604fc224840506720ab4a3589cb0bda0c2c12784150d0e07d41509487155204f4866413f822e1d9c1e7836502cd045e08b846f1b2e0084a4e4117aa0e081408c80d3075a16840fc83c727fe57a408d81fb113246849f08117027e33549f181c31999045e61081c3022d04fe1b283af0da65b0409f83cf046a45cc2df9507008e1e5ca9e865d05a2210412e80a5072e17342ae82b8840b028c0108d8e83f74ffc13588992342475c0e18d7a83f3541c08c80d3002607dcb1b85c283ef029c1f74119985a22bc3b440db8b7a036a08bc2cb0cf219ec60c40af815e16fc08c811703ee156c07041f7815e046461680d3022e0cfc1cf83d7237621f208bc0af02320e7c1eb80210156045c0398d8f0aba049c3fd944917790386025849c815f07dc07083d7015e034c18383b6815f002c05741eb9456014c53840af815e07ac0fbc1bd089507ae05783d709c20e7c0de8aab03d6251455141eba77e221c8cf81ea815f07dc05780e183721602057c46f067e02bc22481bf0bda038410341bf87ae06fa057c3d70eda1c2c19f82fb03f20aa4057871905a614c20fcc46f07ae17b416086f10b3107de0dc83d703da251408b41eba7b62a820c5c3450e161a34a3388790ad2567a0a0c18b230605048c6418b83161c84396917683174614391916882831c9c8ba41238b4a5b041e783bb031609643639525090902be0578d910742170c1eb887d07860d4441f8c8307b61fbc8cf921d1afd02be1a880af08de0e848dd40af815e04668e88021024502be1eb8c2d0232) (q (ReplayFast.packedGroup 6 0x46ea077c03106be0d6c0778547296e037a077c031296e041c018835b001606640cd80ef0d321a8432e916481df00c404380ef0b19041e018835f06b6081c06f85b48063591c0148031031a248a053c13f229100c6018819b2c8e00a4005810680630664018836b0a8e089c040818b061e1db40f985590e3213dc926813f22bd00c60c680a70aa208c401480b103e6541c9a3871900623d72118c00b0a7e16841b285530dc2029c2a885492d52221c8cf9507195e1562113c3d7064200a2010c4430041088e222802084331104010407780ee0082038c0710041084e2a580208413150c01042078a8200820fdc537004107e621f802083d710f401041e5887600820f1c4390041078621b8020839f10d401041a7888e00820cdc6510041045617182d681eb4ea408a403181ea00c2028c05105f9061629086cc8037006c00f40018002007a0c0c0a92d35050e061814282f7003c24b40cd804205ec93380cc82e712542b8849082e32ec433c8ba882df1534010412b9172380c3aa410d880213ec27c901281cb402c20084fd216d025612b83b1079a0e5a03fc0590e9901d6334858a80e701d4010404f88e64972013d25b2d0e554426986f7082225448e440258772002c192802501f603e4027930d0b7a01cc2e9802704fa0e34962407380160094027842f0bae178c986805f01f6126419283b90e7e1744289855b0aae1d5c4d486ff2ad647c404a404f864a0ee4005804f0ba21d5c2e38499004a01cc07d80f903f6008406992c5035e1ac41c683d3031e09f40fc800927161e6c8f8815d220e0604879843721d5013e01280f901f6002c027807f0b7e4b141e98a0680ff0094027803301f203ec0058499064a1cfc2de80e500fe57640f5809480ff00cc040818700fe14a2072c00b004a0c942de85d30772126403980fb129e194c0f28908809f002c24c80e50012009402783b900e603e407d802100aa4b141c6827d1f0a059c0b940e58016013c0fd8218809f002c1928311001600941dc849900e603ec07c80210b920434962838d06960f4c13e8167030a039402780452a3a0424194410d8016232c01240e58e32008439481a5053e3dbc2208f8680e700dc0d34045a3de55c2012c00b021a00940248ed9265d009619283b90016126401280e5029e254c022810d03f600842f28a67246a197432a81e106ee18d431781e3025601cc00486fd1bbe05bc195815d2c6501ce08f8073090e27bc151412b8256073c2218276808b002c2df832500160ee424c82a501ca043439f80450eb61a14345820b0b16027c05a404581ca00940058499008a053e0d18de3001101160a7875100160c941dc8499054a039408680250e7e01140d08897070208c413f822705da52d2022c14f0ea2002c072802509320c941dc873f066601141768105070209fa0a7c3250016174c072c10d004a002c24c832507721cfc2e885c711721d5c342820b0b160b645239295096e04140cd80e500110436012800b09320c941dc873f0b7a04342e8855b0aae22e43ab80090d0a2314105817101ca494409680c304fa0e344b3410d801616f40128499064a0ee439f810d095a099c1c082310dea25e40a3868f042657820a3c0210a4e48d42f2410d864a002c1dc8499054a16f4010873f021a005400788c52b5e17642f086230caa1792086c00b0b7a0c942e981fb04320116012800b09320ee400483331bc604b4061803f0bce1d4447a402583f6002c24c832507721cfc086875b0eae1a1434585c90ba2082c2c58025054a027c05a82190ba2126404f80b50b9200840048045025e04b40a380c3071e09f4358838d0362147c0a740458042378428f85e50cba08fc10380fd04fa01140308742840f02fc06181d2816b59d4113409f820a0424081402580160ee4192810d0eae17243ad873f09321a14105858b0ba21a2c0fd8305096200944bc84ef013e051c13e80d30169051e1728f64816b1ac424c800912f20084061820d1db2053a04fc12503120832012c325077204343ad800b0eae172439f84990d0a082c2c584af0d8212c434583050ba207ec010838d04ae027c13982f5040e4a6c4a980b512ce04dc0128009003a01cc0a382350e5235bc40d8d60804b1ac419880ed02c20dcc1b68209030205d47fb8fe71f763ecc75880251fdd081e12b84990ba2172401084ef10821ac40928009029f053c0c0c1b9090d053e095818104ee073a095d1451e4e10e4892410d801616fc08682230dea081c0058499064a0ee439f838112f213ac09586850ea24f242c5845b000a256a095c10d064a081c111800b09320ee439f838112f213ac37a802106820a0c13f823f017e030c2f2812b085617844a0412b8256178421488c5002d04ae925800f126a04ac0a793088463002c24c832507721cfc3458619117209fc2e483808447002c2df8222844f008432a842b0bc9088e192800b09320434103873f0702162c2e9800b09320ee43a8828304fe02fc17393a308b5043600584990e7e15fc2c2810d09c606a2086c10d044e0c941dc82230d9615fc10380210bca1974533823f0dfe09fc14084b101862102086c22700160c941dc82230d96081c0fd84990e7e488411986ff274608c40864233895a135c76c8103833a040a118c32514ce240a086d2210d9615fc1b58373072257841c68231021a) (ReplayFast.packedGroup 6 0x49d48ff414589320472062c013003e00a2011c0c50486183c011860d055e182c2eb924b218a090c01182af272e4e54860932f0942002c3b9836906c61a840bd84ee818b08cc062823925864e541558144846717441194239a72a08e493a82a2818b090c30680c50ba2046a062c2430c1a1284062811a855f008c130c26121590ab60f190ac85574bfc99742a78ed64312152c5cf12310a86025829f8dc2279a14ec36701bd015602a842a84b7096c1b9429baba61bd47bd4297819e4a6c14141db83b630445ba82071db5076e14b829b1db6066c0ed904b03d63b3214dcbb10cfa2ea214cd0031d7e087c8044297807619f466142939db2033a148d125223207ac786428f8bfa1d447bd428385060a3c0f281f91e490a3e78c81a722850a2678f822322390a0e797916103d6453213fcf3722ae078c89b427d8e32121c356820f1e7607ac8ac427784ee3c9478582191e5d09de13b9123034e44b213bc2230042458203ec07d0b1509ce0f4912c84df0bb4137414792be1484292814684e304fc5d5426d9a16121c6b4830d1add09ae35884871ac204fc8ac42638bb2102422d41cd82020112074c15701d2305433d81cd023904f692a813d249508560f882070e75082609f82ae815f04fc10480ae83d308640e7914c83af0784858418b92ba04d42774165840e07c485d411ba15642e40f18ef482170c8c13740c7818e0254b6040c78216163c0c58583018e19ac23a81e901b1042e4a18595018e062c2c1866b08ea1b8490c921d0c92064401480b12396223444787d50f8a075c0b28560818f031c0c58582818f11d42c880b7018e163c0c886490792250caf48594818f00241d680c70e8a0ec4657889923424f8433684bb05060d2c324824f0d4e27dc0858594812b02542c8811b08e9025606c8095003627140514095842a046c06c8a2f079e16fcac2826b15da098c443919f04da4cfc18a8047012909b6aba8b0284c727145ae83b10b420f3c2df958522e6490c9f08b150cda098c02381ed2b6e0e72135c9c516ba03648eb80b101b227145ae8887111e467c3e2886f06fa4ffa10ac01b01b107b6a8e83cf003616fca9040b9817228c208dc207023504862d28310823704fc76c811b060242b208dced9027e42e206cc1ed018249f400480130b4a16fc4e291732d820f3cac28b71026e036459594b716d21c24103811b0ba62d6c024813f068e02bc18e8349246a20cc878914123421cbc8e5411b8026036459594b716d227145b882070e125b0409b8b5b027e02bc41991a123ee00ec2e887e881b3004c4e28b7100120bec08d804701b22d8c9f58887233e4f6c5ad40d9a2e627142df855724ba115c23883090af6211413682f901b1046e1e382fb002627145b885a1075a0f3c2df95852d8200242d28b6907a254740af8215023657a426e810916c61b4c01d84f1024210240238dd483db07b4009421580260eb4416821484cf11c42724263a67e187c18a809484c33ba412ec1e3213d09660f581cf1dc902b605680318062078410c90ac84ab0e0c44142519e6a08647894201840e21f20eed20b075e0e2cb4c82ef024e0e6a028c0a100a107260e481e5039e44c20e4d16703c244a2047c3670031018e2d184ad27ee018c2c540579e3e3cac0e78f1080a311cc22d402384620724011865d0436090c11c808f00ae07ac01090b700a2419484e860b0c564e6ca6590b91ea242cc8e285e1040242c43de860103ba198431b87ab0e0e230a02bc2131daa3b9c779864f0e463b9477a8ef10c1a4e6ca6591c51d323bbc2f080571dda080623d931a80af18b402b81c90c02077433087ab0d661b9c3838200811f08c40e48631136a023c76a8ee71dda015c31681cf0c023b949cd94cb1d323bbc0ee86610f561acc37382010d860bec38b408f8c6207ac01092d92139014685a8723216d008e32e86330462086c121823900463b549878ee5005e181c9ca8ea10caa1764304860b1dda3bc402792a11ddd013e0e4862700a219843dc87bf011e4da2011c2390042008c98790628047086c12880210c66012c11881c9261e4e547c986550bb218240278f4f2542008a027c633238a429c39190a90caa182485185db272a08e4109804b040e013c12a800907c62d7c239851d051509567c9821b06ce0d8491490a50546189c028828d0cc21efc0478c52809f148c31986550bb64714023857b009e00241b483610e364be432986aa809f011c02796ae84a3008498790aa8047008c3c7878d24b21acc0ee805121a108c61189033047a3b140d381eb004240d4818930f205d08fe04e877f01d508f61189033047a40c40f29035047e5334816423f846240cc11e903103ca40d40e7902f0c1a48d4395903c846f00dc11b423d885e08c481986330c7a40d4393903c846f10442eb842e80c303ac03096c0846308c481f8233818a1282118c5d1207d089e8029011051a3e3a07fc935249500ae80f918d1ffe417c07f816300550896012876a83e71a741c2419983e203020c6d3ed0af223bc64984be820f168c11240efa19a430c0f290b6815b428485781cf217500c684f81e5213900660c6801911964cbcaa0818d0032232c2df81b107aa56dc9974019806252dc018835f01de21f41ad8029031a06640c98207015a0dfc2bf94b3268600649868835027e0fda056c0ad0662))))) (q (q (q (ReplayFast.packedGroup 6 0xaa4a5b810f0aae12b406c8d0b1aee126414d804b068a0db484740bb802602ac6b782070176036438485b901a631e41e48d61090e04743b28d0b11360f4c3db8967026e02ba05dc01301a616fc8e3855d0e32083a055c0130b7e02ec06c91c71a16177406980ab1ade4934389871904d502ae00980bb0156036205dc01302ba35bca5b8d0b1ac216ec069848702c235a463c83c9022235dc0128c1507521c2c2cd81130eca22643cf81ab017605120aecd6101a6121c35881611ad213d429d826d090604fc92685632289047638981391ac2121c32380ae822303640878d6902de52dc68581130dbe0442087c01301a631e41e487450b7e168c2ab93c3095a12641528d61090e047498f844d075a2f3c08780d508d6305205bc15d016d090e31c823da49608ee02f82ea83ff18d4026406f84c207fc0374239811a19720ffc26104b2008477341fd8b82037428281d32b3907d60d390ae83d30914125803f2931077e1af876a83af069c01091328397094479641c3a4da104413184e4801719740059234837700dc101418ba49603f40c2c76b004a5a9a0bdc34f054104d634e915a821b002c32e404f80b6013a078c619259102de88390ef03c243da00fd0b903c242aa009c013003e02da076c2b522560acc79640eba13e245c85640238ba2008a03ac07d00e90396aee869d2449031608680e4813b034c0008b8c8137022c0dd404f8b4602441e8855712b10136027865c805300a4026862f009f002c32a404d8cba00a2016c0090932007c06c4029a66a428c0eb90c68047008c0f4827303ca445a011d12322c207848a1400b805a013411d800b009e175c21780230c1e1834304860b0bea086c93a802926aa127422e8099047a43840ef82bf20e101c685590b9039e4312027c02d001600a424e85d7009a10bc11d80230c1a182430585d100e2013c0144071805249d411c81310139002e005804d01f2008c304860b00e2070c121876880e3002c02680f90c12182c12183c48017013407d80f9001600b4307860d0bea086c855823d1ebe3e6c23182690135002e304860d004600b4026823b0bae10bc00580c500e202642e8817b24ea04c48b59155039e44d2038c0230c1212640468099212601c400440c58c1618243068023005a01342eb842f001603ac9aa85d1018903ae304876b21ad031685190b1039e42f2038c5d1030642f2005c02900160234163877303fa4422026c02d018a01342e881ff2442183408d406f9dca07ac84e404d8c1a07fc910804d00de07ac010909c80df008c306806f1dee073c77c406f8c16183439882a6809b3ba491080708073012c017c213146100b6306802d005e00e4026806e80e30974856406f80de488408d406f9dc203c47c8404d807200b40374039805e03b425086090c16090a017c0ed0942175c17c802f007201342e88071055a3ba2038c0ed094201342e8802f005a08ec833404d805a0134037c23b20e1013630685d705f2046a01cc5d705f200b4306803920fa08ec08d4039805e03b4250860d0ba2427a017c5d705f21834017909d0c16183429985d705f200bc0118039054e07ac0264039805a183411d9062805f175c17c802d01da127422e80230c1e183430585f50436073c017823b20e61cc483f402f804214cc01782a6805b03b425080230c1a182c2eb821b007217440e5827f05f200b486090b5039e429a016c6090c1a03b424e84a10b4a01bc0fa860b005a016411c80ea805b175c17c80ed093a183c306802d00e200840f5873121c901c62eb82f908ba17d4017804d8e623bda017c1cf097a3b243c58ef8805b183407684a10ba2175c17c8609093a1694037860f057200b47838ecb1e2a00bc9c987ab0d66214c9dd8ebd050e547a016c5d705f203b425085c90ba2127422e860f0c1a182430585d900e20134079802d1ed24114889805127260a943d586b310a64a9480d912903160612016c5d705f2183c0f190491ee24e4c3d587b30d661ffc93a802d228a3f8c313813527124072153c2b1055d09fe305860901da1284121803883ff008c2eb894c839703b4250803903ea1274011860d0c12182c027c17b009e090a04ed0b3214a073c85f406192d20362027c5a500de018201cc1f501da128424e85a5004618343049275009e00e403794ff00c101be052809d090900e62eb804f05f249d407684a10c12182c9aa81cb093a1174011860f0c1a17d410d806f21c2077c13f8f031e7a3c4c7698f210cc200bc9c987ab0f661acc37387ff00724eea0efc23d00b242e4855909b059e073c01781df054e1ecc98587ff005a3f2a037c06f00e209fc0ff913d03c645720ffc04d0bea07fc8779047223e4e4c3d586b3254a4bbc89f82fb12bd07fe02681cb03c6456c87b904f0c4e19849c987ab0f661acc46187ff03fe00e620386d90071013e93a86090c16008c307860d0bea086c16082c301e23cf479f8f371e26013c76942c39d463e747d18f9f1f4a078c3928fa125b63e9a160d2750c12182c307860d0bea08f415fcf9b21ae42ac87090dd009f00bc02742b99df6439c0f190f0856b0ad40f58021223d0ad679081cf1e250ac61588f0f039e3c72159c1e322950ac60f5802122350abe893914703c63ca2155d08b211a073c8474243a2e64b1c32d876a847349d43b5865b070647fa0bdc3cd07c2) (ReplayFast.packedGroup 6 0x5c400480b30cba08cca748f6b029e040c24e81ab01a64eb411092cd013a055c0a641718cba033c24e815983560be4215924b02b20a9a059c233093a05940fb80b3006613cc10640b38466197424e892b035610bc07c816503ee08dc0d78431008a00d40548de705720a84a5b825b01c202cc84641578d3e11a20a6c1751fea3fbc0d38eb0828308dc00a8109294a004a092c1ab0099047e14d826b12b1045e0f18f2681d303a48a24107822e0462074c29100423c6a00cc369003102ce05990f9039e43a2059c41703c203a2045c2ad095a1274238828a810b009c1369507029252b4492818d070612b40dd876a804f047c0838125053609b401380b302820214045842f059e52c4047823f296a050ca3c872d1241050e7df81a51ea50326071849c8167022c14d80c90b0e16140a0857904da02cc28e8193244209bc12340c9830e0a6c13680c8828309b414d84ad05ce061c4134125823e09b4056411f84da0524052410b84da0af2083c107003209b49f894b0820f00640838033059d041e14d826d004e024a07ac03700be024a078cfcd039e3f3a074d0e703ca4392071c20f2401034614d804d001625fa054c4ad05cd0296026800b126501b6136814d2cca067a035c26d296e0524006816503420afc1b5403f807e059401e819f03420a14035836505d206043b5814080d75994926403f82ca00f4006819f034200fc093806b14c64d041b5810704c901ae1698957058500fe9368011122e257c169400d807e00340cf403f807a052476c400d807a05940d08367001a18f43208249007e01ac08f820c80d708bc099829b013e14aa006c03d249605940d08367007a00340078003047601ac124925b085604cc14d826b095a034416192e3004a03c201ec165019e496c01e824d04920d9c1b0836900da0a0c054926d00220624052811f0e9e037c0748281038a038c961827c81530594067925b007a0924126836106d20d9c0cf806701a600748f280ab0bae06fc206406da53606ac00180d323c900f603682e100da0594067802501520a5c141803d008206ac2fe861303461a4c2f480f505520daa07ac35b110a1c5c00e8729099102a60b280cf00da009433680a5033e068c05495d303520602054c0cf24b60daca5b831901be076a052c0a90e7e49b4993804109aa0bb411b81c30b16029405080fc80db0594067925b00da053c0d0926d00224c9c7b591c90bae0a0c07a8313122a042c10b40f582ca06840a78101050254040a181972426037c10b81572cee05c2036c165019e074407a826b00da08dc0e38191052e0a0c092803d263e079c25680df003a02aa0c8c0f5072a496c336828110ce02fc30b8263032213940cf41918cda0a040c4819713320daa083d5650d62081c0f887b1219101b60e8806d02ca033c07a82d10afe09ac14b8283024a00f47bd81e71d3901b60b280cf03a203d4168857f24b619b4140950101ee219c01e80bf0c2e48b4083819117ba06240369329028107460b280cf24b61a541418313045a059406781d1296207f40a4892883a307441b2876a83a3059434a828301be03a40e3c01d04c906460e8810682cb0984013c08d010e020401385f72962493208ec219023905767cb82191f25009e12c808d02ba064413582d1004e099412e865d02ca559434a931f0b0a071a013c08704b2064414a80fb011a057400c8027211e037c32e80ad21764a4492d82810462094c1158b74832309640c8415d84b205740c8c31b011a09c20b2c087011a17dc00c80810d624a8c0c8863b04a90576043808d02ba0794105825900320b4414a8165004e037c11c8207069a331a013c26b011a006401382718cba02b20b2c08d04ca034c32e86b1219205943d84239847209c45d642958e9e12b40c38106847303ec0f2826501a6097432e86b104724a449b98313052a45e211cc6b1039e079414a912e82bb082c12c823902b9071e25881c682bb03ec0468019010e02b4857831b2522496c208815d04d60a041188617004e08ac5b990b480270a94009409b8136004a176d3550025008e0118012809f013c009418d831a004a175c6050025041e083801285cf4d4c009406380c6004a0f6c1ed002504860908012808b011400942e39586004a170c9c500250836106801285170a2c00942db91d6004a16bc65b00250b4e48e801285a34f2400942cf921a004a166c31100250b2e3fe8012858f0d1c00942c59362004a161c653002508d611a80128583469400942bfad82004a15cd17300250ad6a8280128567538c00942b1a8de004a157d2c500250ab69e18012855330b4009426584ca004a153d32f00250a869638012853716f400942878b8e004a13fc557002509ce2ae801284db156c009426b8b46004a130c5bf002509763b3801284b3126400942518ba6004a125c5cf002509162e58012846f1724009420f8b4a004a105c08d003242340098499011a006404381e5039e17dc07d820b0cba43a2105c01303ca4d24b308187265d067e0cf819d011a00620e6c1cd213e088c77441cd834e086477241ab865a00944a4415d8026126401890ad24b6069c3de80fb1dcd0516332820a823b004c24c9335046e428c35b90a48227004c2e8817f02d605dc77a90151f9603e40e6411181a61ac2087c5fb002502ee2eb84128157004c05585a30176)) (q (ReplayFast.packedGroup 6 0x6002801d04b200440888005005a000434f81c0801b003493a802704b206ac026800c804f003401380310466003412c8081081a01bca668165055600b40c1816502d605dc80693331f7d00c686b803104b202042068071001a000c08d90dd21563d7c85c80f908c63e6c245808d277a30941348230811b0a1c001834b036500c6006802780064c549ca80fc801b0014018808d013e009c119800d0139009e04f9221011a00c412c8081081a000c8638f55214201540a690692176118c31c80f9261a009c0ae90c906f600b4146816f1919027e12c8081081a02b40468031000a08cc088809c811b00c412c8015219d00c612c8081081a008c00a81ab0119008e0118031001a007a018c233001a00c2011c0050046021c35b8233214a0864ab24023800a435c119802304ee0474ab2409d810e45ea040c081021a433c002922d0102043404385d721ae17f4046c055003d021e86786b721b902062eb825904660154040804d0159020618d80cc80d3012c016403d806e48b4208400581a61ac400240258356491a006c0030485001e00381eb03e9001e77381e51dd500160348025001a099402a808d04b200f40a0826d081a103c2ed85d9000e12dc0024069804a003412c800300aa01a411980b301f203fc0048195010e063c04080d6811b02740164055800608f2012c2590006178402a8245050e011c012842d05ea143c46280050419009602a824504b208cc1438025001a02cc07c80ff0012063c0d7406b846602ca02ac055244201a60068259007a03fc0164055801a0154034802d00d603e4046406b84b2178400180fd0cc6003403485d700d6190c067840d002210440758103029e0c741e8406b84b2178400180fd0cc600342eb82f501d610340a6406984b2000c034405584b20034001805500d300f417a82eb00d5015601680d304ca0842006c259009a06ac31a82650006003407c806902ca00b41518167299a0154046c04b1f2901a60268635001a03e415182590356099400194cd0466059c32e808d005a140402ac28118f22fa41a98f4c801b0964026800d048a0a1c01282330c66046a002c287048a0012012c5e10bae103420884cd000b00140238940801b013412c86330bae0034076840d04d60b32006c24b046e0994026800301fa096431886330bc2175c05580dd08b62464006840d00220b2c0a7865d053a06e4016400d800603f412c809f0a0a0994055804d0c66175c2f181b9001200340a4810a801b096404f8003096e037c8e496732049000e001828700d203ec14d800d2d5e08dc076400d800608dc143800c8007000c122824b00d203ec01280ed00a318cc0264025848a092c006c06901f6072c0eb9169044644aa001c259001a014405085e1004a08cc02a842d25b6188c21582b3001e000c169802d01f604b408a4055801a009411980510bc203ec034804d0165009602885e101f601a4012804d019d009602885e104b2028402a8622801b003403480fb009a18cc01280678466046a012c04d0c66009201fc0e90522073c08b402581f601a4037400d804a24642c3800d0a2a00fa006c02504660034016891901ee00fc08480b501a60abc35883d302be019c04e80b78a02000205ac0f7057100fe07b82a6804b003448c806901f603dc06780251db20a9a012c06901f6033c12c809f095a147ca968102801b009448c806901f6096405b8251013e033c91080b5017e003425b8ed9050a040c01f81a109ae05f416b81de801b01a407d80cf04b2147ca5b81a1001a0c3c1b540bf80d203ec0678259013e02fc256851f02060c3c9d740bf80d203ec0678259249a3b6401f96b12d4d02d62ed84af096602d205bc06901f608cc05b85e3056602ca05bc26d04e608cc03480fb096e003c92680b3a172022605981e103f23c4a012c0f701120ae4012408984b20492012c259002a094448c858700d203dc0a8802504f609e406180bf1d3606bc157815901120cd494a838b05b2134417b836d016d054612c8015123203dc34a82510b0e0a840d782050ead01a612c886727521764135805100d20a1c266891881ff099404e406981f609649cd93a910ce175c2ec805100d103ae14d82ad095a004a034c26b01d638fc77590bb03d601a485740eb84d60ff40758dd91dd207947738069a496245c034829b25f24b82075c26b034e07e471e80eb215a0a6c97c80fe82830964139803c81673cd40f19132808b063c2c585150212011204ec1b9015501162828044806753dc019808987a605444524083837228f200ac233002901b615381b100ca01241ea885d0a25005624e8083002a09744a4804d0d2a10bc04e806c8107005412e8949009a02cc0564015893a02cc0d5814102ca08dc11280f9085e020c009806d0cca022422d8693002a176c10682af008a0f4cb474141824a06ac05980cf05f2062a059d25b20a23dac94d892b0282040c0038003093a01b409281ab13aa492c18c80b3007a56ea0abd0bb1dd207e485641459e56459c0fc914882833dac495814e8107020c092849c810716140368233019e127407c82a7055e05041c680828167092c11982370bfa0a3c98f409d85f2488455a80fc80db08cc11b865d0166027424e81ab007a0514925842b002601a411d84ad00da06841b28184829b073485090bb00423baa04ec0b30466) (q (ReplayFast.packedGroup 6 0x17c0318001095a09ac14d858b020201ac49a801680d70a6c4af814704ce1042031c29b055a12b405482c1008e0ebc135858b08e2053c1ee82df00e9017e0008129011602a2028c047095a0a6c1d7826b06ae0f2c15b807d02aa2114094814e807702242b1401d800256dcb118063003900d614d80e7043a074c3bc403384c200f2015c005018d009e28c806c801b02b4119801e80074e44028800d0066000a006c05100664e440359391043600340288035041e11ec11993a1004e00ec04d8373057604aa013c21b001a4e841198035004e11ec158805f2cf60264015807a80bf086ca5b801480a300d410d80438002025a01ad3910069008602b802103c6452201ac03301020224001403380be086c019803500a2010c15f842d0299017e0008072806b017c01a809280e7014401980732442086c811967680e7086c019902300a2010c0398015029901ce10d8033204601cca5b836b05ca01a2039c21b296e0dc2019c00100e6010c02880330436023c910823307e901ce02180510066086c0008073011f021404b4073808601440a64033a442086c98682851db201cc00a8001006621f200ac089002901ce10d8005002a0014063930d2442012c76d403380663b6c03984fd0432069c788404384364bdc23d809d0436023c910967710ce027c9d0804303de25cc6ee800d06960b8c160857f00923b640da409f8436023c9109020813b488410d808f0c364082049c0010125026e3b5822c811f000407a403b807608c4114822b1dd500ee11882d51dc5006e01d8005163a06dc00d8a7c811b03cc7aa4081804a02240408085261a02b423e808d0286021400080050401020600080050102081c044800b122102360c3804081130014136800110fa0aa438487190466438a039cedb053213f47999085043e415a020c001054e0aa4020800500e60206042887c80e713d438c823300920312020c0010082001443e82a90e32017638490e2808309b40c64017802e115c24e4005857e001411988388033013493a8635291d00160208005079a00641f0838700ba541c986816501364d9c1384041aa0e001498681650032026435786b1079e08d402090db217e13e485940418102081c861400584c2541c15f800100e601040448ed9000901061af8099046e02341af81a3128601040d08101026613540a5801704ea0e2400080c8811b0534044c65d06d2068c02686351ef21e5c0f440878a5a033c4af92f081031c243d8402380460ad47bc876a8047008c012847b2ba5008e093827304d60b9c277857f0dea0944040808f0046197412081dd0ed5008e093827304d60b9c2bf825109de1bd43b58081024e09cc054930d05ce15fc000807304e60f3c11a802281071dac128408184e6049c05481a3033a0d9c32e829280ef06e40db8a9280e721f416d80a280471c24011401f803e433a038c27f023d00c625680d10061008e0e48023223a08648a840058e321c24002814480673b6c01981a7053101a6136825e80cf06f45984055827e04d2022c261100500f60d781b107aa56da019cebd1d72086475f403184fe0532015d02706dd00562b1800d801a09cc13f8033001a06dc000800d04e6025c0de8ad300ee08cc77a400d807a0004139827f0a66032c00680c7143e28a41a89439033658f2006c27f0002032c006817f02d201e401582e11492014c51c81991bd20f1c4a18a3a801b09fc000803d006209cc04b800d002a19742168f170466022200ac261057e0112006c261007a00c41398001012e09fc3228015036206bc1e980490e320032022c1b107a60dc407083d8802b191400a843300d500562168014807b000401e827f023100f6000827304fe1c2443e8033836e031a018c287008e11e4012402d850e11e2015c07900e6020a014c7091669009e0238245050e4e7c02084df08e2375448c85db004e041413684b6804f0104b4b40258002127200ec0bb05f1003e926842b001e59d2003c04b003a008c0038233227e07848af40238392452200ec0ef001a4a2c01b8161000208cc04b9279043600740b080370002024400795a91ffe058c80f401d84660a1c25c84df008e00ac30d8dd4801b001c025800d0289005614481e103f23c42006c23322be08cc0fc8f40800f012c8b38233230900160028f1f03ca3cca002c1eb034e4542001c00702ad00060068005000609640008015262a015417a9335010a06ac13f80692ac90056000800504b200549a4803725221044011922d0039008e006800104b200549a48141005a4a4400282330046012cab24023802a096401e8000802b008c11980ad03fe49d4006800100460094a66823302ca00b412c801501f2000c151802702ce0a041bc8be117ca2f7c0258208804b08cc012402780460004a66823302ca00b411b80f9001a3e540c1817902da03c41138033004b12b40684023800203e40028023004a00740268635016d009612c81ab009a0034156800101f209ac12c814104c20abc1e981af04a2011c1e8951d294a0112011c0230002096401280288047008c93a8026804719b401190ce804f01c400280870002533400682ad001a09cc01681132135000600180fd0002009c033806e804f0034001825900aa0bd42f0866301d5000608880050002175c306861300aa0044119801d810e435a008c0072ac9) (ReplayFast.packedGroup 5 0x4d14a1c93d70429003e00781b90005003e0008261001e005400183d7041e0944a5b876b003652b40428149070600f405282030299003e00080cb002a000c00b83c302621ac42dc8763113a1e140078ab303f642fa007c2610002032c2dc8047002a083c09f848d089a162c00782072289005e13080010196000c06085b90afa0b1409b80d500722acc00b81fb094e0aa44f58a82807304fcaee869d113a1e140b940178002000c0dc8a2e802b000c00b800107ae022400a887d296e06e400dc00107ae036c0608a2f144e57749eb8038802b000404480c1037228bc05c81370029005e000853300060f5c060827f002e032c03b87090d3a04fc1e18384802f000413f80cb0112000c517813f000214cc0608709078607ca00ac00101120e7c1eb804501b646ea001c0010006005400b80cb0e1216e40608a930d3a485444d889d0f6e1e1400d8044805f002c219800c803704dc0354017a96e000a00ac26100020f2c06094b7019600ac384801505b6250c0229585035a04dc0178abb00360d3c00b402f8002098406081f1041e09442a2870900a629cc09f82c70016450200ad4b7002a0d741198098802f02bc3e682148007000c020400784c21454552400380020f3c17080050182001c5468a271506168434e81f102f629b48cb865d012e28ec0018079245e3cc2003c26100020f1c15c80d5079e0b8415f8005041e03040238017005e07b4065805f1db21c6408c8aa51272001c226865d116a4de4539402f84c2000402383c7026e0354002820f018200c4025869d116a11342c585150a42147c01796bd10321ccc04b807f006e4cfc9bc8947124e1a6456084cb248e3fda025c001009500be0029195005d012e55d8073145d00be000812f124e1a645608de3005e3fc2018c2610002013c13f808b0061005e1308001078e0afc09b82e1000a0304198806d157628bc09d85a1009607c4559829f1bd2013c53980cb04fe005a036c26100020cc402383c7057203541e78005041e03048df88b5113611343c18aa501d600e600080c103e21c2c01c873a80830984000820f018229fc03a8051152646fc2dd889b113a1edc8d6878500da15f4153804114be035419880bd0ed6293c0f881d923f901b600080c10d3a16ec09b814900da032a03ac00114fe28a403d8a9502de030454991bf11361e0c0008a7f00ea030203dc00114fe28a403d887d04fe022c03ec071006101ee0008713195e04e444d87b7015e01da03ac0db03e223fa039c13b156501b6389806b827e0b2428640638466033a014c02b00510186002806080bf001404a405181120b32020c0890082068200bc04700a2)))) (q (q (ReplayFast.packedGroup 4 0x19c1e7804b009a49d47a3863523fd000e15c80410056001400494b7057e00c402380d900061ac4029806100b200cc01f847b2aee0042001c0410056001400494b7057e00c417080e7002e1a640098035002a0484035806500060e1c1ef80191ec1005e02083cf000a03640f88013232e015c021801680cb0104009802b000a00d400a82e101b252dc15f8031008e054c1e78065049e01ac00188e31ea6084c5b2406b80822bdc5728aed27ba2b8a032c123072e1b44367810e802b0104002800900560ec416e82571301004e02082b9000a002403f847d00de010415c8005001211fc158802b08fa00542398065260204f415f851f0025015e1e7865d26f2012a00ac27f00290086010911d00ae07ac89440338a3e019c0e9401d84c20072000c0010065019e13080e280bf0004038405b8002041a013c00104c2009a009c26100250166000881880a70004adb404f800221f2025c00104c25482024c0010121000e0588002808b03cc0014041836e000a01ec1bd000500e603380028047098402c805b035d006e0018ee901e63d4a00bc003011a3baa007c261001d000e0018024802b000403e400f80923b640d7400384c2005400183d7041e020c0078003000203040f880e4801f00040608003001e0f5c0dc8a2f0552075401181070196) (ReplayFast.packedGroup 3 0x7c4040804900720394000800502b6004eae88b1e800b000c0208023010201240008037002200e40f880e5000a013c0078029005e029a008c04101020362002c003040e084c027808500be0012003c003041e001c3b5805080133dd40228f22800f010400180d9008e083c003876b059a0ab4016804f001e003493a80550071001e001804100720014003803d1675001e0018041042603640f886df000e472c443888d233e1e0c39a80290b764f64a5b8b1e800f010407280d8800b000c020803d1665000e0208005001200ac0018047057e0f3ca5b820f000e009c1198471003e010400280090056000c02382bf0a22)) (q (ReplayFast.packedGroup 2 0x13c103801a8023000c00482a90002004402d8719001e0082008c00900020524052814c801301040018005009e081c384800f0012452409f80388013000c020800501b207c40278207001e083c16680010016018c23e8008800b000c02080d903e252dc01c80030082036407280128003000c02080230022) (q (ReplayFast.packedGroup 1 0x13c01d800f005a0034005805c800b000404480048003001c023800100120aa40088013296205240ea879100d2029400e80868027004423e80010006) (ReplayFast.packedGroup 0 0x250006011c0008233000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33019 : (runProg 6 (evenMask 217) (s33019,get4 s33019 0) p33019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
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
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h60 h63 h64 h78 h79 h80 h88 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s33019 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R (R Z7308 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z960,Z4656,Z960,Z960⟩,⟨Z1734,Z5448,Z1734,Z1734⟩,⟨(R u49 Z2529 49),Z6208,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z172,Z3864,Z7612,Z172⟩,⟨(R Z1144 u88 88),(R Z4839 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1967,(R Z5544 u100 100),Z1967,Z1967⟩,⟨Z2754,Z6656,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z434 65),Z4102,Z7719,(R u65 Z434 65)⟩,⟨Z1369,Z4970,Z1369,Z1369⟩,⟨Z2209,Z5654,Z2209,Z2209⟩,⟨Z2997,Z6837,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z583 16),(R Z4475 u100 100),Z7840,(R u16 Z583 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5325,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2319 109),(R (R Z5763 u100 100) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3331,Z7022,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R (R Z7489 u24 24) u88 88),Z35⟩,⟨Z993,Z4736,Z993,Z993⟩,⟨Z1783,(R (R Z5469 u100 100) u120 120),Z1783,Z1783⟩,⟨(R u49 Z2578 49),(R Z6400 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R (R Z7646 u24 24) u88 88),(R u65 Z227 65)⟩,⟨(R Z1196 u88 88),(R (R Z4860 u100 100) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),Z5566,(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,⟨Z2797,(R (R Z6736 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z495,Z4278,Z7748,Z495⟩,⟨Z1404,(R Z4992 u100 100),Z1404,Z1404⟩,⟨Z2231,Z5674,Z2231,Z2231⟩,⟨(R u60 Z3054 60),(R Z6855 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4515 u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1504 29),Z5357,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5796,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3454,(R Z7144 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,Z7516,(R u65 Z70 65)⟩,⟨Z1031,Z4792,Z1031,Z1031⟩,⟨Z1832,(R Z5495 u120 120),Z1832,Z1832⟩,⟨(R u113 Z2617 113),(R (R Z6476 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z277,Z4026,(R (R Z7670 u24 24) u88 88),Z277⟩,⟨Z1304,Z4887,Z1304,Z1304⟩,⟨Z2156,(R Z5598 u100 100),Z2156,Z2156⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z6778 u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z541,(R Z4354 u120 120),Z7776,Z541⟩,⟨Z1421,(R Z5014 u100 100),Z1421,Z1421⟩,⟨(R u60 Z2250 60),(R Z5708 u100 100),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6883 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4539 u120 120),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u29 Z1555 29),Z5384,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5841,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3527,(R (R Z7232 u24 24) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,(R (R Z7567 u24 24) u88 88),(R u65 Z125 65)⟩,⟨Z1091,(R Z4816 u100 100),Z1091,Z1091⟩,⟨Z1934,(R Z5524 u103 103),Z1934,Z1934⟩,⟨(R u49 Z2682 49),Z6548,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4075,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u79 Z331 79)⟩,⟨Z1342,Z4952,Z1342,Z1342⟩,⟨Z2178,Z5623,Z2178,Z2178⟩,⟨(R u60 Z2959 60),(R Z6817 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z565,Z4426,Z7818,Z565⟩,⟨Z1447,Z5037,Z1447,Z1447⟩,⟨(R Z2291 u124 124),(R (R Z5728 u103 103) u120 120),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6985,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z920,Z4604,Z920,Z920⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5423 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z6004,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3579,Z7255,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7326,(R u65 Z22 65)⟩,⟨Z971,Z4675,Z971,Z971⟩,⟨Z1755,(R Z5454 u100 100),Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z6228,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z179,Z3874,Z7628,Z179⟩,⟨Z1160,Z4844,Z1160,Z1160⟩,⟨Z1993,(R Z5549 u100 100),Z1993,Z1993⟩,⟨Z2777,(R Z6672 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z447 65),(R Z4107 u120 120),(R Z7726 u64 64),(R u65 Z447 65)⟩,⟨Z1380,(R Z4975 u120 120),Z1380,Z1380⟩,⟨Z2213,Z5658,Z2213,Z2213⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6842,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z594,Z4486,(R Z7847 u64 64),Z594⟩,⟨(R u93 Z1488 93),Z5334,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),(R (R Z5770 u100 100) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3339,Z7028,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,Z7496,(R u1 Z41 1)⟩,⟨Z1003,Z4740,Z1003,Z1003⟩,⟨Z1811,Z5475,Z1811,Z1811⟩,⟨(R u49 Z2589 49),Z6416,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3990,(R (R Z7650 u24 24) u88 88),(R Z244 u77 77)⟩,⟨Z1200,(R (R Z4864 u100 100) u120 120),Z1200,Z1200⟩,⟨(R u45 Z2089 45),(R Z5573 u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2810,Z6751,Z2810,Z2810⟩⟩,⟨⟨Z505,Z4294,Z7752,Z505⟩,⟨Z1409,Z4997,Z1409,Z1409⟩,⟨Z2237,(R Z5681 u103 103),Z2237,Z2237⟩,⟨(R u60 Z3061 60),Z6866,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),(R Z4523 u103 103),(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5364,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2360 109),(R Z5807 u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3469,Z7177,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,Z7532,(R u1 Z89 1)⟩,⟨(R Z1038 u88 88),Z4797,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1839 u40 40),(R Z5504 u120 120),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u60 Z2639 60),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z292,Z4032,(R (R Z7674 u24 24) u88 88),Z292⟩,⟨Z1311,(R Z4894 u120 120),Z1311,Z1311⟩,⟨Z2161,Z5603,Z2161,Z2161⟩,⟨(R u113 Z2921 113),Z6797,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 Z545 79),Z4378,Z7780,(R u79 Z545 79)⟩,⟨Z1425,(R Z5019 u100 100),Z1425,Z1425⟩,⟨(R u60 Z2254 60),(R Z5712 u100 100),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3180 u61 61) u64 64),Z6914,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4560 u100 100) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5392 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u104 Z2469 104),(R Z5853 u120 120),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3536,(R (R Z7236 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R (R Z7572 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1114,Z4821,Z1114,Z1114⟩,⟨(R Z1947 u40 40),(R Z5528 u120 120),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2726 113),Z6564,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4083 u100 100),Z7691,(R u79 Z343 79)⟩,⟨Z1349,(R Z4956 u100 100),Z1349,Z1349⟩,⟨Z2183,(R (R Z5628 u103 103) u120 120),Z2183,Z2183⟩,⟨Z2966,(R (R Z6822 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u16 Z570 16),(R Z4438 u103 103),(R Z7822 u64 64),(R u16 Z570 16)⟩,⟨Z1456,(R Z5043 u120 120),Z1456,Z1456⟩,⟨(R u45 Z2297 45),(R Z5734 u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6994,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z929,(R Z4626 u103 103),Z929,Z929⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5427 u120 120),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6020,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3595,Z7263,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,(R (R Z7339 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z983,(R Z4693 u120 120),Z983,Z983⟩,⟨(R Z1761 u100 100),Z5458,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2553 113),Z6252,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3878,(R (R Z7637 u24 24) u88 88),(R Z189 u100 100)⟩,⟨(R Z1170 u24 24),Z4850,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2000 u40 40),Z5554,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R Z2782 u120 120),(R Z6700 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u14 Z471 14),Z4116,(R Z7732 u64 64),(R u14 Z471 14)⟩,⟨Z1385,(R Z4981 u100 100),Z1385,Z1385⟩,⟨Z2219,(R (R Z5664 u100 100) u103 103),Z2219,Z2219⟩,⟨(R u63 Z3016 63),Z6846,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z601,Z4492,Z601,Z601⟩,⟨(R u93 Z1493 93),Z5343,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),(R Z5777 u100 100),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3357,(R Z7106 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R (R Z7503 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z1017,Z4744,Z1017,Z1017⟩,⟨(R Z1815 u100 100),(R Z5481 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2603 113),Z6440,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u14 Z261 14),Z4003,(R (R Z7655 u24 24) u88 88),(R u14 Z261 14)⟩,⟨(R u29 Z1261 29),(R Z4872 u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2116 109),Z5587,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6760,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z509,Z4306,Z7757,Z509⟩,⟨Z1413,(R Z5004 u103 103),Z1413,Z1413⟩,⟨Z2241,Z5687,Z2241,Z2241⟩,⟨(R u60 Z3068 60),Z6870,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4528,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 Z1528 93),(R Z5369 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),(R (R Z5819 u103 103) u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3493,Z7210,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,Z7546,(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),(R Z4803 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1885 45),(R Z5513 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u60 Z2648 60),Z6512,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z298 u78 78),Z4042,(R (R Z7678 u24 24) u88 88),(R Z298 u78 78)⟩,⟨Z1327,Z4940,Z1327,Z1327⟩,⟨Z2166,(R Z5610 u100 100),Z2166,Z2166⟩,⟨(R u113 Z2939 113),Z6802,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4395,Z7785,(R u79 Z550 79)⟩,⟨(R u60 Z1431 60),Z5024,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2259 60),Z5718,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3195,(R (R Z6973 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4572 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),Z5403,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u104 Z2478 104),Z5960,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3563,Z7241,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z154,Z3835,(R (R (R Z7577 u24 24) u64 64) u88 88),Z154⟩,⟨Z1127,(R Z4828 u100 100),Z1127,Z1127⟩,⟨(R u104 Z1951 104),(R Z5534 u103 103),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2738,Z6592,Z2738,Z2738⟩⟩,⟨⟨(R u16 Z358 16),(R Z4092 u103 103),Z7698,(R u16 Z358 16)⟩,⟨Z1355,Z4960,Z1355,Z1355⟩,⟨Z2187,(R Z5634 u120 120),Z2187,Z2187⟩,⟨Z2989,(R (R Z6826 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z574,Z4451,(R Z7829 u64 64),Z574⟩,⟨(R Z1464 u124 124),(R Z5052 u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2303 45),Z5741,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7002,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z933,(R Z4632 u103 103),Z933,Z933⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5435 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z6080,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3615,Z7275,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3677,Z7351,(R u65 Z30 65)⟩,⟨Z988,Z4702,Z988,Z988⟩,⟨Z1770,(R Z5464 u100 100),Z1770,Z1770⟩,⟨(R u113 Z2557 113),Z6280,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3882,(R (R Z7641 u24 24) u88 88),(R Z193 u100 100)⟩,⟨Z1174,Z4854,Z1174,Z1174⟩,⟨(R u104 Z2071 104),(R Z5560 u103 103),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R Z2786 u120 120),(R (R Z6719 u24 24) u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u14 Z478 14),Z4266,Z7737,(R u14 Z478 14)⟩,⟨Z1394,Z4986,Z1394,Z1394⟩,⟨Z2224,(R (R Z5668 u100 100) u120 120),Z2224,Z2224⟩,⟨(R (R Z3048 u124 124) u127 127),Z6851,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z611,(R Z4498 u120 120),Z611,Z611⟩,⟨Z1500,(R Z5348 u120 120),Z1500,Z1500⟩,⟨(R u45 Z2335 45),(R Z5789 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3422,(R (R Z7114 u24 24) u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R (R Z7508 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z1024,Z4786,Z1024,Z1024⟩,⟨Z1822,(R Z5486 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2613 113),(R (R Z6456 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4010 u100 100),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u14 Z265 14)⟩,⟨(R u93 Z1286 93),(R (R Z4879 u103 103) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z5592,Z2136,Z2136⟩,⟨(R (R Z2861 u40 40) u64 64),Z6769,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z522,(R Z4332 u100 100),Z7764,Z522⟩,⟨(R u60 Z1417 60),(R Z5008 u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2245 60),(R Z5694 u120 120),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6878,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4534,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u93 Z1535 93),(R Z5376 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5826 u103 103),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3500,Z7220,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R Z7556 u64 64),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),(R Z4809 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1917 109),(R Z5517 u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2677 u100 100) u120 120),Z6528,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z316,Z4064,(R (R Z7682 u24 24) u88 88),Z316⟩,⟨Z1332,(R Z4944 u103 103),Z1332,Z1332⟩,⟨Z2174,(R Z5617 u103 103),Z2174,Z2174⟩,⟨Z2952,Z6809,Z2952,Z2952⟩⟩,⟨⟨(R u79 Z556 79),Z4404,Z7792,(R u79 Z556 79)⟩,⟨Z1441,(R Z5031 u103 103),Z1441,Z1441⟩,⟨Z2272,Z5723,Z2272,Z2272⟩,⟨Z3208,(R (R Z6978 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z883,(R Z4584 u100 100),Z883,Z883⟩,⟨(R u16 Z1612 16),(R Z5413 u120 120),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2507 113),(R (R Z5984 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3572,Z7246,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z161,Z3859,Z7586,Z161⟩,⟨Z1140,Z4833,Z1140,Z1140⟩,⟨(R u104 Z1961 104),(R Z5538 u120 120),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2748,Z6640,Z2748,Z2748⟩⟩,⟨⟨(R u104 Z386 104),Z4098,Z7712,(R u104 Z386 104)⟩,⟨Z1359,Z4966,Z1359,Z1359⟩,⟨Z2197,(R Z5643 u120 120),Z2197,Z2197⟩,⟨(R Z2993 u124 124),Z6830,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z578 16),Z4470,Z7833,(R u16 Z578 16)⟩,⟨(R u29 Z1470 29),(R Z5319 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),(R Z5754 u100 100),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3320,Z7018,Z3320,Z3320⟩⟩,⟨⟨Z945,(R Z4643 u103 103),Z945,Z945⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5439 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z6188 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3632,Z7288,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3642,Z7314,(R u65 Z19 65)⟩,⟨Z962,(R Z4659 u120 120),Z962,Z962⟩,⟨Z1735,Z5449,Z1735,Z1735⟩,⟨(R u49 Z2530 49),Z6212,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z173,Z3866,Z7619,Z173⟩,⟨(R Z1145 u88 88),(R Z4841 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1969,(R Z5545 u100 100),Z1969,Z1969⟩,⟨Z2759,Z6660,Z2759,Z2759⟩⟩,⟨⟨(R u65 Z440 65),Z4103,Z7720,(R u65 Z440 65)⟩,⟨Z1370,(R Z4971 u103 103),Z1370,Z1370⟩,⟨Z2210,(R Z5655 u103 103),Z2210,Z2210⟩,⟨(R Z2998 u124 124),(R Z6838 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4476 u100 100),(R Z7841 u64 64),(R u16 Z584 16)⟩,⟨(R u93 Z1484 93),Z5329,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3333,Z7023,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,Z7490,(R u1 Z36 1)⟩,⟨Z997,Z4737,Z997,Z997⟩,⟨Z1788,(R Z5471 u100 100),Z1788,Z1788⟩,⟨(R u49 Z2579 49),(R (R Z6404 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3974,(R (R Z7647 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R Z1197 u88 88),(R Z4861 u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u120 120),(R Z5568 u120 120),(R (R u104 (R Z2082 u100 100) 104) u120 120),(R (R u104 (R Z2082 u100 100) 104) u120 120)⟩,⟨(R u63 Z2801 63),(R Z6747 u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z499,(R Z4282 u103 103),Z7749,Z499⟩,⟨Z1406,Z4993,Z1406,Z1406⟩,⟨Z2232,Z5675,Z2232,Z2232⟩,⟨(R u60 Z3055 60),Z6863,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4516 u100 100),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1505 29),Z5358,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),(R Z5798 u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3455,(R Z7157 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,Z7517,(R u65 Z71 65)⟩,⟨Z1035,Z4793,Z1035,Z1035⟩,⟨Z1833,Z5497,Z1833,Z1833⟩,⟨Z2626,(R (R Z6480 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z285,Z4027,(R (R Z7671 u24 24) u88 88),Z285⟩,⟨Z1307,Z4889,Z1307,Z1307⟩,⟨Z2157,Z5599,Z2157,Z2157⟩,⟨Z2893,Z6793,Z2893,Z2893⟩⟩,⟨⟨Z542,(R Z4356 u120 120),Z7777,Z542⟩,⟨(R u60 Z1422 60),(R Z5015 u100 100),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2251,(R (R Z5709 u100 100) u103 103),Z2251,Z2251⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6906,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z794 16),Z4546,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5385,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2435,(R Z5843 u120 120),Z2435,Z2435⟩,⟨Z3528,(R (R Z7233 u24 24) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R (R Z7568 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1095,(R Z4818 u103 103),Z1095,Z1095⟩,⟨Z1943,Z5525,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6552,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z332,Z4078,(R (R (R Z7687 u24 24) u64 64) u88 88),Z332⟩,⟨Z1344,Z4953,Z1344,Z1344⟩,⟨Z2179,(R Z5625 u103 103),Z2179,Z2179⟩,⟨(R u60 Z2961 60),(R (R Z6818 u24 24) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4430 u100 100),Z7819,(R u16 Z566 16)⟩,⟨Z1450,(R Z5038 u120 120),Z1450,Z1450⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5730 u103 103),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6986,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z921,(R Z4607 u120 120),Z921,Z921⟩,⟨(R Z1654 u88 88),Z5424,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),Z6008,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,Z7258,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R (R Z7334 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z972,Z4676,Z972,Z972⟩,⟨Z1756,Z5455,Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R Z6232 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z181,Z3875,(R (R Z7633 u24 24) u88 88),Z181⟩,⟨Z1161,(R Z4845 u120 120),Z1161,Z1161⟩,⟨Z1996,(R Z5551 u103 103),Z1996,Z1996⟩,⟨Z2778,(R Z6688 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R Z455 u77 77),(R Z4108 u120 120),Z7728,(R Z455 u77 77)⟩,⟨Z1382,Z4977,Z1382,Z1382⟩,⟨Z2214,(R Z5659 u120 120),Z2214,Z2214⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6843,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z595,Z4487,(R Z7851 u64 64),Z595⟩,⟨(R u93 Z1489 93),Z5335,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5772 u100 100),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3341,Z7031,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R Z7500 u64 64),(R u1 Z43 1)⟩,⟨Z1004,(R Z4741 u100 100),Z1004,Z1004⟩,⟨(R (R Z1812 u100 100) u103 103),Z5476,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2590 49),Z6424,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z247,Z3994,(R (R (R Z7651 u24 24) u64 64) u88 88),Z247⟩,⟨Z1254,(R Z4866 u100 100),Z1254,Z1254⟩,⟨(R u45 Z2090 45),Z5575,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6753,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z506 u78 78),Z4295,(R Z7753 u64 64),(R Z506 u78 78)⟩,⟨Z1410,(R Z4998 u120 120),Z1410,Z1410⟩,⟨Z2238,(R Z5682 u103 103),Z2238,Z2238⟩,⟨(R u60 Z3062 60),Z6867,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4524 u103 103),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1509 29),(R Z5365 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),Z5809,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3488,Z7181,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,Z7533,(R u1 Z90 1)⟩,⟨(R Z1040 u88 88),Z4800,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1840 u40 40),Z5510,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u60 Z2645 60),Z6496,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4034 u120 120),(R (R Z7675 u24 24) u88 88),(R Z294 u78 78)⟩,⟨Z1315,Z4896,Z1315,Z1315⟩,⟨Z2162,(R Z5604 u120 120),Z2162,Z2162⟩,⟨(R u113 Z2927 113),Z6799,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z546,Z4379,(R Z7781 u64 64),Z546⟩,⟨(R u60 Z1426 60),(R Z5021 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2256 60),(R (R Z5713 u100 100) u120 120),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3181 u61 61) u64 64),Z6915,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4563 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),(R (R Z5393 u103 103) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u104 Z2472 104),Z5855,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3538,(R (R (R Z7237 u24 24) u64 64) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3827,(R (R Z7573 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R Z1116 u24 24),(R Z4822 u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1948 u40 40),Z5530,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2731,(R Z6568 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R Z349 u103 103),(R Z4084 u100 100),Z7693,(R Z349 u103 103)⟩,⟨Z1351,Z4957,Z1351,Z1351⟩,⟨Z2184,(R Z5630 u103 103),Z2184,Z2184⟩,⟨Z2971,(R (R Z6823 u24 24) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u16 Z571 16),Z4442,Z7823,(R u16 Z571 16)⟩,⟨(R Z1461 u124 124),Z5045,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2298 45),Z5736,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6995,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z930,(R Z4627 u103 103),Z930,Z930⟩,⟨(R (R Z1658 u80 80) u88 88),Z5431,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6024,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3596,Z7272,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,(R (R Z7341 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z984,(R Z4694 u120 120),Z984,Z984⟩,⟨(R Z1762 u100 100),Z5459,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2554 113),Z6256,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3879,(R (R Z7638 u24 24) u88 88),(R Z190 u100 100)⟩,⟨(R Z1171 u24 24),(R Z4851 u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z2001 u40 40),(R Z5555 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2783 u120 120),Z6704,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u14 Z472 14),Z4254,Z7734,(R u14 Z472 14)⟩,⟨Z1388,Z4982,Z1388,Z1388⟩,⟨Z2220,(R Z5665 u100 100),Z2220,Z2220⟩,⟨(R u63 Z3018 63),(R Z6847 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z605,Z4494,Z605,Z605⟩,⟨(R u93 Z1495 93),(R Z5344 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),(R (R Z5779 u100 100) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3359,(R (R Z7108 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R (R Z7505 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z1018,Z4745,Z1018,Z1018⟩,⟨(R Z1817 u103 103),(R Z5482 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),Z6444,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u14 Z262 14),Z4005,(R (R Z7656 u24 24) u88 88),(R u14 Z262 14)⟩,⟨(R u29 Z1266 29),(R Z4876 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2121 109),(R Z5588 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6763 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z510 u78 78),Z4318,(R Z7758 u64 64),(R Z510 u78 78)⟩,⟨Z1414,Z5005,Z1414,Z1414⟩,⟨Z2242,(R Z5689 u120 120),Z2242,Z2242⟩,⟨(R u60 Z3072 60),Z6872,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4530,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u93 Z1530 93),(R Z5373 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2384 45),(R Z5821 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3495,Z7211,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,Z7550,(R u1 Z102 1)⟩,⟨(R u29 Z1050 29),(R Z4805 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1894,Z5514,Z1894,Z1894⟩,⟨Z2651,Z6516,Z2651,Z2651⟩⟩,⟨⟨(R Z299 u78 78),Z4043,(R (R Z7679 u24 24) u88 88),(R Z299 u78 78)⟩,⟨Z1328,Z4941,Z1328,Z1328⟩,⟨Z2170,(R Z5612 u100 100),Z2170,Z2170⟩,⟨Z2946,(R Z6805 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z551 79),Z4399,(R Z7786 u64 64),(R u79 Z551 79)⟩,⟨(R u60 Z1432 60),(R Z5025 u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2261 60),Z5719,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3198,(R (R Z6975 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4574 u100 100) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5404 u120 120),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R Z2484 u80 80),Z5964,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3564,Z7242,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z158,Z3847,Z7579,Z158⟩,⟨Z1128,(R Z4830 u103 103),Z1128,Z1128⟩,⟨(R u104 Z1954 104),Z5535,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2743,Z6596,Z2743,Z2743⟩⟩,⟨⟨(R u16 Z364 16),Z4094,Z7701,(R u16 Z364 16)⟩,⟨Z1356,Z4961,Z1356,Z1356⟩,⟨Z2188,Z5636,Z2188,Z2188⟩,⟨Z2990,(R (R Z6827 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z575,Z4452,Z7830,Z575⟩,⟨(R Z1465 u124 124),Z5314,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2306 45),(R Z5743 u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7007,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z934,(R (R Z4634 u103 103) u120 120),Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5436,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z6088,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3616,(R Z7277 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3679,Z7355,(R u65 Z31 65)⟩,⟨Z989,Z4704,Z989,Z989⟩,⟨Z1771,(R Z5466 u100 100),Z1771,Z1771⟩,⟨(R u113 Z2558 113),Z6284,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R (R (R Z7642 u24 24) u64 64) u88 88),(R u1 Z195 1)⟩,⟨Z1186,(R Z4855 u120 120),Z1186,Z1186⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R Z5561 u103 103),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,⟨Z2787,Z6720,Z2787,Z2787⟩⟩,⟨⟨Z483,Z4270,Z7738,Z483⟩,⟨Z1395,(R Z4987 u120 120),Z1395,Z1395⟩,⟨Z2225,(R Z5670 u100 100),Z2225,Z2225⟩,⟨(R Z3049 u124 124),Z6852,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4500 u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1501 29),Z5352,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5790 u103 103),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3427,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R (R Z7509 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z1025,Z4787,Z1025,Z1025⟩,⟨Z1826,Z5488,Z1826,Z1826⟩,⟨(R u113 Z2614 113),(R (R Z6460 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4012 u100 100),(R (R Z7667 u24 24) u88 88),(R u14 Z267 14)⟩,⟨(R u93 Z1287 93),(R Z4881 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2138,Z5593,Z2138,Z2138⟩,⟨(R (R Z2862 u24 24) u64 64),Z6770,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z533 u15 15),Z4343,(R Z7765 u64 64),(R Z533 u15 15)⟩,⟨Z1418,Z5010,Z1418,Z1418⟩,⟨Z2246,Z5696,Z2246,Z2246⟩,⟨(R (R u60 Z3077 60) u64 64),Z6879,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4535,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R Z1552 u78 78),(R Z5377 u100 100),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z5828 u103 103) u120 120),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3503,Z7223,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,Z7562,(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),Z4811,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),Z5521,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z6532 u64 64),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z319,Z4066,(R (R Z7683 u24 24) u88 88),Z319⟩,⟨Z1333,Z4946,Z1333,Z1333⟩,⟨Z2175,Z5618,Z2175,Z2175⟩,⟨Z2956,Z6811,Z2956,Z2956⟩⟩,⟨⟨(R u79 Z557 79),(R Z4407 u120 120),(R Z7793 u64 64),(R u79 Z557 79)⟩,⟨Z1442,(R (R Z5032 u103 103) u120 120),Z1442,Z1442⟩,⟨Z2275,(R Z5725 u103 103),Z2275,Z2275⟩,⟨Z3209,(R (R Z6979 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z894,(R Z4591 u103 103),Z894,Z894⟩,⟨(R (R Z1628 u24 24) u64 64),Z5420,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2508 113),Z5988,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3574,Z7248,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z162,Z3860,(R Z7587 u64 64),Z162⟩,⟨Z1141,(R Z4834 u120 120),Z1141,Z1141⟩,⟨(R u104 Z1962 104),Z5540,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2749,Z6644,Z2749,Z2749⟩⟩,⟨⟨(R u104 Z392 104),Z4099,Z7714,(R u104 Z392 104)⟩,⟨Z1360,Z4967,Z1360,Z1360⟩,⟨Z2198,Z5645,Z2198,Z2198⟩,⟨(R Z2994 u124 124),Z6832,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z579,Z4471,(R Z7836 u64 64),Z579⟩,⟨(R u29 Z1473 29),Z5321,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R (R Z5757 u100 100) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,Z7019,Z3325,Z3325⟩⟩,⟨⟨Z953,Z4651,Z953,Z953⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5443,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z6192,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3633,(R Z7289 u64 64),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R (R Z7320 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z967,Z4666,Z967,Z967⟩,⟨Z1736,(R Z5450 u120 120),Z1736,Z1736⟩,⟨(R u49 Z2531 49),Z6220,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z175,Z3868,Z7621,Z175⟩,⟨(R Z1147 u88 88),Z4842,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1975,(R Z5546 u100 100),Z1975,Z1975⟩,⟨Z2769,Z6664,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z441 65),Z4104,Z7721,(R u65 Z441 65)⟩,⟨Z1375,Z4973,Z1375,Z1375⟩,⟨Z2211,Z5656,Z2211,Z2211⟩,⟨Z2999,Z6839,Z2999,Z2999⟩⟩,⟨⟨Z585,(R Z4482 u103 103),(R Z7842 u64 64),Z585⟩,⟨(R u93 Z1485 93),(R Z5330 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),(R (R Z5766 u100 100) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3335,Z7024,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,Z7494,(R u1 Z38 1)⟩,⟨Z998,Z4738,Z998,Z998⟩,⟨Z1789,(R Z5473 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z6408,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3975,(R (R Z7648 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),(R Z4862 u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2083,Z5570,Z2083,Z2083⟩,⟨(R u63 Z2805 63),Z6748,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z500,Z4286,Z7750,Z500⟩,⟨Z1407,(R Z4994 u103 103),Z1407,Z1407⟩,⟨Z2235,(R Z5676 u120 120),Z2235,Z2235⟩,⟨(R u60 Z3056 60),Z6864,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4519,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5359 u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2357 109),Z5802,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3456,(R Z7171 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3741,Z7524,Z87⟩,⟨(R Z1036 u88 88),Z4794,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1834,(R Z5499 u120 120),Z1834,Z1834⟩,⟨Z2628,(R (R Z6484 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z286,Z4030,(R (R (R Z7672 u24 24) u64 64) u88 88),Z286⟩,⟨Z1309,(R Z4890 u120 120),Z1309,Z1309⟩,⟨Z2158,(R Z5600 u103 103),Z2158,Z2158⟩,⟨(R u49 Z2895 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u79 Z543 79),Z4362,Z7778,(R u79 Z543 79)⟩,⟨(R u60 Z1423 60),(R Z5016 u100 100),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2252 60),(R Z5710 u100 100),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3158,Z6910,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z797 16),Z4548,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1564 29),(R Z5386 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5845,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3531,(R (R Z7234 u24 24) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,(R (R Z7569 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1102,Z4819,Z1102,Z1102⟩,⟨(R Z1945 u40 40),Z5526,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2713 113),Z6556,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4079,Z7688,(R u79 Z334 79)⟩,⟨Z1347,Z4954,Z1347,Z1347⟩,⟨Z2180,(R Z5626 u103 103),Z2180,Z2180⟩,⟨(R u60 Z2962 60),(R (R Z6819 u24 24) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z568,(R Z4432 u100 100),Z7820,Z568⟩,⟨Z1451,Z5040,Z1451,Z1451⟩,⟨(R (R Z2293 u100 100) u124 124),Z5732,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6987,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z923,Z4615,Z923,Z923⟩,⟨(R Z1655 u80 80),Z5425,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),Z6012,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3591,Z7259,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R (R Z7336 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z979,(R Z4679 u120 120),Z979,Z979⟩,⟨(R Z1759 u100 100),(R Z5456 u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2551 113),Z6244,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z184,Z3876,(R (R Z7634 u24 24) u88 88),Z184⟩,⟨Z1167,Z4847,Z1167,Z1167⟩,⟨(R Z1998 u40 40),Z5552,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2780,Z6692,Z2780,Z2780⟩⟩,⟨⟨Z459,Z4114,(R Z7729 u64 64),Z459⟩,⟨Z1383,Z4979,Z1383,Z1383⟩,⟨Z2215,Z5661,Z2215,Z2215⟩,⟨(R u60 Z3009 60),Z6844,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z599,Z4490,(R Z7852 u64 64),Z599⟩,⟨(R u93 Z1490 93),(R Z5336 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,(R Z5774 u100 100),Z2329,Z2329⟩,⟨Z3351,(R Z7033 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R (R Z7501 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z1005,Z4742,Z1005,Z1005⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5477 u120 120),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2591 49),Z6428,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3998,(R (R Z7653 u24 24) u88 88),(R u14 Z255 14)⟩,⟨(R u29 Z1255 29),Z4869,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),(R Z5577 u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6757,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z507 u78 78),Z4296,Z7754,(R Z507 u78 78)⟩,⟨Z1411,(R Z5002 u100 100),Z1411,Z1411⟩,⟨Z2239,(R (R Z5683 u103 103) u120 120),Z2239,Z2239⟩,⟨(R u60 Z3066 60),(R Z6868 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4526,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5367,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2363 109),(R Z5812 u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3489,(R Z7187 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,Z7535,(R u1 Z91 1)⟩,⟨(R Z1041 u88 88),Z4801,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1871,(R Z5511 u100 100),Z1871,Z1871⟩,⟨(R u60 Z2646 60),Z6500,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4035 u120 120),(R (R Z7676 u24 24) u88 88),(R Z295 u78 78)⟩,⟨Z1316,(R Z4899 u120 120),Z1316,Z1316⟩,⟨Z2164,(R Z5608 u100 100),Z2164,Z2164⟩,⟨(R u113 Z2933 113),Z6800,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z547,(R Z4384 u100 100),Z7782,Z547⟩,⟨(R u60 Z1428 60),Z5022,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2257,(R Z5715 u100 100),Z2257,Z2257⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z6971 u24 24) u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4564 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1581 93),Z5397,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2473,(R Z5858 u120 120),Z2473,Z2473⟩,⟨Z3540,Z7238,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z139,Z3829,(R (R Z7575 u24 24) u88 88),Z139⟩,⟨(R Z1117 u24 24),Z4826,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1949,(R Z5532 u100 100),Z1949,Z1949⟩,⟨Z2734,Z6576,Z2734,Z2734⟩⟩,⟨⟨Z353,Z4087,Z7695,Z353⟩,⟨Z1353,(R Z4958 u103 103),Z1353,Z1353⟩,⟨Z2185,Z5632,Z2185,Z2185⟩,⟨Z2978,(R (R Z6824 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z572 16),Z4444,Z7827,(R u16 Z572 16)⟩,⟨(R Z1462 u124 124),(R Z5047 u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2299 45),Z5738,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6997,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z931,(R Z4630 u103 103),Z931,Z931⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5433 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6028 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3613,Z7273,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3674,(R (R (R Z7342 u24 24) u64 64) u88 88),(R u65 Z28 65)⟩,⟨Z985,(R Z4695 u120 120),Z985,Z985⟩,⟨Z1763,(R Z5460 u120 120),Z1763,Z1763⟩,⟨(R u113 Z2555 113),Z6260,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3880,(R (R Z7639 u24 24) u88 88),(R Z191 u100 100)⟩,⟨(R Z1172 u24 24),Z4852,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2002 u40 40),Z5557,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2784 u120 120),(R Z6708 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z475,Z4258,Z7735,Z475⟩,⟨Z1389,(R Z4983 u103 103),Z1389,Z1389⟩,⟨Z2222,(R Z5666 u100 100),Z2222,Z2222⟩,⟨(R (R Z3046 u124 124) u127 127),Z6849,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z606,Z4495,Z606,Z606⟩,⟨(R u93 Z1497 93),Z5346,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5781 u100 100),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3375,(R (R Z7111 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R (R Z7506 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z1019,Z4746,Z1019,Z1019⟩,⟨Z1820,(R Z5483 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2605 113),(R Z6448 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z263,Z4006,(R (R Z7657 u24 24) u88 88),Z263⟩,⟨(R u29 Z1267 29),(R Z4877 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2122 109),Z5589,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6766,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z511 u78 78),Z4326,Z7759,(R Z511 u78 78)⟩,⟨Z1415,Z5006,Z1415,Z1415⟩,⟨Z2243,Z5691,Z2243,Z2243⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6873 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4531,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1531 93),(R (R Z5374 u100 100) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z5823 u103 103),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3496,(R (R Z7215 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3765,Z7553,(R u1 Z103 1)⟩,⟨(R u29 Z1057 29),Z4806,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1905 109),Z5515,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6520,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z300,Z4058,(R (R Z7680 u24 24) u88 88),Z300⟩,⟨Z1329,(R Z4942 u100 100),Z1329,Z1329⟩,⟨Z2171,(R (R Z5613 u100 100) u120 120),Z2171,Z2171⟩,⟨(R u60 Z2947 60),(R (R Z6806 u24 24) u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z554,Z4402,Z7787,Z554⟩,⟨(R u60 Z1433 60),Z5027,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 Z2262 60),Z5720,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3205,(R (R Z6976 u24 24) u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4576 u100 100) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5408 u120 120),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2505 49),Z5968,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3566,Z7243,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z159,Z3854,Z7582,Z159⟩,⟨Z1131,Z4831,Z1131,Z1131⟩,⟨Z1956,Z5536,Z1956,Z1956⟩,⟨Z2746,(R Z6600 u64 64),Z2746,Z2746⟩⟩,⟨⟨Z380,Z4095,Z7703,Z380⟩,⟨Z1357,(R Z4962 u120 120),Z1357,Z1357⟩,⟨Z2189,Z5638,Z2189,Z2189⟩,⟨Z2991,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z576 16),(R Z4454 u120 120),(R Z7831 u64 64),(R u16 Z576 16)⟩,⟨(R u29 Z1468 29),Z5316,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5745,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3318,Z7016,Z3318,Z3318⟩⟩,⟨⟨Z936,(R (R Z4635 u103 103) u120 120),Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5437,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z6172,Z2522,Z2522⟩,⟨Z3619,Z7279,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3680,Z7363,(R u65 Z32 65)⟩,⟨Z991,(R Z4714 u120 120),Z991,Z991⟩,⟨Z1772,(R Z5467 u100 100),Z1772,Z1772⟩,⟨Z2575,Z6288,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z3884,(R (R Z7643 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1193,Z4857,Z1193,Z1193⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R Z5562 u103 103) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,⟨(R u63 Z2795 63),Z6725,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z488,(R Z4273 u100 100),Z7739,Z488⟩,⟨Z1396,Z4989,Z1396,Z1396⟩,⟨Z2229,(R Z5672 u103 103),Z2229,Z2229⟩,⟨(R (R Z3050 u124 124) u127 127),Z6853,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4513 u100 100),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5353 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),(R Z5791 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3451,(R Z7127 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R (R Z7510 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z1029,Z4788,Z1029,Z1029⟩,⟨Z1827,(R Z5490 u120 120),Z1827,Z1827⟩,⟨(R u113 Z2615 113),(R (R Z6468 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z270,(R Z4019 u103 103),(R (R Z7668 u24 24) u88 88),Z270⟩,⟨(R u93 Z1292 93),Z4884,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2150,(R Z5594 u120 120),Z2150,Z2150⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z6772,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z536,Z4350,(R Z7767 u64 64),Z536⟩,⟨Z1419,(R Z5012 u100 100),Z1419,Z1419⟩,⟨Z2247,(R Z5698 u120 120),Z2247,Z2247⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6880 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4536,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1553,(R (R Z5378 u100 100) u120 120),Z1553,Z1553⟩,⟨(R u109 Z2409 109),(R (R Z5833 u103 103) u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3505,Z7225,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R Z7565 u64 64),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z4813,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,(R Z5522 u100 100),Z1924,Z1924⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z6536,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u79 Z328 79),Z4070,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u79 Z328 79)⟩,⟨Z1335,Z4947,Z1335,Z1335⟩,⟨Z2176,Z5620,Z2176,Z2176⟩,⟨(R u60 Z2957 60),Z6812,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z558,Z4415,(R Z7795 u64 64),Z558⟩,⟨Z1444,(R Z5034 u103 103),Z1444,Z1444⟩,⟨Z2281,(R Z5726 u103 103),Z2281,Z2281⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6980 u24 24) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z906,Z4595,Z906,Z906⟩,⟨Z1639,(R Z5421 u100 100),Z1639,Z1639⟩,⟨(R u113 Z2509 113),Z5992,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3575,Z7250,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z164,Z3861,(R Z7596 u64 64),Z164⟩,⟨(R Z1142 u88 88),Z4836,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1963 104),(R Z5542 u100 100),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2750,Z6648,Z2750,Z2750⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4100,Z7715,(R (R Z400 u80 80) u88 88)⟩,⟨Z1362,Z4968,Z1362,Z1362⟩,⟨Z2199,(R Z5648 u120 120),Z2199,Z2199⟩,⟨(R Z2995 u124 124),Z6833,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z581,Z4472,Z7838,Z581⟩,⟨(R u29 Z1474 29),Z5322,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),(R Z5759 u100 100),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3327,Z7020,Z3327,Z3327⟩⟩,⟨⟨Z954,Z4652,Z954,Z954⟩,⟨Z1712,(R Z5446 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2526 49),Z6196,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3637,Z7290,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7323,(R u65 Z21 65)⟩,⟨Z968,Z4667,Z968,Z968⟩,⟨Z1737,Z5452,Z1737,Z1737⟩,⟨(R u49 Z2532 49),Z6224,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z178,Z3873,(R Z7622 u64 64),Z178⟩,⟨Z1148,Z4843,Z1148,Z1148⟩,⟨Z1989,(R (R Z5547 u100 100) u120 120),Z1989,Z1989⟩,⟨Z2770,Z6668,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z446 65),(R Z4106 u120 120),(R Z7722 u64 64),(R u65 Z446 65)⟩,⟨Z1378,Z4974,Z1378,Z1378⟩,⟨Z2212,Z5657,Z2212,Z2212⟩,⟨(R u60 Z3003 60),Z6841,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z593,(R Z4483 u103 103),(R Z7845 u64 64),Z593⟩,⟨(R u93 Z1486 93),(R Z5332 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),(R Z5769 u100 100),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3337,Z7025,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,Z7495,(R u1 Z39 1)⟩,⟨Z999,Z4739,Z999,Z999⟩,⟨Z1791,Z5474,Z1791,Z1791⟩,⟨(R u49 Z2588 49),Z6412,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3986,(R (R Z7649 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R Z1199 u88 88),(R Z4863 u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),Z5572,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 Z2807 63),Z6750,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z501,Z4290,Z7751,Z501⟩,⟨Z1408,Z4996,Z1408,Z1408⟩,⟨Z2236,(R Z5680 u103 103),Z2236,Z2236⟩,⟨(R u60 Z3060 60),Z6865,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),(R Z4522 u103 103),(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u29 Z1507 29),(R Z5363 u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),(R Z5803 u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3458,(R Z7172 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7530 u64 64),Z88⟩,⟨(R Z1037 u88 88),(R Z4795 u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1838,Z5501,Z1838,Z1838⟩,⟨(R u60 Z2633 60),(R (R Z6488 u24 24) u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z289,Z4031,(R (R Z7673 u24 24) u88 88),Z289⟩,⟨Z1310,Z4892,Z1310,Z1310⟩,⟨Z2159,Z5602,Z2159,Z2159⟩,⟨(R Z2916 u61 61),Z6795,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u79 Z544 79),Z4370,Z7779,(R u79 Z544 79)⟩,⟨Z1424,(R (R Z5017 u100 100) u120 120),Z1424,Z1424⟩,⟨Z2253,(R Z5711 u100 100),Z2253,Z2253⟩,⟨(R (R Z3179 u61 61) u64 64),Z6912,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R Z802 u15 15) 16),(R Z4556 u100 100),(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5388,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u104 Z2466 104),(R Z5848 u120 120),(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3533,(R (R Z7235 u24 24) u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R (R Z7571 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1105,Z4820,Z1105,Z1105⟩,⟨(R Z1946 u40 40),Z5527,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2714 113),Z6560,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4080,Z7690,(R u79 Z340 79)⟩,⟨Z1348,Z4955,Z1348,Z1348⟩,⟨Z2182,(R Z5627 u103 103),Z2182,Z2182⟩,⟨Z2965,(R (R Z6820 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z569,Z4434,Z7821,Z569⟩,⟨Z1453,Z5042,Z1453,Z1453⟩,⟨(R (R Z2294 u100 100) u124 124),Z5733,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3306,Z6989,Z3306,Z3306⟩⟩,⟨⟨Z926,(R Z4623 u103 103),Z926,Z926⟩,⟨(R (R Z1656 u80 80) u88 88),Z5426,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6016,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3594,Z7261,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R (R Z7337 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z980,Z4687,Z980,Z980⟩,⟨(R Z1760 u100 100),Z5457,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2552 113),(R (R Z6248 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z188,Z3877,(R (R Z7636 u24 24) u88 88),Z188⟩,⟨(R Z1169 u24 24),(R Z4849 u100 100),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1999 u40 40),Z5553,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2781 u120 120),Z6696,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u14 Z465 14),Z4115,Z7730,(R u14 Z465 14)⟩,⟨Z1384,Z4980,Z1384,Z1384⟩,⟨Z2217,(R Z5663 u100 100),Z2217,Z2217⟩,⟨(R u63 Z3011 63),Z6845,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z600,Z4491,Z600,Z600⟩,⟨(R u93 Z1492 93),(R Z5342 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),(R (R Z5775 u100 100) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3352,(R (R Z7056 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R (R Z7502 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z1009,(R Z4743 u103 103),Z1009,Z1009⟩,⟨(R (R Z1814 u100 100) u103 103),Z5479,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2602 113),Z6436,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u14 Z256 14),Z4002,(R (R Z7654 u24 24) u88 88),(R u14 Z256 14)⟩,⟨(R u29 Z1260 29),Z4870,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2115 109),(R Z5582 u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6758,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4298 u120 120),Z7755,(R Z508 u78 78)⟩,⟨Z1412,Z5003,Z1412,Z1412⟩,⟨Z2240,(R Z5685 u103 103),Z2240,Z2240⟩,⟨(R u60 Z3067 60),Z6869,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4527,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 Z1527 93),Z5368,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,(R Z5817 u103 103),Z2382,Z2382⟩,⟨Z3491,(R (R Z7203 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R Z7538 u64 64),(R u1 Z92 1)⟩,⟨Z1042,Z4802,Z1042,Z1042⟩,⟨(R u45 Z1873 45),Z5512,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2647,Z6508,Z2647,Z2647⟩⟩,⟨⟨(R Z297 u78 78),Z4041,(R (R (R Z7677 u24 24) u64 64) u88 88),(R Z297 u78 78)⟩,⟨Z1322,Z4938,Z1322,Z1322⟩,⟨Z2165,(R (R Z5609 u100 100) u103 103),Z2165,Z2165⟩,⟨(R u113 Z2934 113),Z6801,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z548,(R Z4391 u103 103),Z7783,Z548⟩,⟨(R u60 Z1429 60),Z5023,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2258 60),(R Z5717 u103 103),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R Z3183 u61 61),(R (R Z6972 u24 24) u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4568 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5399 u120 120),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u104 Z2475 104),(R Z5864 u120 120),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3543,Z7239,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z141,Z3830,(R (R Z7576 u24 24) u88 88),Z141⟩,⟨(R Z1119 u24 24),Z4827,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1950 u40 40),Z5533,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2737,Z6580,Z2737,Z2737⟩⟩,⟨⟨Z354,(R Z4091 u103 103),(R Z7696 u64 64),Z354⟩,⟨Z1354,Z4959,Z1354,Z1354⟩,⟨Z2186,Z5633,Z2186,Z2186⟩,⟨Z2979,(R (R Z6825 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z573,Z4450,Z7828,Z573⟩,⟨(R Z1463 u124 124),Z5049,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2302 45),(R Z5739 u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3314 u120 120) u127 127),Z6999,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z932,(R Z4631 u103 103),Z932,Z932⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5434,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z6056 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3614,Z7274,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3675,Z7344,(R u65 Z29 65)⟩,⟨Z986,(R Z4696 u120 120),Z986,Z986⟩,⟨Z1765,Z5462,Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z6272,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3881,(R (R Z7640 u24 24) u88 88),(R Z192 u100 100)⟩,⟨(R Z1173 u24 24),Z4853,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2003,(R Z5559 u103 103),Z2003,Z2003⟩,⟨Z2785,(R Z6712 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u14 Z476 14),Z4262,Z7736,(R u14 Z476 14)⟩,⟨Z1391,Z4985,Z1391,Z1391⟩,⟨Z2223,(R Z5667 u100 100),Z2223,Z2223⟩,⟨(R (R Z3047 u124 124) u127 127),Z6850,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z607,Z4496,Z607,Z607⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5347,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2334 45),(R (R Z5784 u100 100) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3417,(R (R Z7112 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,(R (R Z7507 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z1023,(R Z4747 u120 120),Z1023,Z1023⟩,⟨Z1821,(R (R Z5484 u103 103) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R (R Z6452 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u14 Z264 14),Z4007,(R (R Z7658 u24 24) u88 88),(R u14 Z264 14)⟩,⟨(R u93 Z1281 93),(R Z4878 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,(R Z5590 u103 103),Z2133,Z2133⟩,⟨Z2841,Z6768,Z2841,Z2841⟩⟩,⟨⟨Z512,(R Z4330 u100 100),(R Z7762 u64 64),Z512⟩,⟨Z1416,Z5007,Z1416,Z1416⟩,⟨Z2244,Z5693,Z2244,Z2244⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6877 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4532,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u93 Z1533 93),(R Z5375 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2393 45),(R (R Z5824 u103 103) u120 120),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3498,Z7216,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,Z7555,(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),Z4807,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),Z5516,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6524,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z310,Z4062,(R (R (R Z7681 u24 24) u64 64) u88 88),Z310⟩,⟨Z1330,Z4943,Z1330,Z1330⟩,⟨Z2172,(R Z5615 u100 100),Z2172,Z2172⟩,⟨(R u60 Z2950 60),Z6807,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u79 Z555 79),Z4403,(R Z7790 u64 64),(R u79 Z555 79)⟩,⟨Z1440,(R Z5030 u103 103),Z1440,Z1440⟩,⟨Z2269,(R Z5721 u120 120),Z2269,Z2269⟩,⟨Z3207,(R (R Z6977 u24 24) u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4583 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z5410,Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z5980,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3570,Z7245,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z160,Z3858,Z7583,Z160⟩,⟨Z1139,Z4832,Z1139,Z1139⟩,⟨Z1960,Z5537,Z1960,Z1960⟩,⟨Z2747,Z6632,Z2747,Z2747⟩⟩,⟨⟨(R u104 Z383 104),Z4096,(R Z7704 u64 64),(R u104 Z383 104)⟩,⟨Z1358,Z4964,Z1358,Z1358⟩,⟨Z2191,(R Z5639 u120 120),Z2191,Z2191⟩,⟨Z2992,Z6829,Z2992,Z2992⟩⟩,⟨⟨(R u16 Z577 16),Z4462,(R Z7832 u64 64),(R u16 Z577 16)⟩,⟨(R u29 Z1469 29),Z5318,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),(R Z5748 u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3319,Z7017,Z3319,Z3319⟩⟩,⟨⟨Z941,(R (R Z4636 u103 103) u120 120),Z941,Z941⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5438,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z6184,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3620,Z7287,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3682,(R Z7397 u64 64),(R u65 Z34 65)⟩,⟨Z992,Z4735,Z992,Z992⟩,⟨Z1782,(R Z5468 u100 100),Z1782,Z1782⟩,⟨(R u49 Z2576 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R (R Z7645 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R Z1195 u88 88),(R Z4859 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z5564 u103 103),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u63 Z2796 63),Z6726,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z489,(R Z4276 u100 100),(R Z7740 u64 64),Z489⟩,⟨Z1401,Z4991,Z1401,Z1401⟩,⟨Z2230,Z5673,Z2230,Z2230⟩,⟨(R Z3051 u127 127),Z6854,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4514 u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5356,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5792 u103 103) u120 120),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3452,(R Z7136 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R (R (R Z7511 u24 24) u64 64) u88 88),(R u65 Z69 65)⟩,⟨Z1030,(R Z4789 u100 100),Z1030,Z1030⟩,⟨Z1828,Z5494,Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R (R Z6472 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z276,Z4023,(R (R Z7669 u24 24) u88 88),Z276⟩,⟨(R u93 Z1293 93),(R Z4885 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2151,Z5596,Z2151,Z2151⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),Z6773,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u79 Z539 79),Z4352,(R Z7768 u64 64),(R u79 Z539 79)⟩,⟨(R u60 Z1420 60),(R (R Z5013 u100 100) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2248 60),(R Z5703 u120 120),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6882 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4538 u120 120),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u29 Z1554 29),(R Z5380 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z5839 u120 120),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3506,(R (R Z7231 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R Z7566 u64 64),(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),Z4815,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1930,Z5523,Z1930,Z1930⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6544,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z329,Z4074,(R (R Z7685 u24 24) u88 88),Z329⟩,⟨Z1337,(R Z4948 u120 120),Z1337,Z1337⟩,⟨Z2177,(R Z5621 u120 120),Z2177,Z2177⟩,⟨(R u60 Z2958 60),Z6813,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z562,Z4422,(R Z7796 u64 64),Z562⟩,⟨Z1445,Z5036,Z1445,Z1445⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5727 u103 103),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z6981 u24 24) u64 64) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z907,Z4603,Z907,Z907⟩,⟨Z1645,Z5422,Z1645,Z1645⟩,⟨(R u113 Z2510 113),Z5996,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3578,Z7251,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z165,Z3863,Z7602,Z165⟩,⟨(R Z1143 u88 88),Z4838,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1966 104),(R (R Z5543 u100 100) u103 103),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2752,(R Z6652 u64 64),Z2752,Z2752⟩⟩,⟨⟨(R u1 Z408 1),Z4101,Z7716,(R u1 Z408 1)⟩,⟨Z1368,(R Z4969 u100 100),Z1368,Z1368⟩,⟨Z2203,(R Z5653 u100 100),Z2203,Z2203⟩,⟨(R Z2996 u124 124),Z6834,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4474 u100 100),(R Z7839 u64 64),(R u16 Z582 16)⟩,⟨(R u29 Z1477 29),(R Z5323 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R (R Z5762 u100 100) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3328,(R Z7021 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z959,Z4655,Z959,Z959⟩,⟨Z1723,Z5447,Z1723,Z1723⟩,⟨(R u49 Z2528 49),Z6200,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3639,(R Z7292 u64 64),Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33019 ok33019)
