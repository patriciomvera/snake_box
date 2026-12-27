import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s19307 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7379508360984463310872) (lf 155653) (lf 155653)) (node (lf 486413501586505740) (lf 9127526408) (lf 486413501586505740) (lf 486413501586505740)) (node (lf 8707854109071898132676) (lf 1153035866164822072) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17248985277)) (node (node (lf 7379454317793297612932) (lf 7084324435803647606824) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915996881045) (lf 135249326424076) (lf 103915996881045) (lf 103915996881045)) (lf 48934106603593) (lf 3195253)) (node (node (lf 7822230220957885309074) (lf 7527091336166825705524) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564827) (lf 13960085584) (lf 1564827) (lf 1564827)) (lf 1990885) (lf 918833290969448500)) (node (node (lf 1324114368224616482) (lf 1107970730417373204) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 12027736550504451858498) (lf 140749300858916) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 13429720636300764741676) (lf 98967724621876))) (node (node (node (lf 1089541) (lf 7896125281440327368728) (lf 1089541) (lf 1089541)) (node (lf 131403519221931) (lf 7674593206973476683784) (lf 131403519221931) (lf 131403519221931)) (node (lf 5436448841) (lf 1107993268392230980) (lf 5436448841) (lf 5436448841)) (lf 3285391)) (node (node (lf 95117487743109) (lf 8265006128515753967656) (lf 95117487743109) (lf 95117487743109)) (node (lf 135802505322663) (lf 107762072190996) (lf 135802505322663) (lf 135802505322663)) (lf 1810643) (lf 107215269789760)) (node (node (lf 5973155865) (lf 7822284278442500816950) (lf 5973155865) (lf 5973155865)) (node (lf 12685058221) (lf 108864805060676) (lf 12685058221) (lf 12685058221)) (lf 7047258149) (lf 1008913531800387648)) (node (node (lf 1384489) (lf 828752501791981604) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 9076843009546522525732) (lf 44535120453641) (lf 44535120453641)) (lf 852048) (lf 918834389206007862))) (node (node (node (lf 11074117765) (lf 8264916049926136627228) (lf 11074117765) (lf 11074117765)) (node (lf 106114751783057) (lf 7305793433487435923464) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430134419) (lf 1044949469739286608) (lf 14430134419) (lf 14430134419)) (lf 3195173)) (node (node (lf 114910844559497) (lf 7379517379178834346028) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339638497305) (lf 8560172037099036901396) (lf 31339638497305) (lf 31339638497305)) (lf 6241755165) (lf 1008889885857701912)) (node (node (lf 32987295154188) (lf 8265096213702441074752) (lf 32987295154188) (lf 32987295154188)) (node (lf 141300197744817) (lf 17181491270) (lf 141300197744817) (lf 141300197744817)) (lf 1892455) (lf 774702708455473176)) (node (node (lf 97318121824393) (lf 127555161251944) (lf 97318121824393) (lf 97318121824393)) (node (lf 110514274869385) (lf 1062940778773020710) (lf 110514274869385) (lf 110514274869385)) (lf 2007221) (lf 6346382606463792283672))) (node (node (node (lf 1188989886728962057) (lf 7527091322972686172188) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8929043885775664726162) (lf 1062924286098604040) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098995421161226388) (lf 9003074085033454960744) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293509)) (node (node (lf 86321931657363) (lf 918833291707646004) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416622761) (lf 127554355527716) (lf 12416622761) (lf 12416622761)) (lf 6510280784) (lf 864783498371137576)) (node (node (lf 1466531) (lf 1098963530357309448) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 16376512628) (lf 1728707) (lf 1728707)) (lf 15503777959) (lf 918820095554846748)) (node (node (lf 8560118005452542083208) (lf 130857454231656) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1053954476615417994) (lf 114361021169744) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 17249001717) (lf 8264898033328603856920)))) (node (node (node (node (lf 1204357) (lf 7379517368183718068248) (lf 1204357) (lf 1204357)) (node (lf 103915728511141) (lf 135249057988616) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 1153055657374416952) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140753864851644)) (node (node (lf 13624500363) (lf 810743601713020968) (lf 13624500363) (lf 13624500363)) (node (lf 9002857885867424759956) (lf 140749300662284) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 48934106505241) (lf 3342711)) (node (node (lf 450585) (lf 7822284277342989189172) (lf 450585) (lf 450585)) (node (lf 855787295240175770) (lf 1949872) (lf 855787295240175770) (lf 855787295240175770)) (lf 1990887) (lf 1008905279020490804)) (node (node (lf 96218610196615) (lf 12349300792) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035945575462789314) (lf 9002839860469435924516) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15906676909) (lf 112161864155212))) (node (node (node (lf 4630585349) (lf 7527028272577902870556) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971431) (lf 9076545756577952743432) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724066449) (lf 1153049061109858372) (lf 114912724066449) (lf 114912724066449)) (lf 3211529)) (node (node (lf 112711552868493) (lf 8265096200508301541416) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107986675685277862) (lf 15973122068) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1827019) (lf 116561319952468)) (node (node (lf 48932092846089) (lf 8265042165009354391606) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548461) (lf 129755526299716) (lf 1548461) (lf 1548461)) (lf 7852564517) (lf 963880282359513160)) (node (node (lf 31338833174537) (lf 1044925283906158628) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852101) (lf 96768164036646) (lf 48933703852101) (lf 48933703852101)) (lf 2007157) (lf 954868683783176256))) (node (node (node (lf 13221798021) (lf 918829991964803100) (lf 13221798021) (lf 13221798021)) (node (lf 864788446912544936) (lf 8707745983091911983112) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 64327403610133) (lf 1153049061915164752) (lf 64327403610133) (lf 64327403610133)) (lf 3162407)) (node (node (lf 114361021636744) (lf 7527136367765052981292) (lf 114361021636744) (lf 114361021636744)) (node (lf 101717107974313) (lf 1044916484390453268) (lf 101717107974313) (lf 101717107974313)) (lf 15101304989) (lf 864780749122306076)) (node (node (lf 103914386137229) (lf 8265096220299510841420) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194305118384) (lf 135253889826896) (lf 869299194305118384) (lf 869299194305118384)) (lf 7986798663) (lf 864774701003046936)) (node (node (lf 101716705222821) (lf 107762542116932) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107132035269) (lf 1153049059096592422) (lf 128107132035269) (lf 128107132035269)) (lf 16443547861) (lf 7379400274593406222360))) (node (node (node (lf 92919001325703) (lf 7822284264148849655836) (lf 92919001325703) (lf 92919001325703)) (node (lf 64325255864357) (lf 9076842994153359736840) (lf 64325255864357) (lf 64325255864357)) (lf 65426915254343) (lf 3260743)) (node (node (lf 117108525670547) (lf 900819992709759030) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526425) (lf 11812519974) (lf 12953526425) (lf 12953526425)) (lf 123709958095056) (lf 819749701120606252)) (node (node (lf 88255274378863047984037892) (lf 738675560435449868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 17181868148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257865) (lf 774711504548495400)) (node (node (lf 11745468587) (lf 140753864188020) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 134152230699096) (lf 59928551661581) (lf 59928551661581)) (lf 17249001657) (lf 7527046284777389129752)))) (node (node (node (node (lf 1204359) (lf 8264961083723387158552) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 6789140484234552836104) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1153030369411907652) (lf 1712209) (lf 1712209)) (lf 2105569)) (node (node (lf 1207006483456303108) (lf 1008901985317683240) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1499191) (lf 1153035863212032012) (lf 1499191) (lf 1499191)) (lf 53332287234073) (lf 107212585435160)) (node (node (lf 712759) (lf 7822320306140008218676) (lf 712759) (lf 712759)) (node (lf 4362575901) (lf 107764488110136) (lf 4362575901) (lf 4362575901)) (lf 1925315) (lf 963877534855512118)) (node (node (lf 100617059360903) (lf 1269848) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 8707745998485074772004) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 131407344877742) (lf 864790094165835828))) (node (node (node (lf 2483200005) (lf 783720903631798300) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176731410602) (lf 891809492369981448) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 114912656949392) (lf 936857580050448454) (lf 114912656949392) (lf 114912656949392)) (lf 3195149)) (node (node (lf 6346382602072256233604) (lf 963865989312331820) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737953558581) (lf 792723704303091732) (lf 35737953558581) (lf 35737953558581)) (lf 1663131) (lf 734172511369134104)) (node (node (lf 12349284500) (lf 7527172407557188288576) (lf 12349284500) (lf 12349284500)) (node (lf 12819292335) (lf 17181474884) (lf 12819292335) (lf 12819292335)) (lf 15638241477) (lf 1008918473160097859)) (node (node (lf 57728185999397) (lf 828753601303609382) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166948361) (lf 8707691956389057855526) (lf 48933166948361) (lf 48933166948361)) (lf 13724904574675183108148) (lf 954873081829687368))) (node (node (node (lf 108862792335495) (lf 7084360458003596869660) (lf 108862792335495) (lf 108862792335495)) (node (lf 864788446778294416) (lf 8560181037701221892104) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 134704470319301) (lf 1108013059601662040) (lf 134704470319301) (lf 134704470319301)) (lf 3326247)) (node (node (lf 945853788618653843) (lf 7527172396562072010796) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 106115288719513) (lf 1153049057888632852) (lf 106115288719513) (lf 106115288719513)) (lf 1810637) (lf 954852741669879836)) (node (node (lf 990895282651873420) (lf 747682759421771784) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231119024) (lf 1949784) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16577798375) (lf 963853892805378072)) (node (node (lf 128105521160357) (lf 1107993270875504708) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044949476249747652) (lf 891820490170613828) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7986667575) (lf 8264843990133075312664))) (node (node (node (lf 110510650499205) (lf 7896107269240841109532) (lf 110510650499205) (lf 110510650499205)) (node (lf 4279914871868140961812) (lf 140753461379080) (lf 4279914871868140961812) (lf 4279914871868140961812)) (lf 531473140380483654) (lf 3342681)) (node (node (lf 117108525703317) (lf 918839888777412672) (lf 117108525703317) (lf 117108525703317)) (node (lf 417835) (lf 11140792358) (lf 417835) (lf 417835)) (lf 140752589652176) (lf 963864884028997667)) (node (node (lf 99517413499013) (lf 738675560972320788) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 747687704002871332) (lf 125908377247941) (lf 125908377247941)) (lf 15638012073) (lf 1008898685172187176)) (node (node (lf 15772016811) (lf 8707529810309797806088) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082829) (lf 140753059053672) (lf 114912724082829) (lf 114912724082829)) (lf 16443580601) (lf 810743600639279128)))) (node (node (node (node (lf 1597579) (lf 7896071238244798824472) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486540) (lf 9076536749378697986056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223433) (lf 1153035866970128452) (lf 6510223433) (lf 6510223433)) (lf 3162371)) (node (node (lf 112709673787531) (lf 7379562412976084877352) (lf 112709673787531) (lf 112709673787531)) (node (lf 101717107957927) (lf 1153051256375050252) (lf 101717107957927) (lf 101717107957927)) (lf 12691792317210304249880) (lf 11678277776)) (node (node (lf 3825410069) (lf 8265060178308352278580) (lf 3825410069) (lf 3825410069)) (node (lf 12953559221) (lf 129754720993336) (lf 12953559221) (lf 12953559221)) (lf 1876069) (lf 954870336271843392)) (node (node (lf 8486322024707362447522) (lf 16375832692) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259987013) (lf 1044925280483475492) (lf 57729259987013) (lf 57729259987013)) (lf 7315726417) (lf 963869285968166964))) (node (node (node (lf 10000343173) (lf 7379472334386467536924) (lf 10000343173) (lf 10000343173)) (node (lf 106114751783085) (lf 7674674271766769500168) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 140750776631366) (lf 14430150867) (lf 14430150867)) (lf 3162391)) (node (node (lf 7527046286980976582788) (lf 7527082324569524437036) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 35737953558553) (lf 140749300727828) (lf 35737953558553) (lf 35737953558553)) (lf 6510321741) (lf 878307490654584856)) (node (node (lf 1286299) (lf 7822338327135587500096) (lf 1286299) (lf 1286299)) (node (lf 4362567736) (lf 129755660517446) (lf 4362567736) (lf 4362567736)) (lf 15906676901) (lf 1008922871206674499)) (node (node (lf 101716168335525) (lf 1044926383417786406) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874249) (lf 1153030367398641702) (lf 57729796874249) (lf 57729796874249)) (lf 16443662517) (lf 1008918476381487180))) (node (node (node (lf 1188972293469052932) (lf 7896017197248293535772) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12148170899) (lf 8560226073697495678984) (lf 12148170899) (lf 12148170899)) (node (lf 134704470204565) (lf 140753326932056) (lf 134704470204565) (lf 134704470204565)) (lf 3178821)) (node (node (lf 46731190542357) (lf 8265060173910305767468) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 101166076067876) (lf 12416639129) (lf 12416639129)) (lf 15034212566) (lf 1008895937198424092)) (node (node (lf 352291) (lf 891797947497889800) (lf 352291) (lf 352291)) (node (lf 614467) (lf 15973810280) (lf 614467) (lf 614467)) (lf 16040911047) (lf 810733704497758236)) (node (node (lf 128104984289417) (lf 127553751547992) (lf 128104984289417) (lf 128104984289417)) (node (lf 1044949476249731208) (lf 130855038484548) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16577781975) (lf 7084306412609045069848))) (node (node (node (lf 110512261177481) (lf 8265060165114212745244) (lf 110512261177481) (lf 110512261177481)) (node (lf 103916265447589) (lf 11812306956) (lf 103916265447589) (lf 103916265447589)) (lf 135254830145746) (lf 3309929)) (node (node (lf 117108525670533) (lf 954875282866208844) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548459) (lf 17181229094) (lf 1548459) (lf 1548459)) (lf 942183) (lf 123156980039747)) (node (node (lf 8412490009117514285188) (lf 85222083985428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670170696942895236) (lf 828759099465728036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15772246187) (lf 918828891647868972)) (node (node (lf 59926403964965) (lf 11812274184) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323589) (lf 882806687940509752) (lf 130306155323589) (lf 130306155323589)) (lf 135256306679992) (lf 954858788715397144))))) (node (node (node (node (node (lf 1161964990027153412) (lf 7527082313574408159256) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 486421748125089804) (lf 127552476479496) (lf 486421748125089804) (lf 486421748125089804)) (node (lf 8117504253868195217548) (lf 140749837107256) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17248919773)) (node (node (lf 7379454317793767399558) (lf 7379472340983537303592) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 134702322458773) (lf 8707601870102859120652) (lf 134702322458773) (lf 134702322458773)) (lf 48934106603545) (lf 3277173)) (node (node (lf 7822230218758660702340) (lf 8264961099116549947444) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466539) (lf 1441880) (lf 1466539) (lf 1466539)) (lf 1876163) (lf 954862087988478004)) (node (node (lf 10847144912192706764834) (lf 11007123492) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 118210990497927) (lf 7231952429390097743908) (lf 118210990497927) (lf 118210990497927)) (lf 15906726093) (lf 100067236249654))) (node (node (node (lf 872488965) (lf 7896161310237346398232) (lf 872488965) (lf 872488965)) (node (lf 105015240155303) (lf 747672310840082440) (lf 105015240155303) (lf 105015240155303)) (node (lf 6510223437) (lf 140750642413636) (lf 6510223437) (lf 6510223437)) (lf 3326211)) (node (node (lf 112709673787525) (lf 7527172394363048755240) (lf 112709673787525) (lf 112709673787525)) (node (lf 855785096552530086) (lf 108861583835156) (lf 855785096552530086) (lf 855785096552530086)) (lf 1810635) (lf 109964250185800)) (node (node (lf 31337759285257) (lf 7896071254737473241142) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058205) (lf 114362363281476) (lf 12685058205) (lf 12685058205)) (lf 7315693637) (lf 918844288233209928)) (node (node (lf 31338833174565) (lf 882795697320525860) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745223) (lf 1153049058962374692) (lf 57730333745223) (lf 57730333745223)) (lf 7986913395) (lf 1008906381753581622))) (node (node (node (lf 13221601413) (lf 810743600907714588) (lf 13221601413) (lf 13221601413)) (node (lf 97318390276241) (lf 7674728314962298044424) (lf 97318390276241) (lf 97318390276241)) (node (lf 1744981) (lf 1062963868517204048) (lf 1744981) (lf 1744981)) (lf 3260709)) (node (node (lf 96766755176584) (lf 7822239236948668891180) (lf 96766755176584) (lf 96766755176584)) (node (lf 35737953443865) (lf 891794095985967124) (lf 35737953443865) (lf 35737953443865)) (lf 15101305045) (lf 1008913529116033048)) (node (node (lf 50581561647124) (lf 8265105220901695832128) (lf 50581561647124) (lf 50581561647124)) (node (lf 106115557171377) (lf 13959364688) (lf 106115557171377) (lf 106115557171377)) (lf 7986815079) (lf 95667713343512)) (node (node (lf 128104984289447) (lf 17181311131) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035271) (lf 140748629147686) (lf 128107132035271) (lf 128107132035271)) (lf 16443547861) (lf 783712107270209560))) (node (node (node (lf 84122371432583) (lf 8264961085922410414108) (lf 84122371432583) (lf 84122371432583)) (node (lf 1482805) (lf 130851011231752) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 1153055660595642472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3342661)) (node (node (lf 99516071190675) (lf 954862088726675508) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622745) (lf 15973253156) (lf 12416622745) (lf 12416622745)) (lf 141302345490641) (lf 900812289283219496)) (node (node (lf 1351717) (lf 1107970729612066824) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 16510730358) (lf 1613893) (lf 1613893)) (lf 1908841) (lf 954848892573876252)) (node (node (lf 8560118009301034123400) (lf 1108013062084804712) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1679437) (lf 130855843790928) (lf 1679437) (lf 1679437)) (lf 16577896681) (lf 783720903363362840)))) (node (node (node (node (lf 1335429) (lf 7527091320773662916632) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 17180983304) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 8560181070686570725444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140753864720572)) (node (node (lf 909820593553113227) (lf 864786797241565224) (lf 909820593553113227) (lf 909820593553113227)) (node (lf 9002839869819446395028) (lf 1153022669072302092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 53332287332425) (lf 3187075)) (node (node (lf 712729) (lf 7896071253637961613364) (lf 712729) (lf 712729)) (node (lf 1548349) (lf 16376004724) (lf 1548349) (lf 1548349)) (lf 1892547) (lf 1008913530995081268)) (node (node (lf 127005338443943) (lf 13154607172) (lf 127005338443943) (lf 127005338443943)) (node (lf 963880284776317062) (lf 1153022670682914852) (lf 963880284776317062) (lf 963880284776317062)) (lf 15906480301) (lf 116559910666324))) (node (node (node (lf 1409392645) (lf 7822176177757792567324) (lf 1409392645) (lf 1409392645)) (node (lf 855780697969082534) (lf 1153012773199069192) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 123709085556881) (lf 9003074065242245660740) (lf 123709085556881) (lf 123709085556881)) (lf 3260681)) (node (node (lf 95118293049477) (lf 810743601981456428) (lf 95118293049477) (lf 95118293049477)) (node (lf 1107989974287311014) (lf 134150351650836) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1826971) (lf 123156242235488)) (node (node (lf 101715094446217) (lf 7822338321638029361206) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548445) (lf 15973515332) (lf 1548445) (lf 1548445)) (lf 6778560549) (lf 1008916280780783688)) (node (node (lf 57728185999399) (lf 130852890828836) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874309) (lf 1044931881714122790) (lf 57729796874309) (lf 57729796874309)) (lf 1675403390463279188) (lf 963875883037933632))) (node (node (node (lf 11208302727) (lf 954858788983832604) (lf 11208302727) (lf 11208302727)) (node (lf 797232803100295312) (lf 1153029265873731592) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 64327135043605) (lf 1153051260938453072) (lf 64327135043605) (lf 64327135043605)) (lf 3211559)) (node (node (lf 172051) (lf 7822284272944942678060) (lf 172051) (lf 172051)) (node (lf 101717107974297) (lf 1062930883168370708) (lf 101717107974297) (lf 101717107974297)) (lf 14832804045) (lf 900827138327379996)) (node (node (lf 846763051944411276) (lf 698139315229851656) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602264933595545776) (lf 17181573200) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7986798631) (lf 900803498022076440)) (node (node (lf 97318121808009) (lf 1044942876092203076) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455598217) (lf 101166881636408) (lf 114912455598217) (lf 114912455598217)) (lf 16443547829) (lf 7526974227183351070744))) (node (node (node (lf 110511187370119) (lf 7896071240443822080028) (lf 110511187370119) (lf 110511187370119)) (node (lf 64325255864341) (lf 1153049057083326472) (lf 64325255864341) (lf 64325255864341)) (lf 5973401671) (lf 3293511)) (node (node (lf 117110136283283) (lf 918834391219273782) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416524441) (lf 101166210285606) (lf 12416524441) (lf 12416524441)) (lf 140752589668572) (lf 864785697394393132)) (node (node (lf 88255274414891845003001860) (lf 96767426265100) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 17181884534) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638257833) (lf 819747500822282280)) (node (node (lf 11611234443) (lf 630578720528236552) (lf 11611234443) (lf 11611234443)) (node (lf 3394561239868911419404) (lf 135251742343256) (lf 3394561239868911419404) (lf 3394561239868911419404)) (lf 16577798329) (lf 7822194189957278826520)))) (node (node (node (node (lf 1335431) (lf 7379562404179991855128) (lf 1335431) (lf 1335431)) (node (lf 6936768500368374268044) (lf 738665111585325064) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448841) (lf 936856480538820676) (lf 5436448841) (lf 5436448841)) (lf 2105537)) (node (node (lf 1207006484530044932) (lf 8264952085320225423400) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 3825655847) (lf 1062926485121859596) (lf 3825655847) (lf 3825655847)) (lf 12691792317210438565912) (lf 89620667826204)) (node (node (lf 1252047979033067538) (lf 7896107282434980642868) (lf 1252047979033067538) (lf 1252047979033067538)) (node (lf 4094074925) (lf 108863999754296) (lf 4094074925) (lf 4094074925)) (lf 1925283) (lf 1008906378532118582)) (node (node (lf 127005875364007) (lf 15570526312) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 1153029267752779812) (lf 1646665) (lf 1646665)) (lf 131407344877742) (lf 900818891184865332))) (node (node (node (lf 4630683653) (lf 6641602571436743295004) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176731410598) (lf 96766150770696) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 123159329702032) (lf 8560226107782356140102) (lf 123159329702032) (lf 123159329702032)) (lf 3244301)) (node (node (lf 7527046280383705464964) (lf 1008901985586118700) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339772813353) (lf 8707601874500905631764) (lf 31339772813353) (lf 31339772813353)) (lf 999920077649821850) (lf 878287699444989976)) (node (node (lf 101165338624136) (lf 7822320312737077985344) (lf 101165338624136) (lf 101165338624136)) (node (lf 105565935550638) (lf 114362497499206) (lf 105565935550638) (lf 105565935550638)) (lf 15638241445) (lf 1008918479804039244)) (node (node (lf 57727112224777) (lf 882796796832153638) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 1153022670817132582) (lf 57729259970569) (lf 57729259970569)) (lf 1675403389523623988) (lf 1008916277358231624))) (node (node (node (lf 1122313) (lf 7379508363183486566428) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 9076689871766028861448) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 140753058463832) (lf 117112149942421) (lf 117112149942421)) (lf 3178809)) (node (node (lf 1220629) (lf 7896107278036934131756) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 1153051256911921172) (lf 12953526455) (lf 12953526455)) (lf 14832738461) (lf 954870333855924252)) (node (node (lf 8117414155484147122316) (lf 96767426232328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620096901296) (lf 16375513176) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 15638257863) (lf 1008889889079164952)) (node (node (lf 128104447385737) (lf 1044943975603830854) (lf 128104447385737) (lf 128104447385737)) (node (lf 936859236700815496) (lf 107763951403076) (lf 936859236700815496) (lf 936859236700815496)) (lf 13798700558169410289718) (lf 6346436649659320827928))) (node (node (node (lf 110511187370117) (lf 8265042150715703230492) (lf 110511187370117) (lf 110511187370117)) (node (lf 4279914871868140847124) (lf 1153055654153191432) (lf 4279914871868140847124) (lf 4279914871868140847124)) (lf 135804116164807) (lf 3318163)) (node (node (lf 99516071190661) (lf 954868685796442176) (lf 99516071190661) (lf 99516071190661)) (node (lf 4026941482) (lf 127554489745446) (lf 4026941482) (lf 4026941482)) (lf 843877) (lf 1008900880973979692)) (node (node (lf 125906229502117) (lf 747682760227078164) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 8560036937906308562980) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1049465172316979368) (lf 95669055520812)) (node (node (lf 8633859947400709554314) (lf 1153002877594271752) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 130857722839148) (lf 130305886871749) (lf 130305886871749)) (lf 17248886969) (lf 819750799894036504)))) (node (node (node (node (lf 1335443) (lf 8265006119719660945432) (lf 1335443) (lf 1335443)) (node (lf 8707709974640019669132) (lf 1153011673687425032) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 663625) (lf 1044942872669519940) (lf 663625) (lf 663625)) (lf 3195139)) (node (node (lf 95118293049483) (lf 7527136365566029725736) (lf 95118293049483) (lf 95118293049483)) (node (lf 105015777091751) (lf 1153055654421626892) (lf 105015777091751) (lf 105015777091751)) (lf 761931) (lf 13087654032)) (node (node (lf 5972893717) (lf 7896161325630509187124) (lf 5972893717) (lf 5972893717)) (node (lf 12953559213) (lf 15973417016) (lf 12953559213) (lf 12953559213)) (lf 7315726437) (lf 963875884313002048)) (node (node (lf 8486285992611741450374) (lf 16510050422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 1062939679261392932) (lf 40136939708425) (lf 40136939708425)) (lf 7248609360) (lf 1008905282241953844))) (node (node (node (lf 11074084997) (lf 7527046286976412385308) (lf 11074084997) (lf 11074084997)) (node (lf 97318524526737) (lf 8560117987306438590472) (lf 97318524526737) (lf 97318524526737)) (node (lf 16309199059) (lf 9076843028238220197958) (lf 16309199059) (lf 16309199059)) (lf 3277079)) (node (node (lf 97316510998665) (lf 7822230229749414133804) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339772715033) (lf 1071957876316504084) (lf 31339772715033) (lf 31339772715033)) (lf 6510321693) (lf 900809545872900120)) (node (node (lf 1269907) (lf 7896125303430559924288) (lf 1269907) (lf 1269907)) (node (lf 4362567736) (lf 15973531718) (lf 4362567736) (lf 4362567736)) (lf 16443547845) (lf 1008922877850550356)) (node (node (lf 92919941079177) (lf 140748629696550) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745161) (lf 8560226090190170095654) (lf 57730333745161) (lf 57730333745161)) (lf 16443662517) (lf 963886878154211412))) (node (node (node (lf 1188989885655097348) (lf 8264952078723155656732) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 16308936883) (lf 8707800026287440527368) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364932) (lf 17181818968) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3195205)) (node (node (lf 46732801155093) (lf 7896161321232462676012) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288703129) (lf 108862657576996) (lf 106115288703129) (lf 106115288703129)) (lf 1843297) (lf 1008892084880957468)) (node (node (lf 1351843) (lf 85221278679048) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 135255500439656) (lf 1614019) (lf 1614019)) (lf 16040911015) (lf 819740903752515612)) (node (node (lf 128105521160329) (lf 15973179480) (lf 128105521160329) (lf 128105521160329)) (node (lf 630859) (lf 140750643134532) (lf 630859) (lf 630859)) (lf 16577781943) (lf 7379454317788934766616))) (node (node (node (lf 110512261243017) (lf 7896161312436369653788) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716973625493) (lf 101164465455116) (lf 101716973625493) (lf 101716973625493)) (lf 135254360342726) (lf 3342697)) (node (node (lf 117110136348821) (lf 1008918478394753100) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548443) (lf 12349472824) (lf 1548443) (lf 1548443)) (lf 942187) (lf 123158389964896)) (node (node (lf 8412526037914533249156) (lf 1044920335634071572) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 96768029818916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1071986469458493610) (lf 954857688666898476)) (node (node (lf 59927477723173) (lf 101164197019656) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724033677) (lf 1153029269094957112) (lf 114912724033677) (lf 114912724033677)) (lf 140753999036600) (lf 963865987970154520))))) (node (node (node (node (node (lf 1106053) (lf 8264952076524132401176) (lf 1106053) (lf 1106053)) (node (lf 486421748125040652) (lf 129751499767816) (lf 486421748125040652) (lf 486421748125040652)) (node (lf 8707800064226900869260) (lf 8707908139066776682552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17248919741)) (node (node (lf 7379454317793767399556) (lf 7822194198753371848744) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 6936804533563976614036) (lf 1153011673955860492) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 53332287348809) (lf 3252619)) (node (node (lf 7822230220957683957892) (lf 7379562419573154644020) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466523) (lf 15570698344) (lf 1466523) (lf 1466523)) (lf 1876131) (lf 963869287243235380)) (node (node (lf 1324114369164140578) (lf 11141341222) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 127007083520135) (lf 828752497295687716) (lf 127007083520135) (lf 127007083520135)) (lf 15906726061) (lf 105564794388544))) (node (node (node (lf 1409359877) (lf 8265096191712208519192) (lf 1409359877) (lf 1409359877)) (node (lf 131403519221927) (lf 8560036922513145774088) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510223433) (lf 8707908145663846449220) (lf 6510223433) (lf 6510223433)) (lf 3350935)) (node (node (lf 95118293082253) (lf 7822320299542938452008) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653869361651925158) (lf 9932832788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810587) (lf 112161125957708)) (node (node (lf 48929945329673) (lf 8265006136212335362102) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548469) (lf 13154058308) (lf 1548469) (lf 1548469)) (lf 7315693605) (lf 954873083104755784)) (node (node (lf 22542605918217) (lf 891802896575283236) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964745) (lf 1153051257985663012) (lf 48933166964745) (lf 48933166964745)) (lf 16577896691) (lf 900825488254632000))) (node (node (node (lf 11074183301) (lf 819750800162471964) (lf 11074183301) (lf 11074183301)) (node (lf 106114751766673) (lf 882780299661443080) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327403610181) (lf 140751447720016) (lf 64327403610181) (lf 64327403610181)) (lf 3309861)) (node (node (lf 114358941221000) (lf 8264961094718503436332) (lf 114358941221000) (lf 114358941221000)) (node (lf 11511025036863824265240) (lf 8560181044298291658772) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 15101305037) (lf 774708756574732316)) (node (node (lf 50581561647116) (lf 7896161336625625464904) (lf 50581561647116) (lf 50581561647116)) (node (lf 141300197728433) (lf 127557308317776) (lf 141300197728433) (lf 141300197728433)) (lf 7047274567) (lf 810731505474502680)) (node (node (lf 101716168335497) (lf 1044936279022436408) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614601) (lf 8707908129171172032550) (lf 114912455614601) (lf 114912455614601)) (lf 16443547829) (lf 6715317487938654404632))) (node (node (node (lf 92918464454791) (lf 7379562406379015110684) (lf 92918464454791) (lf 92918464454791)) (node (lf 64324987412517) (lf 140746615881736) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653250196) (lf 1153056760107286632) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3162439)) (node (node (lf 117108257235091) (lf 963869287981432884) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288604825) (lf 135250937036836) (lf 106115288604825) (lf 106115288604825)) (lf 141302345474257) (lf 954870334661230632)) (node (node (lf 29140078370853) (lf 140747891343368) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 2097390) (lf 46734412161093) (lf 46734412161093)) (lf 7047028777) (lf 963856091828633628)) (node (node (lf 8560118009301034107016) (lf 140753058881640) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928820162629) (lf 127555160834136) (lf 59928820162629) (lf 59928820162629)) (lf 16577896633) (lf 6641602569237720039448)))) (node (node (node (node (lf 1597573) (lf 7822239225953552613400) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 6125057697579801018376) (lf 130304007577765) (lf 130304007577765)) (node (lf 663623) (lf 1071965576119238724) (lf 663623) (lf 663623)) (lf 140753327849660)) (node (node (lf 1155085) (lf 900815594260594728) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 8707745985290935238668) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 53332287332377) (lf 3219847)) (node (node (lf 5838921753) (lf 8265006135112823734324) (lf 5838921753) (lf 5838921753)) (node (lf 4362575925) (lf 16510222454) (lf 4362575925) (lf 4362575925)) (lf 1892515) (lf 954870335600754742)) (node (node (lf 127005875314855) (lf 13288824902) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035937878814244998) (lf 882795692824231972) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1067481769849749676) (lf 117659422294102))) (node (node (node (lf 2483134469) (lf 7895963154052764991516) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959783715651750) (lf 828759097586679816) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085524113) (lf 1153051260133146692) (lf 123709085524113) (lf 123709085524113)) (lf 3293449)) (node (node (lf 112710479093893) (lf 819750801236213804) (lf 112710479093893) (lf 112710479093893)) (node (lf 1107989974220161190) (lf 135249863294996) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1728715) (lf 123154966773827)) (node (node (lf 101165338624136) (lf 7896125297933001785398) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953575607) (lf 134153572876356) (lf 12953575607) (lf 12953575607)) (lf 15906709733) (lf 954875284275494988)) (node (node (lf 57727112241161) (lf 140748495478820) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 140749300875302) (lf 44535120437257) (lf 44535120437257)) (lf 1675403390463279156) (lf 1008911879311720512))) (node (node (node (lf 13355786375) (lf 963865988238589980) (lf 13355786375) (lf 13355786375)) (node (lf 864788446912544912) (lf 7674737322161552801800) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 3394597273064513765396) (lf 1153055658985029712) (lf 3394597273064513765396) (lf 3394597273064513765396)) (lf 3260711)) (node (node (lf 12013707411) (lf 7896071249239915102252) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 140747421188116) (lf 12416639157) (lf 12416639157)) (lf 1810645) (lf 918823944650850332)) (node (node (lf 990878240020267148) (lf 10402988040) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231151800) (lf 15570108504) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 6912794663) (lf 918817896531591192)) (node (node (lf 128104984289445) (lf 130855038312516) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595131529) (lf 1044936280431722552) (lf 128106595131529) (lf 128106595131529)) (lf 16443416757) (lf 7822122132363240767512))) (node (node (node (lf 110512261111943) (lf 8265006121918684200988) (lf 110512261111943) (lf 110512261111943)) (node (lf 64324987297813) (lf 9003074032256896827400) (lf 64324987297813) (lf 64324987297813)) (lf 7986683991) (lf 3211609)) (node (node (lf 86321931657349) (lf 1008906383766847542) (lf 86321931657349) (lf 86321931657349)) (node (lf 7084382990303170461848) (lf 107763280150566) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 1153045214564942032) (lf 918828892922937388)) (node (node (lf 88255274414894044026257412) (lf 140747891376140) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747322053) (lf 792724804888477732) (lf 117111747322053) (lf 117111747322053)) (lf 15638241481) (lf 900812294115098664)) (node (node (lf 15772000427) (lf 1152998479547695112) (lf 15772000427) (lf 15772000427)) (node (lf 3984911095072614334476) (lf 17181311064) (lf 3984911095072614334476) (lf 3984911095072614334476)) (lf 17248985321) (lf 7895981166252251250712)))) (node (node (node (node (lf 1597575) (lf 7527136356769936703512) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486564) (lf 8560027915313891016712) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223437) (lf 8560226106682844512324) (lf 6510223437) (lf 6510223437)) (lf 17248821441)) (node (node (lf 86321394720907) (lf 7379517376979811090472) (lf 86321394720907) (lf 86321394720907)) (node (lf 65424767508519) (lf 140746884317196) (lf 65424767508519) (lf 65424767508519)) (lf 12691760790363645214744) (lf 92369916657704)) (node (node (lf 1253401) (lf 7822338320538517733428) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 12348751928) (lf 4094074909) (lf 4094074909)) (lf 1990819) (lf 1008913531129298998)) (node (node (lf 127005338427527) (lf 15838961772) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120453701) (lf 8560181053094384680996) (lf 44535120453701) (lf 44535120453701)) (lf 16040935598) (lf 918833289694380084))) (node (node (node (lf 4630814725) (lf 6715389547731715719196) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260774) (lf 1044931879700856840) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1008921229187940496) (lf 1153035867104346182) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3178773)) (node (node (lf 7527046286980976582794) (lf 7084360466799689891884) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 31339772813337) (lf 1153011674492731412) (lf 31339772813337) (lf 31339772813337)) (lf 1810525) (lf 774708756306296856)) (node (node (lf 12349284488) (lf 7896107289032050409536) (lf 12349284488) (lf 12349284488)) (node (lf 1581121) (lf 13288276038) (lf 1581121) (lf 1581121)) (lf 16443613413) (lf 963886874261880867)) (node (node (lf 57728185999369) (lf 891803996086911014) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333810761) (lf 8707745999584586399782) (lf 57730333810761) (lf 57730333810761)) (lf 2007283) (lf 954875280852942924))) (node (node (node (lf 40134925950981) (lf 7527082315773431414812) (lf 40134925950981) (lf 40134925950981)) (node (lf 3691421747) (lf 1153030365385375752) (lf 3691421747) (lf 3691421747)) (node (lf 134705007206597) (lf 130857722282072) (lf 134705007206597) (lf 134705007206597)) (lf 3211577)) (node (node (lf 46731190509587) (lf 7822338316140471222316) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107875993) (lf 91270471270436) (lf 101717107875993) (lf 101717107875993)) (lf 1810589) (lf 963856087935901724)) (node (node (lf 303139) (lf 828747552714588168) (lf 303139) (lf 303139)) (node (lf 565315) (lf 16509747288) (lf 565315) (lf 565315)) (lf 15638257831) (lf 774704907478728732)) (node (node (lf 101716705222793) (lf 130855172530246) (lf 101716705222793) (lf 101716705222793)) (node (lf 1044945627757707400) (lf 1044942877501489220) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577880279) (lf 783718704340074520))) (node (node (node (lf 92919001391241) (lf 7822338307344378200092) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716973740197) (lf 1153056753664835592) (lf 101716973740197) (lf 101716973740197)) (lf 135804653068487) (lf 3178857)) (node (node (lf 117108257235077) (lf 963875885051199552) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564861) (lf 15973269542) (lf 1564861) (lf 1564861)) (lf 942181) (lf 1008913530458210348)) (node (node (lf 6641602578041397330052) (lf 96767426330644) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7822338331541218279556) (lf 8707610890496253411364) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040960235) (lf 810742500590780460)) (node (node (lf 1417261) (lf 90169080578056) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 140753327489132) (lf 112713566560397) (lf 112713566560397)) (lf 140753999134952) (lf 864786796167823384)))) (node (node (node (node (lf 1597587) (lf 7822320290746845429784) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488437388) (lf 792724803009429512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 794705) (lf 1062957271447437380) (lf 794705) (lf 794705)) (lf 3219847)) (node (node (lf 112710479093899) (lf 7822284270745919422504) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802102669479) (lf 90169885884436) (lf 135802102669479) (lf 135802102669479)) (lf 680011) (lf 100066498052150)) (node (node (lf 3825410057) (lf 7379562420672666271798) (lf 3825410057) (lf 3825410057)) (node (lf 12953559197) (lf 135252279214136) (lf 12953559197) (lf 12953559197)) (lf 7852597349) (lf 1008911880586788928)) (node (node (lf 8486322021408760414342) (lf 2097307) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933703852103) (lf 140748494929956) (lf 48933703852103) (lf 48933703852103)) (lf 884840) (lf 864791193677463606))) (node (node (node (lf 13221568645) (lf 7822194192156302082076) (lf 13221568645) (lf 13221568645)) (node (lf 106114751783081) (lf 8707691939896383438856) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916691) (lf 1153049061244076102) (lf 14295916691) (lf 14295916691)) (lf 3326231)) (node (node (lf 114908697043081) (lf 7896017206044386557996) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953542185) (lf 7305793440084505690132) (lf 35737953542185) (lf 35737953542185)) (lf 6241820749) (lf 954852741401444376)) (node (node (lf 1269899) (lf 8265060184905422045248) (lf 1269899) (lf 1269899)) (node (lf 532540) (lf 134153707094086) (lf 532540) (lf 532540)) (lf 16443547813) (lf 702645114417414168)) (node (node (lf 128104447402149) (lf 108863463579718) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614661) (lf 1153035864956862502) (lf 114912455614661) (lf 114912455614661)) (lf 2007269) (lf 1008923973939626070))) (node (node (node (lf 1188989886728839172) (lf 7084369465202851627036) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 12282388627) (lf 1153035862943596552) (lf 12282388627) (lf 12282388627)) (node (lf 990909030104334484) (lf 140753863868504) (lf 990909030104334484) (lf 990909030104334484)) (lf 3227973)) (node (node (lf 46732801187861) (lf 864790096179101748) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526453) (lf 114360215797796) (lf 12953526453) (lf 12953526453)) (lf 6510313560) (lf 1008913529384468508)) (node (node (lf 1368227) (lf 1044920334828765192) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 15973843052) (lf 1630403) (lf 1630403)) (lf 16577781959) (lf 864776900026302492)) (node (node (lf 6789194545579406164104) (lf 134150821412952) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15772262603) (lf 108863463030854) (lf 15772262603) (lf 15772262603)) (lf 16577650871) (lf 7822176175558769311768))) (node (node (node (lf 6198790635083801870468) (lf 8265096193911231774748) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 134702591025317) (lf 129751768203276) (lf 134702591025317) (lf 134702591025317)) (lf 135254830145734) (lf 3244397)) (node (node (lf 6641530511650192507012) (lf 1008922876441264212) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564851) (lf 13154779204) (lf 1564851) (lf 1564851)) (lf 1892581) (lf 819754099167117364)) (node (node (lf 8412526040113556504708) (lf 130852286791700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 1044931881579905060) (lf 1630279) (lf 1630279)) (lf 1941613) (lf 963864887921655852)) (node (node (lf 59926403915789) (lf 107761266884616) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 1153030368606601272) (lf 130306155323533) (lf 130306155323533)) (lf 140753864818872) (lf 1008901984243941400))))) (node (node (node (node (node (lf 1138821) (lf 7084369463003828371480) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 15973023752) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 1153051259327840312) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140753864851676)) (node (node (lf 13624254603) (lf 7895981175048344272936) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759972) (lf 1153012773467504652) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 53332287348761) (lf 3277175)) (node (node (lf 7822230220957885309060) (lf 7527136372163099492404) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1400987) (lf 15839133804) (lf 1400987) (lf 1400987)) (lf 1925351) (lf 1008905283517022260)) (node (node (lf 100617059377319) (lf 1441947) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023044231) (lf 8560118002699601379364) (lf 127008023044231) (lf 127008023044231)) (lf 15906676941) (lf 109962840899656))) (node (node (node (lf 2483101701) (lf 6346436651858344083484) (lf 2483101701) (lf 2483101701)) (node (lf 131404458762415) (lf 8707610875103090622472) (lf 131404458762415) (lf 131404458762415)) (node (lf 123709085556937) (lf 9076843027138708570180) (lf 123709085556937) (lf 123709085556937)) (lf 3178761)) (node (node (lf 112710479126669) (lf 7896107275837910876200) (lf 112710479126669) (lf 112710479126669)) (node (lf 1107989974287311026) (lf 129752305074196) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 1827027) (lf 116559172468820)) (node (node (lf 48932092846101) (lf 7896107283534492270646) (lf 48932092846101) (lf 48932092846101)) (node (lf 12684992669) (lf 127556503011396) (lf 12684992669) (lf 12684992669)) (lf 7852564549) (lf 954873085252239432)) (node (node (lf 57727112241189) (lf 90170356072484) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 828759099599945766) (lf 57729259986953) (lf 57729259986953)) (lf 1108019665060905138) (lf 918839886764146752))) (node (node (node (lf 13221666949) (lf 864786796436258844) (lf 13221666949) (lf 13221666949)) (node (lf 106114751733905) (lf 8560172030501967134728) (lf 106114751733905) (lf 106114751733905)) (node (lf 48933972254741) (lf 8707908152260916215888) (lf 48933972254741) (lf 48933972254741)) (lf 3326245)) (node (node (lf 114361021636748) (lf 7379562415175108132908) (lf 114361021636748) (lf 114361021636748)) (node (lf 106115288719541) (lf 1153035863748902932) (lf 106115288719541) (lf 106115288719541)) (lf 1843421) (lf 95668451639324)) (node (node (lf 414364153013239820) (lf 7896161338824648720460) (lf 414364153013239820) (lf 414364153013239820)) (node (lf 141300197695665) (lf 15973613648) (lf 141300197695665) (lf 141300197695665)) (lf 7047274535) (lf 819738704729260056)) (node (node (lf 128104447402121) (lf 130854233006136) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 9076843010646034153510) (lf 128106595147913) (lf 128106595147913)) (lf 16443416757) (lf 7084252369413516525592))) (node (node (node (lf 110510650499207) (lf 7527136358968959959068) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339638464533) (lf 8707908112678497615880) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1153055660864077932) (lf 1761367) (lf 1761367)) (lf 3211591)) (node (node (lf 99516339626131) (lf 1008905284255219764) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526441) (lf 17181212708) (lf 12953526441) (lf 12953526441)) (lf 1153045214564942032) (lf 810742501865848876)) (node (node (lf 29139809902597) (lf 10403020812) (lf 29139809902597) (lf 29139809902597)) (node (lf 97926090784102505085681668) (lf 135256305746036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13282128667113555558440) (lf 1008892088102420508)) (node (node (lf 1400875) (lf 135255903395958) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 15973351512) (lf 44535388872717) (lf 44535388872717)) (lf 17249001705) (lf 7084324427007554584600)))) (node (node (node (node (lf 1138823) (lf 7896026202248525037592) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 792723703497785352) (lf 130304007577741) (lf 130304007577741)) (node (lf 5369315398) (lf 9076689904751377694788) (lf 5369315398) (lf 5369315398)) (lf 134156258083004)) (node (node (lf 42334217805837) (lf 954858789789138984) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424645268) (lf 936825694213242892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 48933972287513) (lf 89620399390744)) (node (node (lf 450579) (lf 7527172400960118521908) (lf 450579) (lf 450579)) (node (lf 4362575917) (lf 2097328) (lf 4362575917) (lf 4362575917)) (lf 1990891) (lf 963870386754863158)) (node (node (lf 127004935774343) (lf 13959913552) (lf 127004935774343) (lf 127004935774343)) (node (lf 8486466154191170060422) (lf 8560172045895129923620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040935654) (lf 123156980432992))) (node (node (node (lf 4630618117) (lf 8264898035527627112476) (lf 4630618117) (lf 4630618117)) (node (lf 1071953480082866342) (lf 882802293115224072) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 123159329734856) (lf 1153055658179723332) (lf 123159329734856) (lf 123159329734856)) (lf 3326217)) (node (node (lf 112711552966797) (lf 954858790057574444) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515577) (lf 17181081620) (lf 1515577) (lf 1515577)) (lf 1728667) (lf 123158389719136)) (node (node (lf 10268868744) (lf 8265060179407863906358) (lf 10268868744) (lf 10268868744)) (node (lf 12953575599) (lf 135253084520516) (lf 12953575599) (lf 12953575599)) (lf 16443580645) (lf 1008918477656555596)) (node (node (lf 31338833158153) (lf 96768164585510) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745221) (lf 8560118003799113007142) (lf 57730333745221) (lf 57730333745221)) (lf 1675403390463148084) (lf 918844284810657864))) (node (node (node (lf 13356032135) (lf 1008901984512376860) (lf 13356032135) (lf 13356032135)) (node (lf 864788446912512144) (lf 891787498916200456) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 4280059004650550607892) (lf 1062977062656868440) (lf 4280059004650550607892) (lf 4280059004650550607892)) (lf 3309863)) (node (node (lf 14161191059) (lf 8265006130714777223212) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719529) (lf 8707908119275567382548) (lf 106115288719529) (lf 106115288719529)) (lf 14832803997) (lf 918841536836894748)) (node (node (lf 990895282651873428) (lf 738675560167014408) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151792) (lf 15838576728) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16040927463) (lf 954846693550620696)) (node (node (lf 101716168319113) (lf 1098986071620747332) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 140749837828152) (lf 128107132035209) (lf 128107132035209)) (lf 2023543) (lf 7895909108658213191704))) (node (node (node (lf 84122371432581) (lf 7822320292945868685340) (lf 84122371432581) (lf 84122371432581)) (node (lf 2213861519564692815892) (lf 1153051256106614792) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 7986667591) (lf 3277145)) (node (node (lf 99516339658901) (lf 900825490267897920) (lf 99516339658901) (lf 99516339658901)) (node (lf 499755) (lf 108862791794726) (lf 499755) (lf 499755)) (lf 140752589668560) (lf 954857689941966892)) (node (node (lf 99517413531813) (lf 10403086356) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840344261) (lf 6789149506826970382372) (lf 125907840344261) (lf 125907840344261)) (lf 15638241449) (lf 963862688898400296)) (node (node (lf 11745452171) (lf 81372987424776) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082885) (lf 130857454403688) (lf 114912724082885) (lf 114912724082885)) (lf 17248985273) (lf 8264916047727113371672)))) (node (node (node (node (lf 1204363) (lf 7822284261949826400280) (lf 1204363) (lf 1204363)) (node (lf 8707655931444491223180) (lf 8707601867903835865096) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 663629) (lf 8707800059272789360708) (lf 663629) (lf 663629)) (lf 17248821441)) (node (node (lf 95117487743115) (lf 8264961092519480180776) (lf 95117487743115) (lf 95117487743115)) (node (lf 7986405415) (lf 1153049057351761932) (lf 7986405415) (lf 7986405415)) (lf 12691792317210438467608) (lf 94568939913260)) (node (node (lf 1677893641) (lf 7896125296833490157620) (lf 1677893641) (lf 1677893641)) (node (lf 4094009373) (lf 127555697705016) (lf 4094009373) (lf 4094009373)) (lf 8929278100447367282850) (lf 918839888039215168)) (node (node (lf 6715398561535624495238) (lf 1949851) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166964805) (lf 1153030367264423972) (lf 48933166964805) (lf 48933166964805)) (lf 16040902830) (lf 954862086713409588))) (node (node (node (lf 9463472261) (lf 7084324429206577840156) (lf 9463472261) (lf 9463472261)) (node (lf 97318524526761) (lf 140749300629512) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839167571) (lf 1044943972181147718) (lf 5839167571) (lf 5839167571)) (lf 3277077)) (node (node (lf 7527046286980775231620) (lf 7379508371979579588652) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737953558569) (lf 130853696077844) (lf 35737953558569) (lf 35737953558569)) (lf 6510321749) (lf 810737553325326360)) (node (node (lf 101165338624136) (lf 8265042170506912530496) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362567736) (lf 127556637229126) (lf 4362567736) (lf 4362567736)) (lf 15906676933) (lf 963886879429279828)) (node (node (lf 97318121824421) (lf 91269867700262) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933703852041) (lf 1153029267886997542) (lf 48933703852041) (lf 48933703852041)) (lf 16443662549) (lf 963882480107700300))) (node (node (node (lf 40134926082057) (lf 7822230220953321111580) (lf 40134926082057) (lf 40134926082057)) (node (lf 12282405043) (lf 936823495189987336) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 1099008059235991640) (lf 121510330671253) (lf 121510330671253)) (lf 3350935)) (node (node (lf 29139004497941) (lf 7896125292435443646508) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639145) (lf 11812503588) (lf 12416639145) (lf 12416639145)) (lf 15101321431) (lf 963859940924637212)) (node (node (lf 319523) (lf 882790748243132424) (lf 319523) (lf 319523)) (node (lf 581699) (lf 2097240) (lf 581699) (lf 581699)) (lf 16577847527) (lf 95667981778972)) (node (node (lf 128105521225897) (lf 140751448268880) (lf 128105521225897) (lf 128105521225897)) (node (lf 1044949476249747592) (lf 1062957276011003972) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16577880247) (lf 6641584554839210524696))) (node (node (node (lf 110511187435657) (lf 7896125283639350624284) (lf 110511187435657) (lf 110511187435657)) (node (lf 99517816152213) (lf 81373255860236) (lf 99517816152213) (lf 99517816152213)) (lf 122060220809414) (lf 3211625)) (node (node (lf 117110136316053) (lf 1008911881324986432) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548467) (lf 135251071254566) (lf 1548467) (lf 1548467)) (lf 827427) (lf 105564794544192)) (node (node (lf 8412526040113757855906) (lf 882790749048438804) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412634141899923931268) (lf 1153012775078117412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040943819) (lf 900814493138354220)) (node (node (lf 24741897609229) (lf 91268592222216) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 7674728341350577111096) (lf 121510062301381) (lf 121510062301381)) (lf 140753999134904) (lf 918829991696367640)))) (node (node (node (node (lf 7158066364012550996100) (lf 7822338305145354944536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524510375) (lf 6789149491433807593480) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750395977) (lf 1098986069003272260) (lf 53331750395977) (lf 53331750395977)) (lf 3260675)) (node (node (lf 86321394720901) (lf 7896071247040891846696) (lf 86321394720901) (lf 86321394720901)) (node (lf 135801968418983) (lf 101165002326036) (lf 135801968418983) (lf 135801968418983)) (lf 1827037) (lf 105564056191040)) (node (node (lf 5972893705) (lf 7527136373262611120182) (lf 5972893705) (lf 5972893705)) (node (lf 1581245) (lf 17181376568) (lf 1581245) (lf 1581245)) (lf 7047258181) (lf 1008911876090257472)) (node (node (lf 8486322024707295297670) (lf 747687708499165220) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 8707908128071660404772) (lf 57729796874311) (lf 57729796874311)) (lf 884816) (lf 900819990696493110))) (node (node (node (lf 10000375941) (lf 7895981168451274506268) (lf 10000375941) (lf 10000375941)) (node (lf 97318524493969) (lf 1153022668803866632) (lf 97318524493969) (lf 97318524493969)) (node (lf 16309215443) (lf 1153055658313941062) (lf 16309215443) (lf 16309215443)) (lf 3178789)) (node (node (lf 114910844559501) (lf 8264952087519248678956) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737953542169) (lf 882786896731209748) (lf 35737953542169) (lf 35737953542169)) (lf 6241820701) (lf 963859940656201752)) (node (node (lf 1286173) (lf 7896161332227578953792) (lf 1286173) (lf 1286173)) (node (lf 532536) (lf 135253218738246) (lf 532536) (lf 532536)) (lf 15369543845) (lf 756688309945958424)) (node (node (lf 101716705222823) (lf 11812429912) (lf 101716705222823) (lf 101716705222823)) (node (lf 128106595147973) (lf 1044926379995103270) (lf 128106595147973) (lf 128106595147973)) (lf 2007253) (lf 6198808653873847435288))) (node (node (node (lf 9740205152083657170948) (lf 7379517370382741323804) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16308953267) (lf 1044909887320686600) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364884) (lf 140753998102616) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260741)) (node (node (lf 83418980840614172431630340) (lf 900818893198131252) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973658265) (lf 11006574628) (lf 101716973658265) (lf 101716973658265)) (lf 6510313552) (lf 774711505823563816)) (node (node (lf 1400995) (lf 130852286693384) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 135255768875116) (lf 1663171) (lf 1663171)) (lf 16577781927) (lf 900805697045331996)) (node (node (lf 8560118009301034123428) (lf 17181139032) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980235) (lf 1044943977013116998) (lf 13758980235) (lf 13758980235)) (lf 1112522164304265398) (lf 7895963151853741735960))) (node (node (node (lf 7379454313395251101828) (lf 783720904437104680) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 134702591025301) (lf 15973056524) (lf 134702591025301) (lf 134702591025301)) (lf 53332287348821) (lf 3285391)) (node (node (lf 7822122132367603810436) (lf 7379517383576880857140) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564843) (lf 13288996934) (lf 1564843) (lf 1564843)) (lf 1925349) (lf 864790095440904244)) (node (node (lf 1324087979945549858) (lf 1098963531162615828) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 5839069255) (lf 1098975077108449316) (lf 5839069255) (lf 5839069255)) (lf 7315497005) (lf 1008900884195442732)) (node (node (lf 486421748125089828) (lf 108860778528776) (lf 486421748125089828) (lf 486421748125089828)) (node (lf 130305886822541) (lf 936849883469054008) (lf 130305886822541) (lf 130305886822541)) (lf 17248985325) (lf 7084360455804573614104))))))
set_option maxRecDepth 524288 in
private def p19307 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6760df819c98fb0e9c695468d827231f2345c1ab1a4d1a1e1ad8d668cff00dc65046738a9e355a22ac15508a9195e2698c8e82db05540b6416b82aa05aa1b3c35506cd06160ab818482ff055c0bf438186ae0e020c0c1570301188e32b86228cd719cc33546318cfe1a1a30fc68d0c61186634586188007187c00146198c32000a311c623000535a62ac83889a27056c68941698a4a05a2673c35f19cd33be0d88cee8c3b0d6c30e4c95865e3252672c35b19c931c609c8c7081a304ec06841f382be07ca0cdc15d033506660ae819887c30d7c1f0414b8272052a0a6c1390299054e09c815282fb056c0be417b82b605ea0bbc15b02ed05e60ad8178832f05740cb437586b60dd21bdc35b06f50e3e1ae838e84c30584130417582b605d21bbc35b06ed0dce1ad8372995f013c6574cd186b63342644c4d11911359e1fd83769a4b0c0c17f82a4994307542d2c0bb00f908762d285de8307151c0ab8cf70305085e10b82f9043918ee1e08cc4893311f465084988227055c089863b1a4935960268d638ab23312239c53708e5320e1988c829a9b06ac6a64d3f85320c2267bccf70acd157e30d8666853b057414e855f033106760ae819d03360a646644d1789a6345a33dc15d0cf518be2b3862f1abd34461ab8d3e9963013c658445788ae34421b5c35506d535860ab81829a9b055c2a38d4c9abf0094092805e9a7f11ac1c0467b8abe34fa317c67b0c5d044e065811b022535560958d54854311d41504d5d8996117a6adc553071b0d74026838c9ab3153c2b94d5783b215ca6aac0390101037e065811b088e00cc06f4d51824a112424a4ca988d632a269bc52d1a8132a61ab81a90a9a35441498d368d130d742a983c7071919c60ae8ca88ca3174c344865088cb1774154446188c21284232463d8196111c08984950c7a195c3384d538bba11ea1bcc35b06f1354669883808c731a2c31c4d4f89ee13cc6a6c293030511ce1ad804308e534160ab8d049a97032c0894d498a16143400f4d319a6219aa239c3ff06ed0a8623984b2853f0a7c15083089a8f0efc2b946898cae1a226a2c15d0339196e32d805a800300040894d43802e02da682c54b1a0935062ba858c9a7f0a740ce4cf983e20c2232dccf90cb534f60a481049a7700a423e4d3982ae152c14b81829a6f055c2a681829a6b0d5c2a48469070133861128ce09a6719e42b34d278a8e0a4c6938cf71a5d34c6339864e9a5f146c2b3447d86aa149c222836a88f711ec253847c9983013c6604d2d887211e263cc35b18f134ae68a8d298cf218b602f82ab8ce618b2154c2a905fa0aaa677c15519dd349e0ab8d258a8e060a1c4c35d071118ee326828f8cfe18ea145c28f05ee0a2a691c4c31a43135c2744ca9809e32a268fc0f1099e117a68ecd1d153e049458a4d1d824604a45524d1b82b601040ba41199a362a9408c8b149a37046c0908a9e9a33130c2744d17802e027463e4d158a8a159a689c53f02f9344622984b29a1f15d42c84d0d86620a8a33dc6570cf505a60aa802d03fa05a20cfc15d0abe067a674c61709dd13c61978ce889df13c424f84ee82a304e40a84d0b85ce0d22684c43b0b4d1a0634686809a0f057c0f5801e9a0b0a540c14d03865e0d22680c2270b2133fe32186838cfe1a0a67ec15d0ab6145a67dc5970c4d19063208cf98d1a18a267bc5970ce91996332868b0c4d0da61aa836899eb1a2c3324ae995ae2c140d38ae899e705540b44cf186aa147c1d5836899df099c290803102d533b628f83af0acd02e62e6860a816b02d400380b899d7132c1b6840299d307a411c823086a713342df860e820f1344306410182020024083435182b600ec29e827d039e05ea042c35305ea0d42041c085000a020a30ec04706e9186e001861d0c35339e2bb83e0992b08e464a4ce58a620dca671ccc70c551156290816888a3114422a84b299c305742aa81c30335337e12f830899bb132c2034cdb84ae0a92337cccf0ca91886310866f09293366187833c99af10e42594cd5877e332a669c567199e19da668c53f00920dda336c66d199f1a343204ccd8786332e2a98cc48c8f033418446258c4a191a045c13d01153326111821f0611331e33f866e87170d741c54cc586ba0e32660c35d1981330e2ba858e998315841c64cbf82ba067a65ec42709d131c62648c7099770c9c0a74cb981f203a400f4cb781ca03d400f414f899e053a65ac4cb08b932ce2ae839186ba0e42658c35d0ac20e42653c139194d32be0ae8561033d1a1618e834e8c671a143194ca582723292656c65f0c6f19fc31b467d8d0a19f2655c68d0cb532a62b0819c993b04e464e4ca789a6329618e81508cc319843398644994713442044ca18cb61a343364c7389a631ca64ec4d51939327e17385710bf5327619581509937059456c4c998a12143c2c74c9789fa13fc2c74c9586360d22649c2db18e932461818234991f02b40a84c8d82be05841844c8b83d20862644c3290b16183a643c16f0642084a642c35f06c212ca641c257190307a4190830898ff0c8c0778c6c98fb05440a68323020531ee07b813698f314ec1bc46498c7e165e34586488b2b1654283859698ef10e422f4c7586320d22639c139015e31c6193815098df107426f414f827203c40a74c6d8272053a635c4bb0622050a634c07b026d) (ReplayFast.packedGroup 6 0x15540de8e0d1d8635142e080451db30b341444ed78be617c43054969804e008c4b44283808a0a0a76ac5e712c93b4e1dd83b31391155e2ab8cc29da315d467e4d91827604e425284af01fe364407e4ecf8a6e3b2a766c5070b193b2e1fc83769d9306a4094805e9a9304ec09e8d488c5b18b40b44645931a0e644c9462d8c5a1912763cec7009200f44a74ec792ae00ec4d14d4b822e352a762c55503353b0e09d813d02f2056c281801e9d8317b430740b9899a0c9405c455f88d2157c69a4db58ac2013c6da4ebf84fa05da16ac18705aa078a75ec0f705be04ca75dc4b9028b023c0a24eb982be05741154eb7897615e275acc9d007e3a82141c2831d5d172e0f782308b7716ec2e58516840b12b425484788403081417782009d67133c30885bf089f0cac3054437886e120c2274e7589aa39d2750c4d51d413ac6175823f04652e7e077828a96eb0be417a81890455285e50b8b9f035a2dd2757c53d02f93ab626a8c7e846706240ee422f84660bfc1174e8f86463a3a692c187055108b6692822c9d5715fc754c4170b3d3a9e2648c7e9d4b029c64e4ea38c2213ba750c32b18d93a7e1958c9d07fa041a744c4c71d11092e197824a9d3b0ba474dc61306990b4618f861505a13a66197831d1d2f0ba430b834c9cff0ba473f4e95863e1832749c42b09dd3a46197824106913a3e077814a9d1b14e40bc4c93865e324a745c0bf09dd3a2630a860c9d0f17041434e8586263a1270ec2e71c393a1612a82b302ca09ba741c53902ed3a062618e229cff0c741a64e7d82ee39ee29e85390c1d329e0538ca69cf308f41a74e77863e184c7134c938482324a73ac32b0c1939ce195814e9ce310bc56e44ed89ae13b2737c6111c55350629a8d409cdb06446864e6b85d234aa18dc31b1c963902734c613010913a621584c509d139960508e649ccf0af419c4e65812e007a731c24302de0772730c4a9080d397e29b83789cbb105c2cd4e5b86521844263860a9cb303dc22f4e57899231c4636803f0136038400f4e558ab60662729c4c918d9393e1938e4e9ca306945d54e4f8992385a726c53902f5392e64e84d5041e1832724c16f050d389618d82391c49391e21c84769c8b029464e4e43898e388a6becd7d080d390617480849c7f10c42774e3d815208626cac5571b2938ee19682d3069138e619682d3069938de18f8e269c6b15741c44e33811a058c1094aa981ae2aa22bcc0d70285022610c80890af20f82718c43908b538be07d8c6c9c5b0b740424e2b8b82182a714c5bf0c15389e1208e25865e0d3a6c0c4c91b01388e26b84ea9c4303740a34e1f898613aa172c2e51c3b091c0424e1b8a7a05da70cc3e10965385e05281509c2b117c709c45b18eb011c6b342c7865a0b1c63a4e11808a05d2707c1870455383629981769c1713246524e0989920542168c32d05a20d32703c3a50a9a017c33283809ae70f1c6b94d478a62351a702cde304d219ba320c52f0a6230aa030c1231b9a19040304661806a378c330847c9c0715340c04d878896361a700c5470acd37fe01283b11b7137f6313859702ff0a4c0bf4def8a7e37ba0e8c04503a134f601f8d3c9b6b14fc0248db49bf7011429e828302f537e602183749bef14fc024837a9beb00a402f4df3804601726f8c1c904fa05ea6f7c04906f134ce1558d329bdb0ef43434deb8a620f243434d77808e35da343c0430d0d36de0de8db69baf14c46eb41d183a214cc6f4c27b02f5379e0278cd49bc709a46f14de58a560da26f1c52902d537861e485729bbf0f742bd466f8cde0b1244ac2a9052622520cec04f0339377605f82509bb7154c2b94dd98412067427e817b02f209d41038cc906120a6c0cb4209841209e40ba4dd7877e0dda6eac5610335374e10383089ba3199402d4dcf809602026e6c03304ce05aa6e5c2931ac1372629e817a9b5336a433b4dc784ae0cc41534dc5893e11e26e1c4fd198937061908c8a9b7f074c01d804b1b6d36f629981789b77129c2744625806a14ac6dc82670cc618940b54db9888e0daa6dbc5550a6636d66a2819b02f6320c0bc4db38a7e05ea6d8c53f02f136be10581788cd3046c310cd1108d6157e31086688057032c01583570abe34426d6c03b02e936ae2a38cd399de1484669400380660d54065800301bd36a6667816a8d1301343444da781de0c8c2698c6c9abf151c0d68180881706b46af4405880a128c2054da58b6a145a6d1c5a308fa174c318865e850b095c1424da184be34226cfc1f10a2d367623685d29b3711641bd4d998bce13ba6cbc4a708b90bb613182ec892f34d423484969b2b32642ef4d93898e181a6b5cd6b009a0e442ac8ae29b2309fc22d45a5806e16926c7c32f069936362ac83909b1703341564ced995619dc67640eb81d603426c4c51d0acd33c60178cf09b0f149c1b54d85821604244934d83807a14c41bb4d81863a31b224bc669198e125a6bccd7915b535fe0e3804b00fd35f625484e89af7070402586369ad735ac56e4d7988d62b7a6bbc45918f135d6026838a9ae701346474d7188321dc26b7c3df011535b6296857299cf021c1fa8ce699e30f9c6784d6b881a2b6a6b3c53706ed355e04a801e9a57185c0424d2789920532650c4a708bd18de112855b0335000e31b8002871f15841c74c8f8aa60e3a31ec11b0c79)) (q (ReplayFast.packedGroup 6 0x350c69e4635808e366a311c3cd1ab5173e6888d311b9516962ba85938ab2163a2afc0051989150e0e48ebe895f0db41ec44ab8526060a225c0350a5633ca06fc1bd01bd0d9e1e48ece80c314ac03043058a563732180c3010e8a03643ac430181ba036c39e410f8a3e0da2001c003130d037e020844a8007265400180df0602043c1b3894f0be625aa087c30103420bec25289b3008a0c144b9810e860b14b410685c102ed0c0606f81a10a860c04182804f1dc2271c0d7897113550c060d0854301be173c2f585e3060226cc10680051d850c160d0854313aa0d9c773830513b60e4c06f84ab12d2047c25745438aaa18dc112801519fa0662257c9e71ba234d2255c52d0aaa3b9c1c989b3041a01140ac800502ee33846a282cd13b627544f3897d139a271c094855e860b04e409e820f060a02fc1e9804307fe02da182c139041e164c05a804307fa0f4a180c9ab13ce06bc2f589c681bf0d9c2a181a101be15541b3830112ce0662180c36706020c1476a82a681bf0d9c4ad81a10602129418284af12a2037c4a5811b095625544a782a30266068c14989b302b23b1c22e8447101912ae4a5895b023625442558301060a12bc2f58479055a258c14b846d025e203a06fc36712a2256c0d084ab06020c142578619129e17ac23c82ad12c6152c14b846d01be191476f895e81bf0d9c2f5896312b60084023895701be169230cc045136516962f88da312c1150e2f9896482b301244d9410f86ce068417d8305129e0a241068e0c81bf0d9c4ad81a107260e5c4ba8958800726541b381a10c7a058c29c89b3041a0114010817704c6000c0878ec712ba256c4a5851f075e037c6dc410f932606b44c24003932a18f429c81a1041a05dc13185a51d7e26cc024804508c20084002816306ce12ac257867b08f2186400189d9139225e44ee8ed3022e196c76e4003800611b44f189d11302147c6ff80df995a037a001c1390006056437886d5062e07fa001c10f00062602087c00312f625fc4bb8ed30a8634ec6d183550cc6043c3114003823e000c4e589cf1da63544671805a8c3312ac257847900423b1c4ad894b12c60d5406f8447019611b431a87350c3118f61b3894d06ce262438845a586ce262c31e85a512dd18f64aa863d12b9262e0d0853913660834022817705f60c142e082888e1f1c3c4ae8951035625524b8c20d1db5253e4b8894f12a2068c4aa4593827204f42c9496b935a06944dd471192d61c444ae498993c2260e2ad82251a1d259e112895e8e1f1c3c4b3497192e206bc0d4899e92e326c40d289a092df27140d989a08b4b06d42d2496b92d626e40d289a892d706b40d9899e92cf27140d689b08e2325440d3894e8e1f06d40d489b88c7b06c40da894e8b4b25740d789a88b27083c058444b8a7208440bc43678c7a261c387844b03420d9c2c9898486cf169401c813b05f604e418084a5060a12bc0ae804b0aaa0d9c6a282a70bc60a1c22d81048e1f112c0d0863d0b2626140ae804b0aaa0d9c6b683c7026225aa2c9c44b131206840d185928c8b04ec09e870f0e22007a31ec44b034226244c981b10b27260c2d289868897068425584af0896045409589710b26057433d836708f2259c31e838f0c8a26344c8896f1316157c4cd463d82ba0d9c095813b027a0e4c0398d49003e35141ae8291131a25bc4c5899108d618f24b3c55505b235122c9c97108960684183830112ce263c03b80731a9226dc2c982e9049e163c11a4593936e352418383010456164c4cb498f931e01bc6a48d6c931f14b41838301130e19cc11a82e9049d25c602589a312cf06844c389a51306169601d89b28897169401b8987007200ec01e81a112e212c4252840305f60c1425789671306262c4b7898f07ce26742ff828d08c6112c4cc4971818225c404149758a5a376a4b8c3c512d712ac2578477094a11744c68971132116960d084b105f612944b58975130e26d404085a500fa26dc4de840313a6163411d8ed7034235240cd89a693a704ec09e8eea937b12ac25783cd06ce0f0423b815d134a35aa4dbc13b027a1444289801e936b012c4ba89a3134f260c4d2c985034e264a4d1cedf132d25d60d089b3130d25ae4b580c1130d25ce2f9860a92e325bc779898a92d73b2c0d084ab094a12bc041807d07260f3c1e2804b08ee364422e897312e214e44d98179042225ac4e5897b13a63bcc4ec496b82ae151c4b589bf137a00ac4ba4971895e129422e84ab08ee25c44d189a51de6269c0d389d8934b274c0d389a49347268c0d389ca92e325ec0d38970936708347464973895e129422e84ab08ee26dc4da89b312e63bce23584470236208a6f8c53d1be1351e2a98d469de314cc0e685729ddf19246794eed834a0172225c26d08962452770c555095612bc0278ee09bab013c6ea4ee1872219ec23c49e1935606cc4f049af935e06b44e04edf802600542a78ede99fb15d42ad8301060a14b47708cfd0bae0a9a654c3a51951381e08f846b1c0d3bae2818505003d3b2e29b803d07963b2a322c64513153ba6309834e9dcf15546b64ee585b217741534367827604f41ad803d003d0356655861b01aa0d9a771c5b50c153b860ae8edf8a5a0c1425785750a2e17c42f585a68abf111c2af4edd9b0e34ec4bc4ec385f60c147068ec3008a0a2276dc2fb060a) (ReplayFast.packedGroup 6 0xeac52f49db85c6276a05bc00f000a02da4dac0e314450ffe1ff89b4977706cc0d28bba9a072f541cd8bde986328d451783991461304e25684a308bd2f36192860e977f0bf417a82868167005c00480b2819f033c07f4b7182b62dc25d7c4d50c1d2eae18c8d0281d710f40754ba7897612e43b04b878766304a108c211173d2dce09487da96e3057c10a48f9897212dc47c4a238882288a3dac4b9096e1ed243ac4bb097212dc43a472d897212dc39645bb864a16ec3074b6f85c604da51dc0a3003d03ae12c80ea944709640684a15986231041d38a56942314dc1b949b58a6e26d24d8c04d007601fa13cc2791361283650a8a231422069c0d98a0c944728540da81ab1419284650881ad16dd285650a8a23034606bc5064a23975e069451d4a15970e2dcc0d48a1494272e9c50981a70366288a509ca13035a2dc25d3cb9914be06945df4a2d86060be41464a1d945a2e9c5d581b5143928b65e68a35035628b25e6c1ad03522f3276dc2af02693b6602680c88dab029c36a418d85b201d42b5818c9daf004400281049bcb13346f24d41889e350473a4ab182ca2ac270bc4a51c2e000a5c0c165170136c60b2890c85530644154489781e2054a0c6c18d03c5224e6d8889711260ac44504ed5899e11720a5c0ab01da052a769c5890b7a1822767ce1b1d06181a710c315097e3882763c4cd08b5271619389c481f3133c19380ab01f13b0e0a98dfb04253afe0d38a5890fb035c43e434d82ca2b9a125c24b06993aee70d8e830c113abe0b28ad69c770c7c71d4e9d863e38a2747c20f0499172e2e5895a9d1b0b5c4ab432d8ad601a40c781e085e73a8475a8102859f0cb4167834c84cb0bcc13281fe8cc70ca43314e8986523b8a73cc329061138ce719826e9cd3034c1374e6184be0a9210ec5fb043a17f22e1c45d08be170c1bb4e598a1a144c2c74e5785ce39a2728c5bf1911392e186833c90fb036c43e4e29899a38a2724c25d054d38be18a833c9bff0b5c1524ddb89a237fa53bc0dd14ed077e0ef8ddb03c538ae2df85f69c2f15f474a4e0f865e39e26ffc5870b7a181a6d2c4d1020e182c2c185871b4937962df86069bc315c40f1494b859e08f44a5830312ad376e01d8eae9ba3084c29c8dd09bb309741844d098a6605ea2dbc25f0b6e34226e8c03b02f511962ee84651baa11ea231c37108c5373618a84bf01ba050a6dcc0491b6536c66d88903057a24926d8c2b3056e24326d7c009002201f26d3c219042a01046e44da38952100a6cfc36106b6116a6cdc3251c5516ce19785af864a0b7474d44f58b6613d42d74d91865e26026c3c00501fd360e1928a250c1d0a261448045050d35ae00780050165354651286089a930c942e684cd0c1d118e2658409095a118a408c811124a206c15d88a09a87013403f4cd7887217161b68cb48b73095c2e285b9133d27de21c89f589960db422d49858996335a32bca0313ee069c4fa40e792de0c8c09c84d31b4e195c4c280e713191cbe3978733003d338e2e384cf19c534f62e0844e9a6b034c7504ce381f631da512c2870a72271a50fc03901fd25ee1f2897a8803132c2004a0d943e28340d88a24962f338c4fd8aeb035a2c5a4bfc97f161d2df621a8b4a96db12fc69a4a0f941e2df47288a34941f283c0d681b316d934ee25f83111a6b03640a14c83930e320a507ca0f034e2872698c37b1bee010c1094d1784220a1a4e4c43f0baa16e44e44d1384ae0a8a687c11b13e533f667e81af03522b5267ec9f7034627d2671cce3035606a45014ce395e606d44fb4bb384ee0c225bbcbb3145606bc5bb4ce1980632b608e8a64991b08c4115855b16eb012c6a249e7888a2fea4f1c3110679204640882c30572225a408c811056e1f824f0c33d06220c3c42049dd8b2a2d924edc5c701ee0a2a4ecc2ff04352756250847693a70e0c23d49d1893e39824e7c32102e6171414349c5815e27124e6c4391a3d06260c4806d03c1272e18182f9050d272612d85a6938f0a1c144804502f12696265836d134a116a4e2c4d302a5039e073801e937b32346cf8308937301046de49b7864209d46e949b580860dea4d8c275061126ae3248d6093530c9c05782188af707b42bd49a7808236ba4b7c32312dd26962568400934703dc23049a186da11824cfc517131e26660c982a49327095c4be4991842e086c0f4824e931f175c2ed8516931b0c8c636498b837237622e7c54d0b9d262618b8eba8c5b00b4316419d8ac206724c2c0071a2d25662e3895893030c7c74e497f8652392a2bcc3150af125f61908e4888170eec20546f18a6237820a2c3170289150e19286f08a7b14f42a1497b806a37924bcc1c31dcd25de11f8b748c8314b43204975876234ea4b9c0331b0d25c61938e1692df133c71742098392082232bc1390cad053e18e814e8c8b14e432246358a7618d24b5c0491b6125a618f8e88889f13542274967879a360a1c7c04f071d258e0248d1292c312e421184de828b13040a2495f883a167a4aeccd108e6084a4adc1511d6a02ca07cc0f902a5256612b80fb1db1255e0c38d0c866f0c3c19b4955864e395a4a8c0a51d1d253e25d84dc929b0adc19f494b8662383a39ac5c71cb11bc62e086088dab134c0a846638b16041a32dc03b039626ca322c041042205f231ec0270a4231f20a4c03f0292))) (q (q (ReplayFast.packedGroup 6 0x16ac23a8bc28b5716ac1ce86551146071c5dc46558c460edc6f38a2a8b572ef423ac1c71bce228a010c02d0bce00845a5444b82420b12010c5e716ae179c010839d1681008601688a50bc6179c32a80210896275c4ef89ad076e074c4b2444b8bce178c016865500420e4c45281a102d205242a8862308ea29945ce811d02b637bc6688443058a09ac2258acc88eb179c2f1802d0caa00841c988a5034205a40a48551024211d41db8add02b637bc6688443058a09ac563844b87120d6c22544758c46179c2f1802d0caa00841c9835b114a06840b481490aa2286c0ad8def19a2110c162826b13e60e24225c5d508ea16ac28b42c585260b14329844b0b2e353a32acc5d189a0edc3118a72804305a42f38393052622940d0814904d214a4311802106f2110c22582c5024232b2225c6550ca61a042cb844a8b570f7422b40218042011c44c8e04805b1a0c0168393114a06840b485e30aa2179c2d589e913be04846f389bb116a25940ec8986916b0a4c0118e0513863bc44d645ab872600b42d5802d072615442af4683805a37ac2f386831bce2a1a341cdeb0bce2a540b48393005a04844b685e3153622940d082930b5600840248e05150916ae32181490bc615441bc837707ee0fbc22b85aa8c8711d471a402d9bd622942f388b503b22a2445a88a503a6179c321802d15cd190e0a48393116a00f41bc88a50bce178c0b481a1118e2da4221864289eb1a0c27a48c7914a074c2f38ae6916b22d42f38b57074a2d0245ac5e7141522961c981490aa215ca451c8a3114a30e41d08c44914b0e941db8c349147299452e839d14a9226644c8a65024e27ca44cc12902462b32441cb770352068c50d416782ce30d460883a91871216e1d88bec90af30441d88c388cfb19f45258a650752297233ec67d076e0ec460c467d98460eb4622463f8c7e29941cd8c228c7f0e5c1d28a4a82cf059c61183951889059e1be839d02cd16b65cb8b9c8b5731dc1c44435839a10d228cc0271dd9125608f846b092910d610589b882d3179c2f58b1e82cf30641cb8c34829310d40b48167029214c429985eb0bc6179c5cb8b31072e2ff433e8c3e89f32fec6178b93176e048414982690589112e2d884f91b9510d62a885190ada0e320b4c519086a05a42f38c3882d3179c2f58c030bce178c29881490a32308c1ca8bed089605a462e444b818231120b4c5e70a6615bc0b38519029215442b6853118460e540b4863f0b2e2e7401a8083022a3814701829116ea2f0a0b4c5e70bc617ac299853102ce308c0b48b9d006a2f3c6f18be882d314640b3852d0a66112c06080bb15ba310c0b48a8e8897179c29985310ade3bd40b38c2304a207d42258b9c8a3314c42f385191846179c28c8a650bce17ac0a485191806059c2b785330bc600a41cd8b9d023a317470282911dfd14660b381490ade14c429985190bd6178c2f385ab0b5a29cc50d8a3f0cfb00d4222864384d23bac6f145ad8bce178c2f585190a6614c42b7814902ce292c2d5c3a507622e4c6178bfb0252009c134816b1c0a18fc32182910b2e1a0c2d684f9182219c46e58bb68b0333fc0b544fb95b22bac0d289fa886b15b46ad436b809a33320b3c1491dea15bc298852d0a6615b42f585e30bce39d42a18de51d6e376c30384c702ce0dac27d84350b020af45c1458190b62464047842106ca15fc5468c171bba2f5a21ac425091631646228bed173a3bdc0fe8ddd086a03044f544fb89f6215c48a808f084215fc54c8c4b1bba2fd227dc2bd02ca2e2a1b5c36b11760af458f436b86d6236445c848b057a300a1b5c36506d60af445f848b18450dae1b28421085e2fda0b3c167116a232c46788c909160d9460f8bf904d22e320b3c167121224e40b2857f1749059e0b3857f120e24f40b284251ce1059e0b38365120e24f40b2848b1735059e60e8b91091636c20a4cef50ade14b4299856d0bc6179c0b388991cea150c6f28eb70c12376c43289051266231c49880dd02ca023c2bf8ab302922a0a0b3c56f0a6214b42b685e30bce059c6f28eb71bb622944418f011145059e2f385e30bd615b42968531121e0af44f385e70bc617ac2b685330a5a14c448782bd1716179c2f1856d0a5a14c448782bd02ce059477a856f0a6214b429985190bd6178c2f38c0917f6301c5e7836b0cba197c33e86830b5613ec2c083e907ca2a2c6008eb71bb92e0e0b28b89170611145c2490f8a86379475b8ddb122222dc4878f018afe31624f3c9e718053bfe61c867105262f0a4f3c9e71811128e25684a308b53bf625384e698b331646334efb81ba2ac2200c4cb08b612b420080bf08113be6265845a8f5f10943d74c0195ba31341348c008933111424c4ef7973a06bc6014d878022361a62ccc59088a30b277ac5e30a5a179c7714ef3898638c2773c4c31dcd3bae67f84f49dcf116c25384ea972f2e5c1cb8b929dc70c7c3044ee18c22113a76fc6150c153b762618c76869f0c7c30a834e9d2b184c74a4bcd8b822f32769c57d12bd2e9e25d8ba7096e1d8c2df8c890eaa3b4c3aeccd90eb93b4e25d84b70ec63a763098e9c9bbf154c1c44d038b06377a2e4c5870b92183a5e8cd0307660e9c5e8463d836618f275bc3291da52566191895886ab0c5475b40d586aa0352409cedd126612344094edd8922122c40b4a23948a) (ReplayFast.packedGroup 6 0x19520e9c03b03a50d8601e837486bf009c02f435d87f231d214ac3a5092d076e024896b1b8236ca0e3c1650401027e0068099147500b6006809f1aad006600685391da100562bf8840801b003401688c7052a00541ae81db096e25b435186490032354c26c401980321b944a6870c805b00b414a8015001a150c36583610e4e12dc26f835f1d4a109209fc5c1173d00761868e66801b106409f86cf001a1acc246869b0da50036367800d0e16071c348848d0d5100362e0801d001a25b40818ea0803300640e386a08d9f071c4b686a90d7312dc26e469b803a003448789150b9a03f209fc019027e0074006896d01fe278c35c871901b21234552423183d208ec118450b861a10be15f833a838f00b420c81c709b6142c20e8c6f168e12ec2178ea50d95071e4b68c6f0e5a1a8c21481c689e30c4419d4061835e018200cc72300320a5426f8014803313c400c8295002a12d425d84b912e226b436744f18032142c278869a910712ec6374019852a005400c81db1d3a1a8a2a1c295002a12ec0edc295002a076c20884de8a230c5c5b645038c26150a00cc5110a06135400c84d511063a521a4c23d0691220e48c81da89f713ec573424b94fe2b8c0fe8b5c810b092c04247af863e342a172c61305c91cee4418b1e8e67184c7204723852a107400a4419852a00521afc41508321c8a1adc4d50b7e040c0a941c786be0d6c0e3472f89a21632285c5110a16163a395c6131c711c86599846b16851c562688402838f134c0e3470b899e367a1a4c31d06911bee16b8d248deb12ec26f46a3897612dc3694425884a1a8a36ec4230f5d1b0e1bf840e8d5f037437d45498b82184c22744bf8b8e268a1b0c0f10e15071e05384028033163474a4015838e1b7419584d50d5e1444281801d002a00341ad801912da1cec7228c9d0dea029c397858d0afe39d43078b29160e17b41b280bb017e0f6439541c7838e1b0c39083110a92050c1ad8361098212fc3998cb50e75071e3618721062204fc2a481c70e2a03dc39d84bf02851c5609f801d001a25b407f41c7803a00340e346fb91322a92361c6fb0c2626ec04282e905a61b0c08487149377090435749ab89a6029c0a9470b86b60d8476a45498a9234d436e454993561b0c069835b0a92035c23085c70e1526e61cd8a02935b0d7c1ad858b0152328a4d5cd350dba034c487873b01ba1c2c171802d0e561abc03b8136921f0d6c1b084cd08b9192609c84d519090a2e170816f0515152639d80d90d8513ee50581a515f1112e67e84fa83a7074c0bd438d8afa167a14ac5110a16163c0ed8b65132e0e320edc5110a16163c225840d168d071e4b68104805b00b40ed83a3038e0d6c14a8b2683b70d6c0e3835d1641071e0168397075e0d7414a8b36805b071c4d58649005a243a0e3c9ab0c92243c0ed81c703a607640d0835b0bda179c5e98bcb16f62ea45f48beb006a1524682490f921e0d7459a49ab86ba2cd41c9850b0a0615cc487c35b169a0e6459246498c92243c1d283b10a22142c1ae835b0b1e30324b6c5bf122924661fe8c9c921f142c48785110b1e298a48ac35b06c23b1a487c35d121e0e5c4ff490f86b627f2324c35d06b62c9459a839b1401112e288850b06ba163c59d438d86be0d8427184e509650a561c9850b0a060d741c68295168215cc2f681a1000217cc59e8b3f166a2c4c2d183b113fe074c56d826908950a561c68397052a2d5a2a4c6491bc50a561c6839707360e4c2858503000217b42f98a0116a62d5458a85490ae606840e981c715be2bc401a82951356378a1c6c3930a16140c1ae835b16622c842b985ed034200042f98b2d165e2c9458885a30a920e944fe81c715da0a546b0864d0c620e32463c35d06b615c403d83d48b030a6c69f452989fa3b32225c529006a160422548b58096355202ec3b900b92296013811d035e017a2e7cbd11861148e29185ce90b7216c5a68b43073e2cd2451c46b08da2cfa44cc8991542111455548998892111c596485b90b62d141d18b3290b70ed41ce8b3690af0f3429886728b57131c2d54683878235d2340c3510cfb18e46ae447d99da11f232ac3c5018226c22e7c02f0b9d194e09086208c7f0094091805e8c7301146f445e38182020a2e9ccc10559146e28d8c7c8b9f0fa41b445b1876637d22d6cdef084e37da2d5c31f1dbd154602581c500fd06ee025803b037601fa27cc53b1db911d628f83991a29112e22285270b610e3623485490ba50dae1a3824882db195c0d981ad15a905a619284c71cdd059e018852902d900860d185ce8003179c45280010042071c57c40218bce008400088a502ce05a40e18bc3076228aa149c63f10ae29520b4c8a50bce0084000816710b6282a0b3cbb703862f6a000c5e700422cc42f385e302d2229401081670762000414981d3141500062f385e302d2229401085eb0002059c1cb83b1187e31341b58a728527179c2f18169114a00840b381a1088a0a4c1c685ac8527179c2f18169114a00840b3844507620684149838d84d2112a149c5e7072615441c68a1a82cf06841c98551184631740168a6500520474149885b1c0a3bc45ce402d83b22fb2000c1a1082219f40b381d303b2071c6b98467005a2fb41d48c2f172613e43298293024218e40008e04805b2edc1d48bc2804322942f3802d0042)) (q (ReplayFast.packedGroup 6 0x73c33e4191866208ec75c819080330cc417b825d04be145c00c4191866207a4115819106521a4c28b813b1bb11a4e194833103d2261c66f80188d1f01dc09a450d859a1432118c32f0461163e192858e86830ca41a044ed898613b22e4c4cd10ad07160e288b484db13442e4416784da059a0e9c53303a516e61e28d6484cb0c4c13240d580660352289c3271d8512ae0d584aa8a1b0cc42dc40af865632242c580af138a37ec4c8450581e22712239c5bf065603c41a989a108c211cc1ad42ef887a1172125c3290b1638f20fdc5911d5a195a0fcc5130a1a0e34680838d06122d94363815b15c61a4c19982f503f207ec19e86eb05de15f42bf824b0e2e02fc2688ec10dcd0bbe0ad8ae316ca2d742ce82030b3e17fc0d3808d08222d8437082ef1636075406242ef82c2056c1578269050e1bfa0fdc15b15c60ccc18485130a0a0bbc375831703f61b243478b5c85df0c24289850502c2056c2c8833f061e195c64e8ea10daa0abc14380bf0c6a16343768b4716560f945ae41f985de0cf437581f90dee167411f81a70dc11a4e289850d02ba340457a4591861e0c44362458f82c2056c743438d8a2614342c78b088667184c1848e370a2614342c88b6486130c2434f833313c61a4a184c613063e057c0b0899d071a0c22199c3330e6a0e36197869886671cd434f801306560e34199897e871b336434b43338d5631cc19986a516e2108c1c6434182be056c1a046958b823222083cec1020d002e5e6800a855b0cc4156401382d2004a1a0c58b04350cce363833306621a62199c34106660d0436382370d2a1a7c4a6869c8dcf2d745a3859916b11b1e11d83411c8a1b1c4f186f688cb0b6423246d788461bd2368c57d0b3e162c20b86cc8d7f05740ad86bd82da17cc22546bb818213ba35ac2c90e311ac6215846e8d4f1c9c53e872314f11a3e36a858c851b299408b8acc81f70c8c0b0815b01f60a3232bc30d061e1b9a28ac48d0d710d6e26a814c803705740b0815b0dd61ad400d82bf1bfe2efc373401b8dd61ad415c86e88017002c00d835a890710b4674446f898a35f21b3c5f302db05b432b8af3034a2b82151c2eb0e15004e30880131cea15f427784110b3d004e1b3800b00360a8c07e846f0a2a120c353846f0d7a035c308850d0a0a002c009868f085610b41bd8725198a2a84551839715491a3e26384e709ae042c39b4483862a120c5b6868e8907184426386b10d76123c2418e2309de10b439446bb8d6218442638e2309de1afc21684810d751ac606e8aa488df184426385bf08be11bc77e451585461ac400d800b01fa0d9c30884c7118e1b4406d8aa50906388c36b446f8c22145423746b7884e139a237c61108dd14566f285bf07f21182237c5130a0a38a46f283290b190a8e151846f05b21e1a237c4c70c22388c1b386b705d211bc36b8e2f0e3511be30884c71c46143428a85df00260e441fec8a3166a11bc5aa42a3855e0ff430884c702ba058471182a30d6f1434005801b0a2a177c0988e2b02090ff615786110016006c17a8e290e090d9e37e82af0c22002c27783fd1bca16fc77383670bf90ff626384ef08221c0c35b832b1cea05442be808d07fa1c04487c4bd07b60fb235bc6b70016006c382c10502611ade005801b0d6e040c08c46fd8dfa1adc42d810b0e09231e30884c70016006c2df8eb301fa1a6a42dc6111c85215e2df8c768dfb18442638e230e0a1e1c16c81110df91e1e3088b1e8e97109c277466f84ce33bc093866e8e6b05840af813906560c22396c12114011c9e583872383fa2b5a38cc18719b511362c589a887d70fac24e844c8e1b07c4681434989ae0b9e30884ea84630b9c1a4401983d208c411d822b19160064109470b80ea04da372c42d09dd1b4e01381a51dde3582039c07300d6007a32ac3250b823542284c507059a095c28484fd0ca9118e04f84628d9f0ca47448eb70c1a16141fa46cb8a9e35b2359c5750ab20fd2354c02300b11a8e202896315b91a8618f8ee88d37328470f455b8ab608942c081988087010c1ff837b0b7714ec307400d801a16ea348c00d1b4916e600685b881cf0034073468b801a26f2340c00d12a91956006899e8c9300344c7463b801a32da2a1c00d1971145e0068e648963003468343f5801a145a00fc00d003d0fce1d6897a856b151c29081af004e0fcc6b083f500be0ad46d48e0087eb148469943f38a8e14840d78cf681d7331428383e0818f12b46688def1b72031c0758c7b01ee09f46ae40eb8a7e03ac3248b35018e27fc1f98cd107ea0fbc59983b7018a1d2a1f9c12502522a8c31c8b1281d7031c66883ef07ea12c46f7896b1b7214fc075863901ee0fcc59a89ff10b619545b98b1287e712a46f78cd107de34641fa84b11b6a2c5c062873f0eda1dc42488d71168503ae6f78cd1095a36e42e38d5c818f003466883df07de0fcc2568def1b72012429f815b018e03ac0258543009a2bbc59c885b0d162cda063ccd1095a37bc26580491b7218ec31183f507de2cd41f984ad099636e429f854302422cec42b81db018e1cd43a14655966627fc59b81b5035a0ee457f8b1315de26dc11180c50f0d19260068cd107ba36e429f815b0aa6145c4e483888c771cd404040eb81d6007a2a1c04d0d022c4a26cc04d0c75125e0228db6884b06dc6da44198396) (q (ReplayFast.packedGroup 6 0x266c1c98059167e013c6ea8b55092e01445728023165e19845b3805f8bda2daa02cc01914122c741be803b023a04d423d87fa80a3266c0d78ae5161a01146de8d09044609dc640403b96c60894586401980963b142aa8b750662371c1538019004b0f3c1e3869c803300e40ae804b0aaa2dd4762899b1b7e2b945aa8023165e35fc00c805106fa0e5c23d88a7122605944694023804a2d6c0118a09039a2c32013c1d9161900960118a0900760f2c5a481bf0046282431183c100762d6a011c02500462d6c5aa802715ca074458e812900a6266c09a8059167e32a457b8497037a031c5864059804a008c5ad802715ca0744029813516aa2c740948531008e0efc66a8de71bae35dc1bc801115ee2d9c22181a9058a098c4b18c7301f9009e5aa811f004a008c5ad816b167e379c57b8b0d034a0efc6bb8b670aa6009c02f8b490de201640eb82691639017e012802316b605ac59f8de715ee2c340d283bf1aee2d9c0138b55076e017c3148ccf1a8e378c0eb8b1c82d7008c5ad816b0342069457b85550de21a620b5c02316b605ac57b840d16921a7c0c0c1c3161905ae5aa80271c0d008e0118af703022cfc5aa816b15ca047c31e416b804a05ac01d8b5500462bdc0c08b3f0a8a0e4c29f81b91bee2c74221865282d705ac5a4802315ee06040dfc40d167d05ae01d839307f60fe45aa8a8116be05ac57281b3023e18b20b5c3f707f600ec1b7836d00462bdc0298025008e06fc0dc8011026a1a3407f40238046189c2cb8d5e804700ec1c980230a322b92011c02302d60092011c03b0726009458e82b5161a2b940e480231502082c1418b670a3a12aa0e4c6270b2e3532011c023072607167648b54837f06fc58641b9837218e20dfc025008e266c0df81b503662c744c58ae4837f060459f854500760e4c012804713362d540df8b1d13162b9408f8d110cca0d7a0dfc025025218f4572853f036e269c30c8a8116be008c28d418183022d8a0c1c1a10c6e2c320c0c03b077a2d2458689830cf905ee0278d62807700ec1578563004a35dc2fc403b804a2c7401d8ae502d705540e48b0c80772c7401d8af702d606fc586403b963a05ec01d80251aee2d9c28e85471c0219d42cb818082f705ac58681d514120eec5aa416b82d62bdc0bd8a09030600ec0e28b548307045431e82d90ce22cfa0b5c17b1412009c01d80251aee2d9c28e816b022a2d541dd8d291c0105ae586817b1412009c01d80251aee2d9c28e856316aa0eec70081830cee0a442fa8ccf068e0bb40b541c58776047c3ed417b804a3554095804d167e2c342f18698807700940d0803b163a055457281b3034e28240e28af682ab14fc31c403b8342009402381b5036206ac5048ae515ee00ec29f8def01ee05ea018c55b16c500ae026869c804b2c340128b5b155a266c5aa802b14120eec0188b3f02aa2c740e083c915ca01246f8842516ce2bdc28e81ad0c5d0f260128b5b161a00c459f8155163a07045aa802b14120eec5568521036618ba1c0c63716c507062a38af716c6013c0df863682ab00c459f802516b62d540158a0907762c3455681b502aa2b9415a866f15ee0a445b18225195d05560128b5b16aa00ac50481b500622cfc1dd8b0d155a266c2128af70a8e102c15586791b1234bc1e44031955a2d540158a09004a2d6c1dd837d0a8a00c458e81b50c7e189c67a88a3070100c60128b5b0a8a2ab45aa802b14120eec586803115ca01246f88b67089219a2018c1250c7900ae5aa802b15ca00c459f802516b615142dc8521161a055433586790ace069c3104155804a2d6c2a28d1080632d540158ae50b722c340128b5b155a00c40d081c103aa2bdc6d58b1c80632d540158ae5155a00945ad803d0b720f040188b1d0362334c2a084d88063013404085210062055406585c7034e19ce6608af68b8f1b8c16c861b0ce219dc7008af68b7300945ad83a3076a2cfc5a481bb8b722d8a015cb55161a00945ad802b07460ed459f8419169100ae5aa8b0d00562cfc20c83c1037500ae586865b16be00945ad802b09e716645a441bb961a196c01e853f039605ec4d38def19a2132c20385c7182500ae0128b5b0a8a14fc58681cb134e2a0455683cb018206ec57b815700550f265b38b5f04cf17fc5b5405199822cfa012cb0d0a6200940288a08839b14c4028c3cd0ce62d8a012cb55155a00940928051079206840eb81cd03862c74572826700b32bdc02c86290c4e333c2cb816b09e606021e4c53107922d2420686968d3f14c41e4c3c91ab22d8a028caad16aa04940128053025e01440d081d703862c7457b8dfd00b101460298b55018e2b9434f8af700a206942a983bf0fb61bc41db8b488d3f155402786f10d3b2cfc34cc40d1691031e002805316aa10d4063805108f6228c2aa87510de20312063c43513660df42a983bf1bae1bc46f780c719b91a5e66a8b3e8d270ec45aa46258c4a2d52333cb5507262cbc3498b3f04f618862fb8af684f715140d081a703562b9458e865b06a22d7c5b384451a221884333811b19562ab4291827b1502082c6d64693878a2d242fb8af7034e2b9432d867d8b322d7a2fbcd7b16c511d62a284750cea33d4688452d8a3e07540e08b1d09562bda000c5f7000217f213ec32b175d097e297852d0c0d08ae13e8dc8807700ec6e741cf86a2) (ReplayFast.packedGroup 6 0x1b4a0dec583006506ee19584d50b9506e6263860e836f038401641af87f228420c1c2dd1d3a04020c0c1ef011505fe0228d0882d707a411a416185fa32420afce451d4a14a473a415d883a166a0adc9e310bd04a60b28ae2821f043c09487c901ba2072094c0d701b621ba087c8531002036448840258b463672005c00b004901ce005807281f7002c35940e780161b3a06fc00b08c503560058508805b002c016409f8016027a006c00b0019031e00586908123002c28640618016039a02fc00b0c910176005863a80b7002c2a140598016145a028c00b0d0100ce00583f4803f002c00f4029809208aa013c4c91a41002e005838c8037285c00d8bc5034a299a00dc1b3034e289a005c3330015004e35e84fa8017006c005801306120cf4187830d067e0abc014895f18de15f425b80270dde195c2df80fa8053163c383401b8016004c00d833d12be0c4436c401b8afa002c72c8b6519b2002c009803300b2104472c830902be058402880bb132e07e437380291cf2179c2f685f30dbe006c58d40518016014419e405993c61b6419e84df06160c3425a84b706a62f34381400b80660c24009871d083a167c00586f50d91002e2be80270dd615fc38b832b09aa09f4053800a806700cc02c80130e390166019830900b2257c72286eb0afe3a9438b40598066220c364405182be056c185859106221b4410d403380b2004c01989e30db100ce02c830900a200cc19e896106221b3202cc3091c8a01460fd833c809716fc4fb403b85c6195201ac72f0c15009e0af815b014a009a019c0a9068100ae4f681fd14dd00a60ae815b0d7e13ea013c32704350096309831f0d21008e268860e804318446c9401980322d6c0118b2f00420ebc5aa4021804e0094011801907aa0082012cb0d00462cbc0138a090052009400c8b5b16aa00cc2a0854703822bdc5b18b1d044a013c0cd8983025206dc5af8ae50b6200ac314403396aa00645ad802500462cbc28f8d33004e2824012801916b6008c597811f0b6100c605982f2804f2c3400c8b5b00622d7c2798025004200645ad8023004e2cba018c65b15ca2d8c6bd8af700322d6c2a38023165e00d4012826716ce11f45aa4027878a2d5423a8b3e804b2c34010802300322d6c0128af7035a199c504402580322d6c0128ae5036617dc504402583420e040d0801916b6266c0078005009628240da8b1d041200941038030804b08240ba817904ea13f427f8cc9033207cc2c0402180422824012899b034200645ad8b0d036a2c740d68af703662b945b58b630306089472a800506d60a6414d82091ba500960128023165e0084504802900322d6c33c82ab004e01745a44027804e2a0400c8b5b00462cbc0108a09005219dc655810f07c62c3405f8430804f00845048679055637ca012c023165e00645ad851f1a2a159c59f801916b6151c33940218042037c57b402180322d6c0128ae5161a196c5af8021167e1064279402180462cbc0128ae500322d6c586865b16be008454085230cb233d42a38d1116a900860128ae500322d6c0108b0d0342008c5978027167e09ec5aa4021804a2b940108b5f0cb62c32013c9b101762c32010c02515ca00645ad8599161a2d240e58020804b00645ad81a7004a19dc0134025804a2cfc0268b0d00462cbc00c8b5b195606ec5a48cf1150200dc05d852d00fd00ae6678455195615fc087402780462cbc28f8e00804b00645ad8b0d00462cbc2968b0d00322d6c0d3840d16920086060876c803301445048027161a00ec5568019025600946aa85e3005500660198ae500b20144504801915ee2c745aa805b078e008459f405b80662b9400c8af7163a068c02c8027112900ee00c8af700662b9402c8023165e00ec58e81a30c4900ce5aa80330a9e2d8a019c0511412074c131805900462cbc01981d106a22ab45b3889912e613d432f4033818e2c740288a09079e2d2402c8023165e016c5568033024e017c5b3841d0931016e58e801915ee014450480270d122cfc2a6805900462cbc6fd8b67088a194a012c051004a282202cc0511412008c597839316aa0e5c6ad8b3e804f01440138a0880a306fc00c8af700462cbc014805100b2193c15581c480b3006457b81a902fd01460118693165d00660c0805102d6037c5048023165e006455680330aaa2c3402d86290c5632ac6678cc700b22c740308ae51de20e4c1e18b55167e111c24a4061835e0c1202dc023165e1a4c02d4051961a00645568023165e037c5048b49075a014458e806115ca05ac019843515020f9c02d86291956187c1b4809109ee0352028c0df1412008c59783ad02d60064556803300b618a4655897300a105ae06f8a090032045c55640df8bee2c3200cc01908ce037c0dc8a0881bf05ac5a48023165e00a41d681bd15ca07446fd8b1d16ce0474293805b0c5232ac1b483e507ce2d7c06f8a80837b05ac5a481bd037f00ec58e41bd80462cbc29583ad005206bc45286291956333c1f9836919e62d7c1f181f51a6e2d8a0b5c019037a0f0c0b541bd96aa0064233838f114506e66b9816b91462d5202cc023165e17c45aa897516cd01462f88b668033006401dc5f316d50066028801914122c742aa803b1baa066459f811d00b206bc57280c79de22c3202cc023165e0e6c45384650fb5014600c8a09163a))))) (q (q (q (ReplayFast.packedGroup 6 0x132e22387da86831cf404787408573091c3d742a789960a9c4b0815d0682043448f888310c20ae463784b70a050ae615c82691201140e4b7892a868324ec16283411c8a336446b42a782162584265850302ba24ec4b0815d1c96245c4ac82a7128e123426e4503821605741a0c34118dd132e4b0815d05e2042c084892c896b0c74713442f8996140a182c30510b2036c43d43f58476320a1bec1ef053d00c6197803085e30c7c39541ed86260b040b281c703fe0234178856882bb25840f6850d102a31bc25d84b70f96207c1958ce310060c342df83530afa33640ae83390fd2158c15783cb0bf107b60f6837d12c2336429341ed92c20fd41be852103da0c3c25a8ce30a2a23520f6c96107ea0df40f68521085e15b428a85188adb338c15c833a885f0d5c25a842f19b222e215cc2bf0571148672283f48a33042449544b5861e0c3445c437d92c2143429085dd083a31bc24d837d081d0fd625a89610ec2049c28684b507e9049e25d812709b912d64b08883096a042443044b592c215b40f68c6f096a21d421c85bf0b92116c023851919b220ea28cc33103d208ec1948c830a3115b64b0850d1106219a15cc2b91201156e3098d9a8a1b156c2868c6e81670cac26a8c9d1d6a3a8471480b280633a742d780308a87150c6c145699cd20d6a03cc2d7047e061c03c8de0824f31ac18881270675159e66c88328ab739dc0f6454d82ca2ad20f6c1ed18de3a7447c44cb85fa2892258c0bf161d1266258849884eb132c13a428185022eca2a3c47f0d71060e1748182827f0b8c09f454587ee0b122a1c3310d69035619880d48a5b130c34d452787ee1de20f6c41d03da149c29684df097223e4671850b11c114b63fb852b8972137a293c4df0a4712ec25c884883db258447841eb83d607b41f04521902a042448f425984b2028407f451f897212dc40f451d8fc605143e140d981b22422059cd9b0166040a28dc059190d01162f781de808305f4022804106b5145e2f4847a806300c464e44a38bd211e21fbc3f70a2e128c7124519895603f228bc4a313b90a766ea829d08f5143674e87b4842b33444ae8214837f152c0df45098c06161470c44f78606034425844f583d6022a212c5ff084913ce0268e4689b334744f789fb024e2802255c13b0c8d128e30983f68433086429c82128933007c055808a892f0eec1d78a42892b0f4401e83d686af17741ab4433883a10ca006c4d100190fde1fb8ba718dd11f621c84cd065216fc2e483531912384a23ac4bb096e21a2232c93310ca3734482443388662d0a231c10106022aba22ac75f0f6237343c9444d8dba2df2223c447089a0e644dc444d966e0ecc4ff444796422c9c1d389fc888b00f4023812e84f70ca42de827a86030c043b1874f01ae1e5a21acdef1cbe086a0a9c327003e02ac0768152884b086410b8045096110661938c6c881707846fb83d487ef31cc1fb840b19c616fc4e68c6f09721e54285874c879713542ec83cb01cd102e63984038f6a31ba1fbcc7307eb25843d343f3894237121f2c4b101150f3e2b4856d00650f2e2ea85e107250f26601811f147d0f1e21f8478877b09f42c4858503b208dc0194393867e09f211bc43f0b4d08ce16f823702de01a411940ab813602aa12ec25d1cf10df61be847a871b179422742db85b616bc2e085030e6608345df4385803e274c2f4836e87030e0c1e9431b8c260c6a1b7c07302690cb60b78c87042e17fc4e5400b85d23a8407084d5194a002c196809c86d700440028102859315a416442ad83260ab21b4cde51c56160c02f435f9d3e13ba1acc3291c510a9e25b84b9128d02ae055801e8423135407785c105c62f34108835a853f0cc41668257054e0a7c68640e9887a03a21abc2cd1b8d0d0625d84b910ed0cfe2c4858500650cce16b85c11325052e193814a86170ba464a430981a2007a0e0c1c10c350c1606b80d912350bce19786a085930e141ea42c5858a1e32163c2570592255a162c2c5058e0bca057c1e9015e08dc22642f38f56392c3cc42c7858e0b14309831d0f320c243be8305047a0bca184c32f04721a12074c0e90b890c161978684858f0b143cc8765062a0b1c19e87aa858f1d9416282c70f310bce3b78ebb06990bb630a8e24858f3a746e687ba858b0b1c16282ed0efa31cc4b087b685db0b142a48cd90f550b1616282c782d21ef2162c8830ec90ad611c82ab85ba2eaa14dc6171c710a662e480d302850a46194866306e6284429d8608839314ec1b941c1838207220ecc5d90baa00ca0e4c1c903b20a444f1871e852307641488e9d0e710a460ec86ad0392076414886c10a221bcc08482451c761c4a148c1c903b2373438486ad03b2324c37c427b8b12183a0e4c1c103b21b6c0e48ea50d5907260e081d903921cc213bcedb067d02b60318134813b0274056801e805b00b464e427586da10a4251840284d30c3419d41c1883a0702133c41d09c1010e19584d500860d6c023863506f614dc13e4223848a0b1a104c4d703f5044e14b8112840f0f7401941fb898e185427541f98b9a32220ecc1d91d4507ce30884e683b310440e041d58c22198a0e9c389071613f4002837683a30ddc77941cd86ea0dcc0028dc2839715f42d4827c83930d5c1ac8417081d071626286b68387131465e41c186ae0d6420741bf852e) (ReplayFast.packedGroup 6 0x7642fc85630b39025e08a8c93002a134405682df0b822f342c18587012e249408889431392086201dc041014602b406381df0c2616bc17e803a818f0b9447b40a38082051c05182410e65028e08a80ad002a2434752831310da028c06389251126095408889431b9a25042e480d30281031e05680a3022a005419880c701be0bdc77280e512c636b40ba81771d06346c7068405000a13f421483910b9e24da072c90d1d5e228206fc8a109a2243473e82d902ca2de4752886d062637344a085bf06a609b45bf857d0b0609ac0ff805f1562079c15480e4818f02b448680a31142059408a80151d4a21b406381070c0a1804079817502ee3844004800501be03d2083c1cb01eb37344a040f385ee0b6419888a1022a0054752886d0c0a18046e6894101ea100449b83710aca2b842f389990ae5031e48682d9066222840b28ea510da0c4c6e689410b7e0d4c136857d0b06080c0ff805f011a079c2fc827512f21b2c11a40a3815a045400a890d01462494063897705f23a94436811102fa250a063c0ad022a005405189251d4a21b4268890d018e258c08889431b9a25042df8e30818f08fc03a82eb022a0054752886d09a203cc0f2856f0ad6041c06385ff0b06179c0198111128608dc181817d9b9a250407285c8814708fc03a82eb09a2061c16a818d03ba15bc4b1817d014602d438685750aee102205ac0b50065051e02080ad11ee0c7c30982e90e56387475d88e711da22441598c9a81eb10a44d2404180821fbc05688cf1166090471d80f48083051c020819704820aaa0cbc04103da051c0cb8253821223b20cbc031025313442ad404183da051c18f804104820cbc0948e9d0c260ae425a8ebb0202065c0848902832f065c4178dcd1151065e43e8ab082530cbc120831f0062201465387d11d3a184c15c882502021f8475d8efa8083051c02081290ffa329c74e810111ce165442780d7156d04a63fe81470082329c12381290306239c2ca8aa9109d04a63fe8e9d04a501060a381290082184c6a08b088253051c18f8247032e0d1c75d88e70b2a04a44484197828e07b40208247005a3a8464e80bb1d3a0dac0cb844b1121094e08088e70b2a224443e82c1157507b61788147815a206c0e38147015a206c47b810b06ae250a0efc0ad11ed051e056881b028e071e0848924828f02b4486881b04ca051c43680d70bba071c47b8145127a376c0ef88a102ee059454e8ae3020237942d28d5283bf134419882d7047e061c15282f70c16031c2b581de838f1774056890d10da035c18988f70662051449e86fb0a2222844a082c1038e16fc0a0851713ee094c2e94147815a243440d85dd11ee0cac18986fb11420b040f681470afe034c4d5893c84cb206c08589428083010447d4219806607642b585f8838f035c0b281c7153d07de16685c104ae017c2a140ad815a27820e5c2d91bb60da20a0c14104de09c40fe81f704c9071e7088ad881cb039402e809f1add02b6056832b19b21b5446c414783da05940a3400d8b0e00320a3c1cb04e502b64f08eab066a0f8c00a80ad01eb042446240ad9d560cd41f1801509aa22cc04b850b117d025e12b85c1059a0b1c6c1404187b6213a016c32b09aa39ec0204015802a24f466c88d91c8a278c43c40158062005429a802d11ee064411d81e91c8a21b41948147128602b40e38941099a172428c847d01ca03d47268213012e0e141ac40ad847607a419485c105c626d40568c8b043215f42c281d90bf2158c72e40ad815a01620e3c925121a224c18a82551c420374719414782222492016c8f71142233c016892505da21b41a08317098215fc2cf8421126e051c0e3807701a62dbc48642ed9d423ab40698e85121900b6467857f005a21b41a083170407000c0e382ed040500560188535002a0ce428d8e4513c620bc0c884ca8a373914278882f032225344314339802a391428d40158672278c00a43399d5a00b444983370a420ce2016cea101c200b4031856985b204d229ac51d0061148618688be8a3b0bac03a81348a37278c4274233936a08ca00ac0151d51132e15b88628827018c00f4233847607a411940f380c63ac2071c0e301e6007a119c2330a350f6e0a288b28683233c047886c85db24340f38325053d05c60b8801e821f0f6c20986c2816b0cc40c382d700be398201fc2f903de256a018c031007e0c7c30987531c4e1ff2059c23b191500fe01887530062206c66c87ef1c8a278c3e84031821e00c4176861513b900c6018803f0a3a1fda01fc0311d3a05a44b485ab0a6a14a430a831f098e382c6c08041008600fc1b5872b1c4602cc65f83911c3a120c0408d6d02da132a018c3ed0e9a0fb401880b502d23a74290834102021f043f28a770fd514861f68031028a1cf2018c03107db185471b410f821e148440a87e70afe15a47598817193a12f404683db082e0fb22b4c1450f8d149e15887c48a4314843088ee11cea16f42c685750c222d92290c33d19b20c443e0410f8a421844087874c8a43393c290881513c61f2a290c611021d1466194860f1a92369a286cc1518820ec452c44639db23312087c97f021d09760f4833104b9043e4ee83291c5205a423181e9098e388c1948e2902d218343058535047634c43728101155e2cc408783650842208c1ed86c28a071f1c40b80dd0ffd)) (q (ReplayFast.packedGroup 6 0x1744b088c880bb25840fb81330f4e017407b81f70266241c0168e731d42327449c8095036e018c100851d026a226c0da81651262122c56f420180ba3a8464e81b700c604cc0fb82010ad2247a100c13303ee044449d41f792c23364099877900ba33640998e731d42327406981b7011a02540318201026a0abc0da820304d203dc45d81f7116d080e46a88d1096e122c26e420184021054295820180ba39cc66c813311aa151c46b41f78972107c1b2848b07d506d675080e11d6a274c1c2838c831f0abc19d4133831e04cc02e847302ea1ea20c7c05d08e6336409981750ef506262b882eb031104ce752805d80ba220c0fb405d91060174100884680bb220c02e409985b204ca02ec201036a099c4b0886701321074637849b081e11ac435805d10ca0e8c0c742019106336407b8e4b1065017603b836d0852335c1e9838300b906d60da847518dd037606e8c6a836b220c66c81b4824b232c44e8165024907fe16c82a90662392400f41f78eba1d520f3c07b0ae2078465783d4839704fc42341c799b21dd20c7c41d0b4103de13180ef001a063c07b82e30261063e0068ead031e220c0dac1751079063e66c888302ea21a40068c930ec505161e785f8827b19c46a2855507ad04a612b8e6d01c6049e09e837c814b3514117400d801a098c07781290476320c006826301de04a411d81e90496063c0c68127014a25bc64381450a8e071a0a2c15d01fe203c4a687de824f06d40a28111024d06d60ae89611041063e0068263056a03ba094c18d0252077c0c7896f0a3e137a0c7c1df03ce137a094c695001b098c077800d0252063c2e0827d02720c941988257059a0a1c67c853903ed063e4b08145854e05740e5818e8253098c07785b3001a05142e083250252095c16681b5058e271a0dac26301de16cc00681450252095c2e08325059a0a1c1988539179a3524252829f1a26087c1148be708fe06d20fbc0d5059a095c2e08325016a271a094c2a702ba072c0fb81ff024f1b5c3e2400d82520034093896f040233640ba87ea840305d440b41ff822233643f641f783b22062093c129001a049c66c88830f81049e44187c6801b1344006826301de0c942e080230b0607dc094812712de07bc084851519b2230a0f7c10902ea2482093c4d1001a098c07783250b82008c2c181f7025207bc0938cd9021220d20f7c1091106217204cc1ef07be026404541ed885233aa006c4fd09fe00320f5c4db0865079e25d84b90f950516153815d031e1f3c0a287ec8317062c2b581e283cb0e8461b409199f202420efc4230e99077628084fd0bbd076608888068397044440541c7822220320dac2a712c2207a0d5cca7058906a60378412831f0a9c41040ff854e2062077c0ef035203fc0c741a981de1e0207fce4501de03fc0c7c883108503fe077818f005a1e047528e731d42327447188f9036e018c07f88e508fe137207fc13505d60a7444480ff02d903be0c780ef05b606a40208096835306a43b9812913121e220d4c54902ea04fa0b1ce9d0f1504fe74e884a81df063c077813f12a21a542918c6e827f03bc0c7813f097e276c4b580751d7904fe09f816282df034c6354163832e31ba09fcead031d03be0c782e3027e03bc0b185450f161d5c23f894e82c703bc108818e81df063c17180ef027f03dc09840ef81de09342e08b0b0f0a1d5c0b78c6b08921e2a077c18f0ee603bc2e0813f06b609f40b1808d0afa08020cbc4bb096e212a0c7c18f032e3a740ba88e2832f063c3f888dd054e063c66c8c6f115612dc64485bf11c5063e0c6818f0323220c3e1418f831a25bc0ba87f8831b0a9c2688ed3179905f623f87cc82eb12dc637416f974e13720a3c5d70b6d04de09b82830bf90506037812b0611049656e8e830d45041e2028cdd06e2081a051c0f30145037e06f8107035606d45134107978a06a453340ff8be613ea079c0f3092e1432079c3a9076a0edc52340e5969e28140928aa681bf301451e81ad1761031e552811f13dd02e652c8a1507462932051ca2314ad01c6023837680cf298462781ad1781019627e838880b301c4033801e8077134474a40158076031c01d8015048a037c7168613002b039406f8015022a00ec03281e90476016405c80a301e620442e08c8705c20a2c12c897c8147029426a844f190e144a02cc06501ca037c00a81150076028c0798059102103ce07280a3002a071c08484f110c501662e0823b03d20ca40b78c8705c20a2c0508bbf0956016407f4065802a039412940599a921734121832d12fa016412d8065067e063c73140e581be00ec1fa82230076037c19985c10652095c1668287139e0a2400a80a301ca23dc16189e3105d039657d8329041a082c1a98b1914f60dec58883e910f2039449e40df8076037c12282f30076037c12280151c76094a06fc015014603cc083810901bd041e0c8803a81bf240c43180df125d02262598509011103d60f584b281e723dc00a850b11cd039669d894881bf13042bc4015802a00ec063ce45065202a42c580b306a61a5442788e71b9a23f200ac03b00620054056c2450e65028e722803a812f0b7418f85af0b8210ba020c6131c3900ee056803b119e184c71b88b28077028c0208115015a00ec649801509a2025c17185c1179a360c2be85830b0e095c49281111286) (q (ReplayFast.packedGroup 6 0x16c03982d9001a132471f8079007e00341988467193a35046b581bb00ba094203cc05118e2026c008836e80e7184402d405d85b20cc40c3807b0ae208d46c6840a80b7002c3cd805b1b22003202dce4b00810036006804b1d4e39cc4718c9d011a18442778e7506be10442be890f11c1016630880e6805b03c416c8130801b0034025832b1c120cd43088e751d1e2c3a006c785001a00b4025400d8f0a012c1318615029e0032025c00b0f1d010600587ac805b185474f8ce8801b0c6c0f38e3e8017002c07b8695005a0104005800d01de044405686d70f410106020800b001a03bc08880ad0eb600b6005800d01ee016402e80e88017220c0058041005a01640258e7710a1012e005804100b200b409d80b30acd00b644180410eb2002e133804100b2002c197831f005a02b409d80b30482184c74e82b91d760404025848d00b6035c55c405b90562e0441e404b8082012c03c8b811b9a1f72025c7bf17021f02016c00b0c26016418f8e0f04ce012c74e802d00b6151475d8355008201ca03ccdcd0fd501ce08087410e7e0c042a6405b890e03e2016c05900160c7c3098e0f1d3a012c133804100b600b46ed854502ee01cc246883d069a20aa039c7bf069a1f0202dc48702f900b6016805b0f9d012e039800b9106002c03c804b061a02b4053404b80f202b400582670082012c25d8315015e036414c84bb015a15e440c40d9897602b402080d9028502be056848703b101e60058267015e01e407f82c5024a03740b785c8824b02bc0058079061a029e02080a7067503fe03c848702221d1a03cc0ef110601e2057c267024a02bc2df8127058a03fc4fb874909221e92093c4870e910496005809901dd012e3e384870095002e441800a81bb12ec2bc80dd0e9d03e623f874e815f1d2424687a88017099c0208059001602b409d80b301f2012c28580ae8097012c43540f984ce121c07c400b80b20cc41338041001603bc162815d0bba049421c85c90b7e27dc77c80471aa603f46608d8a824b0104092848d0ec50496020873c809705743e3848d0922012c434400b84ce0104243800b1c961f1a005c267090a11fc020800b05b2392c194886910ca16fc1a985890b0a017c6d0814481f301040568059027602cc3e084d101f21f1c18f8241129639f475787be81f302b40208059027602cc057ccd90f81029e15f852680f30444020875a80e70c7c02c832f001608e4774404180e60634039802d014e31cc03c8041038d029e053807900e6010474e8790814f01e4039804102ea1e5a03cc0790a1601ca03cc07900e600b42698ed31d2901e6053807903de01ca03cc079014f0cac769835280f302bc02c80730082045401684d312e2029c133848d102610a403c841d024902be03985150f5101ce0af8073015e3a740ba874e815f01cc3a480af19b21d02057c07300b202bc3a681330a550266088879c80e70164005830b00e6084405789610f2901ce131805900160c9c07784d5063609ec0578111024e16fc078814d01f20d4c230809b1a3e1614322820f1ace10f421d8033079e01cc0a98189032a0264574876a824f002c02c80af080503be00580ad0a89012e025886480b303bc094835500b2049c0948163088603bc28581ca80b3049c094816301de142c09d81e1021605c402c88ef083a1244270417183c203bc28588f482c703bc63784b7032e078428588f28253049c0568191027602b40f087f502ea1fe466c8e510fc50166053842900b1049e09381290a8a1dcc63784b719b2058a094cc6f096e2e9c3c5812902161d0a0b1c1630f0904a6282800a824f25843c440e986420b2c093812904ae0a14736817080b307b41ef805880b705741fb800a80b3335c1b680e900b20e0402d41e1994e04ea0efc46d142506de16c805f0bf50536267889681b7346c708814c81b3140c06c80d701b621a20cfcd750185066624e840e831b3a9401640b38152162c19480b282bf3a9409dc15f1cee00b4056813b031a04443f9418d85e2057e056802d02be258440a415f815a003401689611c96200a09dc15d005a1fea056c41d0dea002c056800b1c8a04ec423800b047607a4125896110cd04ee7258961001604ec42a80ef00160fd4430811110ee08cc4a6882882770ca4054858b016603ba094c2cb025103fe0ae80fe826f0cc4116413383be00c202ec13b04b9010608a818c805b0454153400b80ba3a7400581330ef60174099800b01ee22ec18f82e90c2601043958b1f110a0acc461400b805a002c09b402d826604dc02e82e9063a3a4407b8613005a3274399872b0082057c05d81990e7621fa09bc133026e01744c0832f1b9a20c209bc05d13020cbc0774133826e04cc005c0f7005a0174309831d05d2136c04281e7001504de09b813311061d8a09bc1b70266017407b81e70c260ba418f89810e560214197807b193e15c4634813703c23b5c0cf41e78c260ba418f802d193a39fc73a872b010a0cbc1ff81e6836f04cc0db805d063a0ba407b84db0c2600b4042800b801611320dbc0f7026606dc2458454836f04cc0f541b584c21a2a099c133036a017417480f7063e184c0208e911d762b9c0b2888e826704cc24581b500ba0ba407b831f0c2601047488ebb0d1e2b9c0b2888c836b0174174831f1d2203ba099c05d0c262d5a02ec1f70266) (ReplayFast.packedGroup 6 0x3a7416889450222016a0adc16911bd054e4f180aa825b0cd4096800b02a3142c0a8412d8c2204b464e84b109dd05460a781691222241469d80ab02a2336445b41519c9e05a43c9414186e628440a0414d88da28a2073c0c7001502ae3af80ab098e0d24438814d0222016c17880e710c9053e30885bf1bca14b4773835d09dd05363e480ab098e0d24085887081bb131c1a482f11b0900b67278ea70059016e06e891d029a016a06ec79f01ba0fb447441418b7a008202dc14100b5053619e830d062223fc756885e828303740a0842b0f3d050606e843119b22304727815a80b7202406e810b00b6249a07bc37709f20dd2053c0f70007029c025800305e5029e05389e3008104b669e80508173053400540a980c60502049c093017202a40968a4e829b040426c414b898e0052023c1d11de6011c76e414382862af456283af1585050e0a18ac9072e2b020a1c3a3028505161b98a110b75050e1cc8abe8277161c0de405b89ae016a09bc4bd086d04ce51c811f17fd04b605c839f14bd035e56e8bbb1d7e288205cc09301520ed41ce8a5081530ee41db81e4812702e450a83bb074a30ca017c015015200bc11d8595025100be049823b0b2a07d401740938476165406b8b2a805f030405d8b4714fe00bc1f380930c6619746788b590d1203ba094cb51023e281a093cb5102422c6a092c4a11b75046e72f86b081af3a8c215842d19a202fc06080a91c9e035c06380470c3a31d42298377098613fc03d84e3015a086c17d8321096603f400b83e08153035c00584e901ae002c21580a90b162742087cb4d08d611b461d410585ea2762063c0c7022e046c50040d7802a035c07fc42d1d45035e06b801481eb332c0088005026a04bc171810481e714ec0dc40d79c9e035c073c4c702d20d2402c40d781ae091411d82431116159420d85a081af025c11d824504ee23ba057cea3002902b618380f4812f00543088096814b13146d184e8812f1aec00a409180c601bc05e83e5035101e63088e2880771324006810e806b0c7414d40238ba201e2000c0010c2202b2000c75500461f0401a8831106e000415782e304d220ca000c0ad09de10b441c803b000202360608134800320e400088270aca2fc45e7852f056e15cc0468834807701d4175823f054628dc0008bed076235dc5ed403580461f044c0832f1061008e056803509ae008c0fd8836806b042c41f40238046142c419402382d202b2001c123024a00d40118241014a00ec00180971b22028c07f82bb01d20cbc18c825701220a1a04bc241047202bc05280350046025c059816501ae0d145c540d7806a0cbc74d40978c260c6401a8d8e8077090411c857d0076039a01ac241047202bc01182dd014a02cc0b282d305d203dc05180a701ae060c54e4023848208e41978097068e0d0c29e80a50046000c7718e830a7209e40f88034804715f401140978472025c70d8e83048203cc011c0e7063e008a079c097048202cc11c8e1b1b5a384474180f3180e2b4c1358c6681e703cc09680a2812f08e404b4125802a012a091c123048e08f40254123847a091c2638615063e0b3c3c18111021f388c16240ff81660b0405240e792d2039c2bf80ae81f326bc4a940f7816603a40258ea101a6184c1188e25014a3a1405740f381e60d1c58340f3963228140918aa681e30f3401e837881c311240b3866d01c103be2068b3a80632d342358b368017002c01840ed80160a52074c00b0f45039e00587b881c3002c24940dd801624a206cc00b126d02ce005879a815f002c3bf40ad80162102055c00b10e5029e0058766814b002c3b840a380161d4a04ec00b0f65026e6298c23073230e203dca0b023e2d5a03cc19908e1017626b81c280b7131c0f940158016005202cc00b002a336400ec01d00f2131c30884ef085613ac253842d00ba016445e8dcd11b50166263861109de10ac27584a7085a01740398eb700b2277411d807b011a244c02d82b1124d01e6263861109de13ac215842d094e01740398078811b141c16c81b70bb6064c2a7813680f70ca414881e904761834035829280f318440344073871635d476b812e80d701d405e8dd080d32d5c2358b4080bb16fc70a8de4803b017441f8859109a08ec00e882d098e016403a82eb0315017630884ef085a10ac088805d1076043c41c405d8c2213bc216842b0822131c194805904f61834283857d0b36158c0db8861021e217a02dc4f110e10146005800d058a00b426a83490f361dfc0058ea101c2003416284d506923274028809d066e0abc15e813500d21dc2028c00b1d561ee2021c3fb1bf100fe05180f3007e14341d68c1a807f0ee45c3402d801a0b141e5800d058a00fc0218ea1193a11ec10280e1005a02aa021c14b064e17740ff83f30136054201fc00d058a0f2c00682c5064e08141f98c6d007e274c00682c518e610c4690804a807f03b40708498805b135413d8011070e013c02680e7007e058401683bc807f135407381e904f60c9c09c8c9919860e4c0da85ef0bda089c0f18da6805b16d42ff857b00650036756805b001a3a6402d807309de3a7c02d802d00e6010c71f800d193a39d46a0803f1ad614a412880a4808701cc02d8e3f00a232ec0358042807f0bac01f40438992016402182c8807f01ec09a402d805a016c03984ef1d3e)))) (q (q (ReplayFast.packedGroup 6 0x20626b898480ef34e414b865080af02dc06240238046005430b831d1d163822011c057002a120c1208077027e216c178884d0046211202bc01509060904017814f10b60bc445788b1115a008e0ad80570286008a03bc241002a01dc241885b05e233a421588eb02ba04240054077802a120c30b83e301a6023c74580150906185c0a7809b10b60574080800b15220304063406393f6047c58a405982160b12013c2e9004d00b61f98e22804f029c0958099004e17c405985f30a59009e03b811b013235d409580a7004e0494052802d058a02a41fe402780ee046c04c8d75007a029c765802708621544162816907f60fbc1fe84a700b2018c04580a1042e02046dc8173039d022e01e81e9046a0bd41988105086a07740e7406385b2365202cc96b02cd009e03b8099007a3b2c08d8027014e04ac031802d017a03041b0837719a2085c353809f09fa14ec256843d03520604045819b145a2ba402c888082d301dc08d8d75014e10c416284c507fa17a427540998132046c013812b1ae617c423082e30bd60ff41628059127e21ac357890a8133046c03b8d750131059e12886a715d21da204cc099166e2d340738b268237216c0534099813204c40af8b2081332cd40748b2480ef01dc0688027058a046c0b382d90131059e188818e8237044416c875a81a3029c06884d700de128c1e2812481a3135c27784eb078a2752054c5e909dd01be26b806e814b00f41ba809f8986170a04acb99172a039c5c7402183ba179401085290b1a143c2ef406f88ee128428b8e22805b029c21584ef09d2129c031806f00ee131409582d90bde117c016811b014900b604f80bb01a20bf41818c8d0b2a2c22013c0a70256349c01b802d001a009c01d82c500ba350c28b402d8256132463682f71a4e02f404a81250151009e053812b1a4e00dc016800d1ad600ec162807f0a2e0f140134035876200d20b1c565006905861d9803482bf0ebc01a405580aa00d20adc41b0069054e1d6803482a30eac01a414b876e00d20a2c4890069050e2408034826f0e9c01a4133874a00d2098c3a3006904b61d0803481fb0e7c01a40f3873a00d2078c39b006903a61cc803481cf0e5c01a40e3872a00d206cc3bb0069030e1dc803481730ed401a40a588560292059c53101e100e62648d2700721a3200ec50709fa00742c640ad91b6336449f40ab875200d2051c0b302650286124802f049d026e0b480a68123123c01a40898baa0f1a040c4c5042e16b4203406b97de2f8c2cc8bf2809f158402784d70721007600a80af085a02e400e885b1ae9007600a832900f2024405c8081002a02bc194842b085a02ac05e80a1006a393c0a5802f03ea030c25484e309ea1834044806301c601ac00e81e90b2a0362044c0150122393c0b48100810302e40488039015e02f400a842d0856393c0a5802f09ae022404d8d87015a020204dc03900c6028c23b4089802a02bc05c814b09ae13ac194842b085a02ac05e802f09e63bcc04484248123005442d8015015e02e4194814b01aa182c27584a70136024206cc8f111e60d945ec409b80c601bc09884f701b1024600a80af0856002c05c814b01aa0ca43058091085a02ac01a8e4f023217c40b48143060a122404d4091802a02bc05c8329085610b405580bd029600bc073846108ba0bbc2ff84ad0122085c0058351023102ae01e80aa81cf18342758ecb1b2d02e6194801500f2039c00a80af0856393c0b481350171039e00a8e5b002a0ca403c814b002a02bc21683290856051472780c309ae00d40b485f1088e0e2c03980dd9b0e039a06ac6110029030e00a814b05cd028600a80af085a10ac727814b005e0ca42d580d5069e0bfc10a80d90186028439985ab0c2a00d400584eb09ae031c13f80fd00220e2c14940c3865202bc00a85ab005e03541a782ff0186036601780bd06a2084a067c00900220202056c101019e02b46434089805e261c0a58329002e10f404440b3823a02ca06acd2b002900fe01f83d90069034e2108034816b2c1c5828599160102ce0908a568157359c0798376814f005400140a3895a110427a801e812733446f783ef1309016e2158ea280af0dfc01a405180ae00d2025c3d7012600d2020c4470069000e02d804100a20b3412b8003064604e426a85c1179a0a1c6c18539009603541988cf90169016e0208051059a095c001832309aa32742e08d171799014607480410006135463f81090145010602d80410166000c028850b0145016e17880a6806b016c0a880d9006a05a4232815100b6053c06c405b82b6037402d809d1002027401a80ab1b9a3a7440e409d9b22184c4ee405b82d2056a01ac035025a034c653809c806b04b401a80d309a6185c711805b022206aa096c0d31d4a05443d240d382b6184422785a91d42034c26481511d660d24096800b02a624c449981371269054e01a8d8482a3054c0af8c7302a233643bb415193c602ac0ad8ea502a1057e0a8815b802a02720a8c4c70c2205440058e230259054619a8150825b18440ae815b1cea113c01685290b6a32742778e3f017a15a402d85df00321744096893482b7054c0ad415d8c2239ac17489690b560b4471f8247005e14a42de85730439056e0a7815b02ba057a0adc6111c7e053c055816908ca373471b815a82bf054c499415d8412) (ReplayFast.packedGroup 6 0x34e402b8a92801f03640618c43132a04840498b9b0366021408e843909660fbc0078377000e00140754085839a33045e080431526265406783ef05422d7c03ac0571a7100d62b1813a803b02e40a58a68800301d401a8d75003a005405f8075006a35d40008bdd003a0054042840d1881021600a800101fa2f8203fcb4d01fa2d0a00ec075002a00d40008d73003900d603a8035024201fc0b2836080ff00540954075802a0004064406580ca01d452a80f314b901d60a58133186901966228a65025a30e201ac01500fe00540468015006a021202fc015021100862d1802e802b008400a800100be046c0cf405f802a04540008aff00be030201ac001006a046c6ba4021802a02f40328075024203a401080d480eb021c076811d01ce019405e8115002a01d40a18ccb01ea037203ac0ed00ca02f400a807380e601d462981611845035600a80bd00ca0252059c10d01fd021e06a80fe80cb37ac00a81151bf2000434384ff010e02f408e8065138228d45f2813301662f7a032c11d06c601945198953026228c4059c0b303a5019608e80d9026e26fc0328bdd016704841508d2c806b02cc5ea8be5006a28d204ac09501c603640b08b2481c72d3401a8b268157046c162407f8156038a01ec03d009a0f0403f41738382192c0c24171824212b42bb859308ed000e20b800282df0004128416982421142071cb25166a038c5a140a79b32029a013c027014d00ee01d80a680df01bc053402d805a029a040c081014d013e02780a680bb017405340398072029a0b3c1c5014d03de07b80a6808f011c0534125824a029a0b2c4e9014d057e23780a682bb13b405341539de6029a0a8cedd014d053e2d680a6828f3b9c05341419dc2029a09ccd21014d04ae69180a68243135c053411d8986029a08ac42b014d043e21380a6821b1844053410989de029a07fc4eb014d03c627380a681db139405340e989c6029a073c4c9014d036e26380a6819f131405340c180022c0a055c0ab1666039c59140ab81e602ac59040bf816e02ee59980b9166d02de0798131168902ce0598bd302c228ca059c0d902be28ba056c0a709ae13b42f38d2c813f17841fe409799c204841e440919ca6029a047c28d023e343a031c04d1b1901061ea804080a7014c031408d8002154c231408b9b7205fc01f40778ce205b2031c72d00c5014e029811d00c501d606c8035185101ce05b8a64800701cc0018075063e01dc3d0885b058a04340058e97065e1e2203bc2f100eb392c3d3407381361e52032cbd303a62f7202fc1330262039c4fc8b0512ce2bf200ac42d0029016e02d8a01164a03c459a405b811600d40998b20805f152c03b4023854238d200ecb03160203cc57f4001805e00740328000803b016c017812b0046233400e8eab1275007602d8023025623d4039801d002a042402f892280e7016c03a812b004600bc00e8073119a24fc288886a80eb00bc039800180020cf2039c015099204e4095805b003a008c03988f5047e227c04b8129044e08941108075131a0a040094075802a132401780db002501ce00a80ff00b6008c017812b015a00740488073047e16545a8407380b6008c017812b015a007404880731402014466c888680e301c422b800f89fa043c0078cc480e7007408a80150176033c01c405b8216007600e805b00290076005801d015e03042b4401d803a019605780bf1939007600a885b0039015e67d86a8804f135c7408439094500866ef8142803b054400a801d029e050200ec015005e002c0468151004e03041758057098e1844010801d00ca01cc03a808f0166293a03ac131026e03a4522407380e601d452f80e7148d01d607680f1183501ce6058c37006a294200ec5f104be15cc00e860680cb027c61d8a5302c2303a02bc2e3029e01ca013c02f004e01d40eb804b00ae0e2a013c01509de009c0a385f3007e012c032837682a303fc00a4147888a17cc01f414394162cc40788b40827f04ec5308a4902be299a09dc13b183a0364612413b82c200d4627412b90b60052091c15302963072046c00b002a184404684ee821f13fc1b883e080030c44187800081a7314c0618c44815302a46118c4502a62992054c0a91832052c52540a9815600d452e4095940602a45004085810a025459380e3166d02560a880fd164102165998b2301d22d12041c0830246395a041c09b01a6020c09580230e89020e00580a703aa034c041805b04a1020e04180d300461cfa041c0a70c22026c00584d103aa3b3c069812b12d216ac18f80231c2e01e421383f9010602142f885e510b605b40ce8163012a043c0b287ec80f33a8c053405f8c22376c6f28079028e160c17b813b00be0ab2095c0a70c22002c06981d51d260942069c0a70016026c30881d51bb605dc09582af027e034c0a183370fc9050e186818e827f1844277800b08561a841978742825704ac00586111bb6026c0ea817715ae2f3c0d881a317e22eb42aa874b0ae504ae09587d901361f5c00581d50fa60c4c19e412b8c220c7c1a5832f0fa9034e3ec87e71d5e1ffa062c5eb07f902de535815f149502ce520815f14a102a60af89fc814b2994535813114a9022e4ff80e713f9003600682c4810f021c045409f813e04c40738c26813f31440748c2081330bac013408f82c22c82045c3f107c1)) (q (ReplayFast.packedGroup 6 0x31c08c8d750d12018c34183c5009a001c38a867f1611003e00a8121058a004400a8121058a003c04f8108801f0054009800b02420b1400c810907fa17a42f3811907a2125400e800f0206033409385951d1a3652007c0150032042409082c507fa179c02580130bd2002c08c83d1092a1c84001801d00da018450f8017019a25f4058815f0aae003a00ec0150096048416287210006127c03e8daf1b0e1a3463983ff02de02d200cc0150242007c1624013802a04841628013002a129c1fe8721021217842f3800313ea0092009c01502420b14008c0e900d1002e03c800b021e0002007c0ef168d001e0078007002a0164005400f85b20bac04c82e3000e00fc02586711b7205b400a8028800f0054000800700ba000a003c00101a2001c02b8108800f00040908055188a004c52e811f001500060868000800b00041e28108800300bc000806501520014003800f1892052c535400f81b202e452e400780ca02a400280d314c900166ef812102ba03c40678ce480030044039801d0002299462981371872001462f804707f6330454a8bc3035a01d2002ca65026e30e44ef8066800300440008005014a03640998c3c800b00140338072800b259406c89e48003007400880730002008423682c5024211ec23c8d2d087e053c0d78043000e003c63c80051982358c53880d917462a5c5e4852503fa06fa007c02108da01cc0078018804329d406c8c648033006406c8a73143627cc01580e08033318c5d18a9715a207f4070400f8c3a003c660801901b22f240108c62803329cc00c8a2a803b0044039808f1aee007408f80a512ca019c2fa401d80e600044ef8a6518ba314c09b80511872316c0bd84311ad22f0c01184670042317a00dc09d010500462b180108013002401b8038802704840b3401188221682007c1a11a8e00040d08011001e1564016801300360074067840702e235a200ec1a1004e339c66087111ad2048406781250965006e29f8def134e041a009cd63000a35a409081a1004e3304009814f01261c3c6f8815502a1004e1f78d63000a35a40d0802719821c440408c9706f1003e00881a1004e330400d801d1426003c71a82c5002603640a681a703be2862007ccc10342009c50683fb07f2033c0908033020a00c4007403384a200c61a380fe803b006c0d0814f0a7e01246dc81f902f1006e00881a10036007429f89a702bd00760d080271982035c509801d019e04e200dc1a1004e33040ac815b01ad00460d080110a6e00c40248db902f207e46f740118022006c035401d9c6a0074162401b803606840138cc1143a37b4018814f009208ac0aa81db02a20b145f38145025e1d0a018c1a1004e3304507401b99820684013853f141d004600884ff0b2500466b18005002235a40908cc10342009c1bc801b01f22612016c53701f5009e00a803c803311b40104013942611b45348bc7034a2e82006c035034200cc09a812f001a00ec0b1815500260b1400c85eb1a8e0ff200cc16d071e00c2009c033026a0b640d0802d00ee01ba006c033026a00340098027006604d416c82c5003217cc02f8108803306840b686711af20ff401881b30bd2282a009c033025e04d416c82e3034237ec6dc863902a6325c0ee82c516a211b400c400d823600cc09a82d905c604bc0d082c5001a3b5c02d810f0026017c038816d1bf637dc2fa8cb3008101c633d867107f9017e1e180c4802706842f483fd072232c427e86390025016e0d08109011604f41b3403b806604d4171812f012a016c2f985f1005a323c01d81471dad00d601a80aa80af00cc09a812100ab04942514035806604d423382eb05b200a2019c10d005f046c02f8109005e0f1403482c4805f046c02f82c51aea01a2014c2c502221daa00ac015015d0076236801c804b009405b807e804b02ec59a401f82b62ccc5a180b708d2029c00c401b87ba0f7c0198387003d003e128816b0141001e5a78a0502662ce4007800706c604fa007c11b1bbd001e003800f010a33040178057178a055c01281a100aa006c06f8def005205540a88acf071238d42a08b5f052e032c0b9402599822f144ca8001189e052c623802316be00d42a58467052e34e4326828f0c62352c0128acf1aee318202bc02f00ae001a017c00f184a154c6ef8467010a33045da8007019e265403882a116be021c2b981a1005e168c61585ed1859021e29986411722168c0d2802e80e3048404483dd040a05240194007810a265400380470246305a023c0150861001e0e9812100e203dc0038005198a03ac27e837308a2011a016c1350bd617cc0164085801e292453385310aa6015c2af837680af14c44ca8ddf199600141bc808107de02b2007c9950ac6003c524800114c202e452d805714da35dc4f88085004633045af8a27006a119c09080930036044a042c53b03920ddc003800503a603ac0b4405794c202e452d899500ae2d7c033c6430046157471a8071198a001407b4023819e0fbc011405794c202e452d80010ac626546608a27006a119c09080930036008201ac46d0589003e01a80d9001e015c090899519822f0403380e500e301c430e406788ce03640618c4300a2265406783ef05422d7c01781170b462b2c6bb8c5680af35a462a400f818603642b18c43001e0e3c033838f178238d40e98b5f07f6) (q (ReplayFast.packedGroup 3 0x42c00d4001802a003400780090026000c002800b002200042578006800b048424f84a70d06116c2f78004800700240078121093e129c00186830b7e116a001c0130012003c00580150242005c2fe85f901d238d425780030145005e26c8459007e03a404b40138012003c0058121093e129c3448ddf077e116c2f88052802303a403d40098136003c00581210022002408080c7023235d41e285ef021100260058013018e0054009809105f20bd424f84190022003c02781211aea1a2403183c5009a002403e8109046a09340224013801e002c090836b1b1a0e2c0868109078a04a2008c141001e002c08081210952) (ReplayFast.packedGroup 0 0x101b602ca000c0150002048416240018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19307 : (runProg 6 (evenMask 217) (s19307,get4 s19307 0) p19307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h24 h39 h56 h63 h64 h79 h80 h103 h108 h120 h124 h126 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u191 := (R (R u63 (R (R (R (R Z3235 u31 31) u47 47) u55 55) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u184 := (R Z3826 u206 206)
  have u11 := (R (R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47) u143 143)
  have u7 := (R (R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47) u143 143)
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u75 := (R u11 Z512 11)
  have good : Claims4 f s19307 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4981,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1118 u24 24) u150 150),(R (R (R Z6786 u16 16) u80 80) u108 108),(R (R Z1118 u24 24) u150 150),(R (R Z1118 u24 24) u150 150)⟩,⟨Z1971,(R Z7711 u64 64),Z1971,Z1971⟩,(R u126 Z3197 126)⟩,⟨⟨Z191,Z5316,Z191,Z191⟩,⟨Z1350,(R (R Z6944 u16 16) u80 80),Z1350,Z1350⟩,Z2244,Z3843⟩,⟨⟨Z508,Z5589,Z508,Z508⟩,⟨(R u93 Z1491 93),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2508 113),Z4434⟩,⟨⟨(R (R Z959 u3 3) u23 23),Z6226,(R (R Z959 u3 3) u23 23),(R (R Z959 u3 3) u23 23)⟩,⟨(R Z1789 u3 3),(R (R Z7511 u24 24) u64 64),(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R Z2759 u62 62),(R (R Z4813 u8 8) u23 23)⟩⟩,⟨⟨⟨Z35,Z5023,Z35,Z35⟩,⟨Z1178,Z6810,Z1178,Z1178⟩,⟨(R u56 Z2042 56),(R Z7752 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3324⟩,⟨⟨Z285,Z5368,Z285,Z285⟩,⟨Z1404,(R (R Z7192 u16 16) u80 80),Z1404,Z1404⟩,(R u109 Z2314 109),(R Z4008 u8 8)⟩,⟨⟨(R u11 Z575 11),Z5656,(R u11 Z575 11),(R u11 Z575 11)⟩,⟨(R u93 Z1531 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2526 49),Z4536⟩,⟨⟨Z989,Z6358,Z989,Z989⟩,⟨Z1825,Z7555,Z1825,Z1825⟩,(R (R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64) u184 184),(R Z4840 u8 8)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5097,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1235,Z6839,Z1235,Z1235⟩,⟨(R u109 Z2122 109),(R Z7797 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3489⟩,⟨⟨Z398,Z5444,Z398,Z398⟩,⟨Z1427,Z7251,Z1427,Z1427⟩,(R u45 Z2338 45),Z4103⟩,⟨⟨(R (R (R Z692 u13 13) u16 16) u142 142),Z5733,(R (R (R Z692 u13 13) u16 16) u142 142),(R (R (R Z692 u13 13) u16 16) u142 142)⟩,⟨Z1641,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1641,Z1641⟩,Z2575,(R Z4736 u8 8)⟩,⟨⟨Z1021,(R Z6470 u24 24),Z1021,Z1021⟩,⟨Z1848,(R Z7613 u108 108),Z1848,Z1848⟩,(R u126 (R u124 Z2985 124) 126),Z4906⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u8 8),Z5129,(R (R Z166 u3 3) u8 8),(R (R Z166 u3 3) u8 8)⟩,⟨Z1304,(R Z6864 u108 108),Z1304,Z1304⟩,⟨(R Z2186 u108 108),Z7834,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3639⟩,⟨⟨Z486,(R Z5512 u23 23),Z486,Z486⟩,⟨(R u124 Z1454 124),(R (R Z7405 u16 16) u80 80),(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z4270⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6018,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7483 u16 16) u55 55) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2617 113),(R Z4759 u8 8)⟩,⟨⟨Z1039,(R Z6658 u55 55),Z1039,Z1039⟩,⟨(R Z1920 u103 103),(R (R Z7660 u24 24) u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u124 Z3079 124),Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4992,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1132,(R (R Z6791 u16 16) u80 80),Z1132,Z1132⟩,⟨Z1975,(R Z7731 u64 64),Z1975,Z1975⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨(R u65 Z239 65),(R Z5327 u23 23),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1356,(R (R Z6981 u24 24) u64 64),Z1356,Z1356⟩,Z2251,Z3857⟩,⟨⟨(R u15 (R u11 Z518 11) 15),Z5601,(R u15 (R u11 Z518 11) 15),(R u15 (R u11 Z518 11) 15)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R (R Z7430 u16 16) u24 24) u55 55) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2512 113),Z4451⟩,⟨⟨Z968,(R (R Z6306 u16 16) u80 80),Z968,Z968⟩,⟨(R Z1812 u103 103),Z7519,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u126 Z2778 126),(R (R Z4817 u8 8) u23 23)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5079,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1187,Z6816,Z1187,Z1187⟩,⟨Z2069,(R Z7758 u64 64),Z2069,Z2069⟩,Z3352⟩,⟨⟨Z289,Z5398,Z289,Z289⟩,⟨(R Z1410 u75 75),(R (R (R Z7198 u16 16) u55 55) u80 80),(R Z1410 u75 75),(R Z1410 u75 75)⟩,(R u109 Z2319 109),(R Z4024 u8 8)⟩,⟨⟨Z585,Z5667,Z585,Z585⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z7448 u16 16) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u49 Z2531 49),Z4566⟩,⟨⟨Z997,Z6378,Z997,Z997⟩,⟨Z1829,(R (R Z7571 u24 24) u108 108),Z1829,Z1829⟩,Z2946,(R Z4852 u8 8)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5106 u23 23),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1249 u120 120),Z6843,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2152,(R Z7807 u64 64),Z2152,Z2152⟩,Z3498⟩,⟨⟨(R (R Z404 u71 71) u80 80),Z5455,(R (R Z404 u71 71) u80 80),(R (R Z404 u71 71) u80 80)⟩,⟨Z1441,(R Z7272 u108 108),Z1441,Z1441⟩,(R u109 Z2359 109),Z4146⟩,⟨⟨Z714,Z5797,Z714,Z714⟩,⟨(R Z1653 u80 80),(R (R Z7466 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u49 Z2589 49),(R Z4740 u8 8)⟩,⟨⟨Z1026,(R Z6542 u108 108),Z1026,Z1026⟩,⟨Z1856,(R Z7622 u64 64),Z1856,Z1856⟩,(R u126 Z2989 126),Z4911⟩⟩,⟨⟨⟨Z175,Z5141,Z175,Z175⟩,⟨Z1322,Z6872,Z1322,Z1322⟩,Z2197,Z3647⟩,⟨⟨Z492,(R Z5522 u23 23),Z492,Z492⟩,⟨(R u124 Z1458 124),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R (R Z2483 u80 80) u108 108),Z4322⟩,⟨⟨Z906,Z6046,Z906,Z906⟩,⟨Z1735,(R (R (R Z7487 u16 16) u64 64) u80 80),Z1735,Z1735⟩,(R u124 Z2662 124),(R Z4784 u8 8)⟩,⟨⟨(R u93 Z1070 93),(R Z6706 u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R (R Z7670 u24 24) u108 108),Z1943,Z1943⟩,(R u124 Z3085 124),Z4957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4997,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,Z6795,Z1140,Z1140⟩,⟨Z2030,(R Z7740 u64 64),Z2030,Z2030⟩,(R u126 (R u124 Z3302 124) 126)⟩,⟨⟨(R (R Z269 u5 5) u8 8),(R Z5335 u23 23),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1360,(R Z7015 u64 64),Z1360,Z1360⟩,Z2260,(R Z3976 u8 8)⟩,⟨⟨(R u15 (R u11 Z531 11) 15),Z5610,(R u15 (R u11 Z531 11) 15),(R u15 (R u11 Z531 11) 15)⟩,⟨(R u29 Z1503 29),(R (R Z7434 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2516 113),Z4492⟩,⟨⟨Z979,(R (R (R Z6322 u16 16) u80 80) u108 108),Z979,Z979⟩,⟨(R Z1817 u103 103),Z7526,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z2835 u120 120) u127 127),(R Z4827 u8 8)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5088 u23 23),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1198 u71 71),(R Z6820 u24 24),(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z7769 u108 108),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3373⟩,⟨⟨Z294,(R Z5425 u23 23),Z294,Z294⟩,⟨Z1414,(R Z7203 u24 24),Z1414,Z1414⟩,(R u109 Z2326 109),Z4050⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u108 108),Z5708,(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z614 u75 75) u80 80) u108 108)⟩,⟨(R u93 Z1590 93),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2551 113),Z4603⟩,⟨⟨Z1004,Z6406,Z1004,Z1004⟩,⟨Z1833,Z7583,Z1833,Z1833⟩,(R Z2970 u60 60),(R Z4861 u8 8)⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u75 75),Z5116,(R (R Z139 u71 71) u75 75),(R (R Z139 u71 71) u75 75)⟩,⟨(R Z1253 u120 120),Z6850,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2170,(R Z7821 u108 108),Z2170,Z2170⟩,Z3506⟩,⟨⟨(R Z455 u75 75),Z5464,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1445,(R Z7282 u64 64),Z1445,Z1445⟩,(R u126 (R u109 Z2363 109) 126),Z4162⟩,⟨⟨(R Z721 u80 80),Z5978,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1657 u80 80),(R (R (R (R Z7470 u16 16) u55 55) u80 80) u108 108),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2603 113),(R Z4745 u8 8)⟩,⟨⟨Z1030,Z6562,Z1030,Z1030⟩,⟨(R Z1865 u108 108),(R Z7643 u24 24),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u63 Z3018 63),Z4916⟩⟩,⟨⟨⟨Z180,Z5151,Z180,Z180⟩,⟨(R Z1330 u154 154),(R (R Z6880 u55 55) u64 64),(R Z1330 u154 154),(R Z1330 u154 154)⟩,(R (R Z2210 u47 47) u171 171),Z3732⟩,⟨⟨Z498,(R Z5533 u23 23),Z498,Z498⟩,⟨(R u29 Z1477 29),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2487 u80 80) u108 108),Z4345⟩,⟨⟨Z926,Z6178,Z926,Z926⟩,⟨Z1755,(R Z7494 u108 108),Z1755,Z1755⟩,(R u124 Z2674 124),(R Z4794 u8 8)⟩,⟨⟨(R u93 Z1083 93),Z6759,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1954,(R (R Z7677 u24 24) u64 64),Z1954,Z1954⟩,(R u124 Z3093 124),(R Z4966 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5006,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1145,Z6804,Z1145,Z1145⟩,⟨(R u39 Z2035 39),(R Z7747 u64 64),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3317⟩,⟨⟨Z277,Z5363,Z277,Z277⟩,⟨Z1388,(R Z7030 u64 64),Z1388,Z1388⟩,(R Z2268 u60 60),(R (R Z3994 u8 8) u23 23)⟩,⟨⟨(R u11 Z568 11),Z5620,(R u11 Z568 11),(R u11 Z568 11)⟩,⟨(R u93 Z1527 93),(R (R Z7439 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2522,Z4528⟩,⟨⟨Z984,(R (R Z6338 u16 16) u80 80),Z984,Z984⟩,⟨Z1821,(R Z7546 u108 108),Z1821,Z1821⟩,(R u56 Z2852 56),(R Z4832 u8 8)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5092,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1229,Z6831,Z1229,Z1229⟩,⟨(R u109 Z2110 109),(R (R Z7781 u64 64) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3422⟩,⟨⟨Z299,Z5434,Z299,Z299⟩,⟨Z1419,(R (R Z7237 u24 24) u64 64),Z1419,Z1419⟩,(R u45 Z2331 45),Z4080⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5718,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R (R Z1628 u24 24) u31 31) u64 64) u160 160),(R (R Z7456 u16 16) u80 80),(R (R (R (R Z1628 u24 24) u31 31) u64 64) u160 160),(R (R (R (R Z1628 u24 24) u31 31) u64 64) u160 160)⟩,(R u113 Z2555 113),Z4655⟩,⟨⟨Z1017,Z6426,Z1017,Z1017⟩,⟨Z1837,(R Z7604 u64 64),Z1837,Z1837⟩,(R u124 Z2976 124),(R Z4871 u8 8)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),Z5121,(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,⟨(R u93 Z1286 93),Z6857,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2182,(R (R Z7826 u64 64) u108 108),Z2182,Z2182⟩,Z3632⟩,⟨⟨Z472,Z5476,Z472,Z472⟩,⟨(R u124 Z1449 124),(R (R Z7400 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R (R (R Z2433 u79 79) u103 103) u127 127),Z4170⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5994,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7475 u16 16) u55 55) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2613 113),(R Z4755 u8 8)⟩,⟨⟨Z1034,(R Z6630 u108 108),Z1034,Z1034⟩,⟨(R Z1870 u108 108),(R (R Z7648 u24 24) u55 55),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u124 Z3033 124),Z4941⟩⟩,⟨⟨⟨Z186,Z5160,Z186,Z186⟩,⟨Z1344,(R (R (R Z6934 u16 16) u24 24) u80 80),Z1344,Z1344⟩,(R (R Z2238 u75 75) u108 108),Z3799⟩,⟨⟨Z503,(R Z5552 u23 23),Z503,Z503⟩,⟨(R u93 Z1486 93),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2496 49),(R Z4403 u23 23)⟩,⟨⟨Z932,(R Z6206 u108 108),Z932,Z932⟩,⟨Z1762,(R Z7501 u24 24),Z1762,Z1762⟩,(R u113 Z2726 113),(R Z4804 u8 8)⟩,⟨⟨Z1102,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1102,Z1102⟩,⟨Z1962,(R Z7690 u108 108),Z1962,Z1962⟩,(R u124 (R Z3102 u108 108) 124),(R Z4972 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4982,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z1119 u24 24) u150 150),(R (R Z6787 u16 16) u80 80),(R (R Z1119 u24 24) u150 150),(R (R Z1119 u24 24) u150 150)⟩,⟨Z1972,(R (R Z7717 u64 64) u108 108),Z1972,Z1972⟩,(R u126 Z3198 126)⟩,⟨⟨Z192,Z5317,Z192,Z192⟩,⟨Z1353,Z6954,Z1353,Z1353⟩,Z2246,Z3847⟩,⟨⟨Z509,Z5593,Z509,Z509⟩,⟨(R u93 Z1493 93),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2509 113),Z4442⟩,⟨⟨(R Z960 u3 3),(R (R Z6294 u16 16) u80 80),(R Z960 u3 3),(R Z960 u3 3)⟩,⟨Z1800,Z7512,Z1800,Z1800⟩,(R u126 Z2768 126),(R (R Z4814 u8 8) u23 23)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5036,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1179,(R Z6811 u108 108),Z1179,Z1179⟩,⟨(R u56 Z2044 56),(R (R Z7753 u64 64) u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3327⟩,⟨⟨Z286,Z5373,Z286,Z286⟩,⟨(R Z1407 u75 75),(R (R Z7193 u16 16) u80 80),(R Z1407 u75 75),(R Z1407 u75 75)⟩,(R u109 Z2315 109),(R Z4012 u8 8)⟩,⟨⟨Z579,Z5657,Z579,Z579⟩,⟨(R u93 Z1532 93),(R (R Z7445 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2528 49),Z4556⟩,⟨⟨Z991,Z6362,Z991,Z991⟩,⟨Z1826,(R Z7556 u64 64),Z1826,Z1826⟩,(R u49 Z2895 49),(R Z4844 u8 8)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5102 u23 23),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1239,Z6840,Z1239,Z1239⟩,⟨Z2136,(R Z7798 u108 108),Z2136,Z2136⟩,Z3493⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z5447,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,⟨Z1430,(R Z7258 u108 108),Z1430,Z1430⟩,(R u109 Z2356 109),Z4104⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u142 142),Z5738,(R (R (R Z694 u13 13) u16 16) u142 142),(R (R (R Z694 u13 13) u16 16) u142 142)⟩,⟨Z1643,(R (R (R Z7461 u16 16) u80 80) u108 108),Z1643,Z1643⟩,(R u49 Z2577 49),(R (R Z4737 u8 8) u23 23)⟩,⟨⟨Z1022,(R (R Z6490 u24 24) u64 64),Z1022,Z1022⟩,⟨Z1850,(R (R Z7617 u64 64) u108 108),Z1850,Z1850⟩,(R u124 Z2986 124),(R Z4907 u23 23)⟩⟩,⟨⟨⟨Z172,Z5133,Z172,Z172⟩,⟨Z1307,(R (R Z6865 u55 55) u108 108),Z1307,Z1307⟩,⟨Z2187,(R Z7841 u64 64),Z2187,Z2187⟩,Z3641⟩,⟨⟨Z488,(R Z5514 u23 23),Z488,Z488⟩,⟨(R u124 Z1455 124),(R (R (R Z7407 u16 16) u55 55) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,Z2469,Z4275⟩,⟨⟨Z883,Z6022,Z883,Z883⟩,⟨Z1712,(R (R (R Z7484 u16 16) u55 55) u80 80),Z1712,Z1712⟩,Z2628,(R Z4761 u8 8)⟩,⟨⟨Z1040,Z6666,Z1040,Z1040⟩,⟨Z1924,(R (R Z7663 u24 24) u55 55),Z1924,Z1924⟩,(R u124 Z3080 124),(R Z4952 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4993,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1133,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1133,Z1133⟩,⟨Z1976,Z7735,Z1976,Z1976⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨(R Z244 u71 71),(R Z5329 u23 23),(R Z244 u71 71),(R Z244 u71 71)⟩,⟨Z1357,(R Z6991 u64 64),Z1357,Z1357⟩,Z2253,Z3866⟩,⟨⟨(R u15 (R u11 Z519 11) 15),Z5602,(R u15 (R u11 Z519 11) 15),(R u15 (R u11 Z519 11) 15)⟩,⟨Z1500,(R (R (R Z7431 u16 16) u24 24) u80 80),Z1500,Z1500⟩,(R u113 Z2513 113),Z4452⟩,⟨⟨Z969,(R (R Z6310 u16 16) u80 80),Z969,Z969⟩,⟨(R Z1813 u103 103),(R Z7521 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u126 Z2780 126),(R (R Z4819 u8 8) u23 23)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5081,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1195 u71 71),(R Z6817 u64 64),(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨Z2071,Z7760,Z2071,Z2071⟩,Z3355⟩,⟨⟨Z290,(R Z5418 u23 23),Z290,Z290⟩,⟨(R Z1411 u75 75),(R (R Z7199 u16 16) u80 80),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u109 Z2321 109),(R Z4030 u8 8)⟩,⟨⟨Z605,Z5673,Z605,Z605⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R Z7449 u16 16) u55 55) u80 80),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u49 Z2532 49),Z4572⟩,⟨⟨Z998,(R Z6386 u55 55),Z998,Z998⟩,⟨Z1830,(R Z7572 u24 24),Z1830,Z1830⟩,(R (R Z2967 u60 60) u62 62),(R Z4853 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5108 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1250 u120 120),(R Z6847 u64 64),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2156,(R Z7811 u64 64),Z2156,Z2156⟩,Z3500⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z5457,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,⟨Z1442,(R Z7273 u108 108),Z1442,Z1442⟩,(R u109 Z2360 109),Z4152⟩,⟨⟨(R Z718 u80 80),Z5962,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1654,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1654,Z1654⟩,(R u49 Z2590 49),(R Z4741 u8 8)⟩,⟨⟨Z1027,Z6546,Z1027,Z1027⟩,⟨Z1857,(R (R Z7636 u24 24) u108 108),Z1857,Z1857⟩,(R u126 Z2990 126),Z4912⟩⟩,⟨⟨⟨Z176,Z5142,Z176,Z176⟩,⟨Z1323,(R Z6873 u64 64),Z1323,Z1323⟩,(R u11 Z2198 11),Z3649⟩,⟨⟨Z495,(R Z5523 u23 23),Z495,Z495⟩,⟨(R u124 Z1459 124),(R (R Z7412 u16 16) u80 80),(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R (R Z2484 u80 80) u108 108),Z4326⟩,⟨⟨Z907,(R Z6054 u24 24),Z907,Z907⟩,⟨Z1736,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1736,Z1736⟩,(R u124 Z2663 124),(R Z4787 u8 8)⟩,⟨⟨(R u93 Z1076 93),(R Z6724 u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1946 u166 166),(R (R Z7671 u24 24) u108 108),(R Z1946 u166 166),(R Z1946 u166 166)⟩,(R u124 Z3087 124),Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5002,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1142,(R Z6799 u108 108),Z1142,Z1142⟩,⟨(R u39 Z2031 39),(R Z7741 u108 108),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u126 (R u124 Z3303 124) 126)⟩,⟨⟨(R (R Z270 u5 5) u8 8),Z5347,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u11 Z1368 11),(R Z7017 u108 108),(R u11 Z1368 11),(R u11 Z1368 11)⟩,(R Z2265 u60 60),(R Z3978 u8 8)⟩,⟨⟨(R u11 (R Z536 u3 3) 11),Z5611,(R u11 (R Z536 u3 3) 11),(R u11 (R Z536 u3 3) 11)⟩,⟨(R u29 Z1505 29),(R (R Z7435 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2517 113),Z4495⟩,⟨⟨Z980,(R (R Z6326 u16 16) u80 80),Z980,Z980⟩,⟨Z1818,(R Z7530 u64 64),Z1818,Z1818⟩,(R (R Z2836 u103 103) u120 120),(R Z4828 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5089,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1199 u71 71),(R (R Z6822 u24 24) u108 108),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R (R Z2081 u103 103) u120 120),Z7770,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3375⟩,⟨⟨Z296,(R Z5426 u23 23),Z296,Z296⟩,⟨Z1415,Z7210,Z1415,Z1415⟩,(R (R u109 Z2328 109) u125 125),Z4052⟩,⟨⟨(R (R Z615 u75 75) u108 108),Z5710,(R (R Z615 u75 75) u108 108),(R (R Z615 u75 75) u108 108)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z7453 u16 16) u80 80),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,(R u113 Z2552 113),Z4604⟩,⟨⟨Z1005,Z6410,Z1005,Z1005⟩,⟨Z1834,(R Z7587 u64 64),Z1834,Z1834⟩,(R (R Z2972 u60 60) u62 62),(R Z4863 u8 8)⟩⟩,⟨⟨⟨Z141,Z5117,Z141,Z141⟩,⟨Z1254,Z6854,Z1254,Z1254⟩,⟨Z2171,(R (R Z7822 u64 64) u108 108),Z2171,Z2171⟩,Z3581⟩,⟨⟨Z459,Z5467,Z459,Z459⟩,⟨(R u124 Z1446 124),(R Z7286 u64 64),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u109 Z2364 109),Z4164⟩,⟨⟨Z722,(R Z5982 u24 24),Z722,Z722⟩,⟨(R Z1658 u80 80),(R (R (R Z7471 u16 16) u80 80) u108 108),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2604 113),(R Z4746 u8 8)⟩,⟨⟨Z1031,Z6578,Z1031,Z1031⟩,⟨(R Z1866 u108 108),(R (R Z7645 u24 24) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z3023 u60 60),Z4937⟩⟩,⟨⟨⟨Z182,Z5152,Z182,Z182⟩,⟨(R Z1333 u154 154),(R Z6882 u64 64),(R Z1333 u154 154),(R Z1333 u154 154)⟩,Z2229,Z3756⟩,⟨⟨Z499,(R Z5535 u23 23),Z499,Z499⟩,⟨(R (R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61) u157 157),(R (R Z7417 u16 16) u80 80),(R (R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61) u157 157),(R (R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61) u157 157)⟩,(R u49 Z2490 49),Z4351⟩,⟨⟨Z927,Z6182,Z927,Z927⟩,⟨Z1759,Z7495,Z1759,Z1759⟩,(R Z2677 u120 120),(R (R Z4799 u8 8) u23 23)⟩,⟨⟨Z1091,(R Z6763 u64 64),Z1091,Z1091⟩,⟨Z1956,(R (R Z7678 u24 24) u55 55),Z1956,Z1956⟩,(R u124 Z3096 124),(R Z4967 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5007,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1146,(R Z6805 u64 64),Z1146,Z1146⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z7748 u108 108),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,Z3319⟩,⟨⟨Z281,Z5364,Z281,Z281⟩,⟨Z1391,(R Z7035 u64 64),Z1391,Z1391⟩,(R u45 Z2299 45),(R (R Z3996 u8 8) u23 23)⟩,⟨⟨(R u11 Z569 11),Z5632,(R u11 Z569 11),(R u11 Z569 11)⟩,⟨(R u93 Z1528 93),(R (R (R Z7440 u16 16) u55 55) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2523 49),Z4530⟩,⟨⟨Z985,(R (R Z6342 u16 16) u80 80),Z985,Z985⟩,⟨Z1822,(R Z7547 u108 108),Z1822,Z1822⟩,(R (R (R u56 (R Z2861 u55 55) 56) u64 64) u184 184),(R Z4833 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5093,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1230,Z6833,Z1230,Z1230⟩,⟨(R u109 Z2115 109),Z7785,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3427⟩,⟨⟨Z391,Z5436,Z391,Z391⟩,⟨Z1421,(R Z7244 u55 55),Z1421,Z1421⟩,(R u45 Z2333 45),Z4082⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5719,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R (R (R Z7457 u16 16) u55 55) u80 80),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160)⟩,(R u113 Z2556 113),Z4656⟩,⟨⟨Z1018,(R Z6446 u64 64),Z1018,Z1018⟩,⟨Z1838,Z7606,Z1838,Z1838⟩,(R u126 Z2979 126),(R Z4883 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z5122,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u93 Z1287 93),Z6858,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2183 u108 108),(R (R (R Z7829 u55 55) u64 64) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3633⟩,⟨⟨Z475,Z5488,Z475,Z475⟩,⟨Z1451,(R (R Z7402 u16 16) u80 80),Z1451,Z1451⟩,Z2435,Z4171⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6002 u108 108),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7477 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2614 113),(R Z4756 u8 8)⟩,⟨⟨Z1035,(R (R Z6638 u55 55) u108 108),Z1035,Z1035⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7651 u24 24) u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u124 Z3034 124),Z4942⟩⟩,⟨⟨⟨Z187,Z5172,Z187,Z187⟩,⟨Z1347,(R (R Z6935 u16 16) u80 80),Z1347,Z1347⟩,(R (R Z2239 u75 75) u108 108),Z3800⟩,⟨⟨Z504,(R Z5554 u23 23),Z504,Z504⟩,⟨(R u93 Z1487 93),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2499 49),(R Z4404 u23 23)⟩,⟨⟨Z933,Z6210,Z933,Z933⟩,⟨Z1763,(R (R Z7505 u24 24) u108 108),Z1763,Z1763⟩,(R Z2731 u125 125),(R Z4806 u8 8)⟩,⟨⟨Z1113,(R (R Z6782 u16 16) u80 80),Z1113,Z1113⟩,⟨Z1963,(R Z7696 u64 64),Z1963,Z1963⟩,(R u124 (R Z3103 u108 108) 124),(R Z4973 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4986,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1121 u24 24) u150 150),(R (R Z6788 u16 16) u80 80),(R (R Z1121 u24 24) u150 150),(R (R Z1121 u24 24) u150 150)⟩,⟨Z1973,Z7718,Z1973,Z1973⟩,(R u126 Z3199 126)⟩,⟨⟨Z193,Z5320,Z193,Z193⟩,⟨Z1354,(R Z6958 u64 64),Z1354,Z1354⟩,Z2247,Z3854⟩,⟨⟨Z510,Z5598,Z510,Z510⟩,⟨(R u93 Z1494 93),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2510 113),Z4446⟩,⟨⟨(R (R Z962 u3 3) u23 23),(R (R Z6298 u16 16) u80 80),(R (R Z962 u3 3) u23 23),(R (R Z962 u3 3) u23 23)⟩,⟨Z1801,(R Z7515 u108 108),Z1801,Z1801⟩,(R u126 Z2769 126),(R (R Z4815 u8 8) u23 23)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5037,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1181,Z6812,Z1181,Z1181⟩,⟨(R u56 Z2047 56),Z7754,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3328⟩,⟨⟨Z287,Z5375,Z287,Z287⟩,⟨Z1408,(R (R (R Z7195 u16 16) u80 80) u108 108),Z1408,Z1408⟩,(R u109 Z2317 109),(R Z4014 u8 8)⟩,⟨⟨Z580,Z5658,Z580,Z580⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u49 Z2529 49),Z4562⟩,⟨⟨Z992,Z6366,Z992,Z992⟩,⟨Z1827,(R Z7560 u64 64),Z1827,Z1827⟩,(R u113 Z2921 113),(R Z4849 u8 8)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5103 u23 23),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1241,(R Z6841 u108 108),Z1241,Z1241⟩,⟨Z2150,(R (R Z7802 u64 64) u108 108),Z2150,Z2150⟩,Z3495⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z5449,(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,⟨(R Z1437 u60 60),Z7259,(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u109 Z2357 109),Z4130⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u142 142),Z5768,(R (R (R Z695 u13 13) u16 16) u142 142),(R (R (R Z695 u13 13) u16 16) u142 142)⟩,⟨Z1647,(R (R Z7462 u16 16) u80 80),Z1647,Z1647⟩,(R u49 Z2578 49),(R Z4738 u8 8)⟩,⟨⟨Z1023,Z6510,Z1023,Z1023⟩,⟨Z1851,Z7618,Z1851,Z1851⟩,(R u124 Z2987 124),Z4909⟩⟩,⟨⟨⟨Z173,Z5138,Z173,Z173⟩,⟨Z1316,(R (R Z6868 u64 64) u108 108),Z1316,Z1316⟩,⟨(R Z2188 u108 108),(R Z7842 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3642⟩,⟨⟨Z489,(R Z5515 u23 23),Z489,Z489⟩,⟨Z1456,(R (R Z7409 u16 16) u80 80),Z1456,Z1456⟩,Z2475,Z4288⟩,⟨⟨Z894,(R Z6026 u64 64),Z894,Z894⟩,⟨Z1723,(R (R (R (R Z7485 u16 16) u55 55) u64 64) u80 80),Z1723,Z1723⟩,(R u56 Z2647 56),(R Z4762 u8 8)⟩,⟨⟨Z1041,(R Z6670 u64 64),Z1041,Z1041⟩,⟨Z1936,(R (R Z7667 u24 24) u108 108),Z1936,Z1936⟩,(R u124 Z3082 124),Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4995,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1134,Z6793,Z1134,Z1134⟩,⟨(R u39 (R u7 Z1984 7) 39),(R Z7737 u55 55),(R u39 (R u7 Z1984 7) 39),(R u39 (R u7 Z1984 7) 39)⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z247,(R Z5330 u23 23),Z247,Z247⟩,⟨Z1358,Z6996,Z1358,Z1358⟩,Z2255,Z3868⟩,⟨⟨(R u11 Z522 11),Z5603,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u29 Z1501 29),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2514 113),Z4488⟩,⟨⟨Z971,(R (R Z6314 u16 16) u80 80),Z971,Z971⟩,⟨(R Z1814 u103 103),(R Z7524 u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2783 u120 120),(R (R Z4820 u8 8) u23 23)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5082,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1196,(R Z6818 u24 24),Z1196,Z1196⟩,⟨Z2074,(R Z7762 u64 64),Z2074,Z2074⟩,Z3357⟩,⟨⟨Z291,(R Z5419 u23 23),Z291,Z291⟩,⟨(R Z1412 u75 75),(R (R Z7200 u16 16) u80 80),(R Z1412 u75 75),(R Z1412 u75 75)⟩,(R u109 Z2322 109),(R Z4031 u8 8)⟩,⟨⟨(R (R Z612 u75 75) u80 80),Z5674,(R (R Z612 u75 75) u80 80),(R (R Z612 u75 75) u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z7450 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2549 113),Z4596⟩,⟨⟨Z999,(R Z6398 u64 64),Z999,Z999⟩,⟨Z1831,(R (R Z7577 u24 24) u64 64),Z1831,Z1831⟩,(R (R Z2968 u60 60) u62 62),(R Z4854 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5109 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1251 u120 120),Z6848,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2158 u170 170),(R Z7816 u64 64),(R Z2158 u170 170),(R Z2158 u170 170)⟩,Z3503⟩,⟨⟨(R u65 Z440 65),Z5458,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1443 124),(R (R Z7277 u64 64) u108 108),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u126 (R u109 Z2361 109) 126),Z4154⟩,⟨⟨(R Z719 u80 80),(R (R Z5970 u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1655 u80 80),(R (R (R Z7468 u16 16) u80 80) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2591 49),(R Z4742 u8 8)⟩,⟨⟨Z1028,(R Z6554 u55 55),Z1028,Z1028⟩,⟨Z1860,(R Z7637 u24 24),Z1860,Z1860⟩,(R u126 Z2991 126),Z4914⟩⟩,⟨⟨⟨Z177,Z5143,Z177,Z177⟩,⟨Z1327,Z6875,Z1327,Z1327⟩,(R u11 Z2199 11),Z3726⟩,⟨⟨Z496,(R Z5527 u23 23),Z496,Z496⟩,⟨Z1460,(R (R Z7413 u16 16) u80 80),Z1460,Z1460⟩,(R Z2485 u80 80),Z4334⟩,⟨⟨Z908,(R Z6098 u64 64),Z908,Z908⟩,⟨Z1749,(R Z7489 u24 24),Z1749,Z1749⟩,(R u124 Z2668 124),(R Z4789 u8 8)⟩,⟨⟨(R u93 Z1077 93),(R Z6730 u64 64),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1948 u166 166),(R (R (R Z7672 u24 24) u64 64) u108 108),(R Z1948 u166 166),(R Z1948 u166 166)⟩,(R u124 Z3089 124),Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5003,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1143,Z6800,Z1143,Z1143⟩,⟨(R u39 Z2032 39),Z7742,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u126 Z3306 126)⟩,⟨⟨Z275,Z5353,Z275,Z275⟩,⟨Z1369,(R (R Z7021 u64 64) u108 108),Z1369,Z1369⟩,(R Z2266 u60 60),(R Z3986 u8 8)⟩,⟨⟨Z565,Z5618,Z565,Z565⟩,⟨(R u29 Z1506 29),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2519 113),Z4496⟩,⟨⟨Z981,(R (R Z6330 u16 16) u80 80),Z981,Z981⟩,⟨Z1819,Z7533,Z1819,Z1819⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z4829 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5090,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1200 u71 71),(R Z6823 u24 24),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R Z2082 u120 120),(R Z7775 u64 64),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3412⟩,⟨⟨Z297,Z5432,Z297,Z297⟩,⟨Z1416,(R Z7214 u64 64),Z1416,Z1416⟩,Z2329,Z4062⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u108 108),Z5711,(R (R (R Z616 u75 75) u80 80) u108 108),(R (R (R Z616 u75 75) u80 80) u108 108)⟩,⟨Z1606,(R (R (R Z7454 u16 16) u80 80) u108 108),Z1606,Z1606⟩,(R u113 Z2553 113),Z4649⟩,⟨⟨Z1009,Z6414,Z1009,Z1009⟩,⟨Z1835,Z7592,Z1835,Z1835⟩,(R u126 (R u124 Z2973 124) 126),(R Z4869 u8 8)⟩⟩,⟨⟨⟨Z157,Z5118,Z157,Z157⟩,⟨(R u29 Z1255 29),(R Z6855 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2179,(R (R Z7823 u55 55) u108 108),Z2179,Z2179⟩,Z3582⟩,⟨⟨Z466,Z5474,Z466,Z466⟩,⟨Z1447,(R (R Z7398 u16 16) u80 80),Z1447,Z1447⟩,(R u126 (R u109 Z2365 109) 126),Z4165⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5986,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2605 113),(R Z4753 u8 8)⟩,⟨⟨Z1032,(R Z6586 u55 55),Z1032,Z1032⟩,⟨(R Z1868 u108 108),(R Z7646 u24 24),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u124 Z3028 124),(R Z4938 u23 23)⟩⟩,⟨⟨⟨Z184,Z5158,Z184,Z184⟩,⟨Z1335,(R Z6883 u64 64),Z1335,Z1335⟩,Z2232,Z3793⟩,⟨⟨Z500,(R Z5536 u23 23),Z500,Z500⟩,⟨(R u93 Z1484 93),(R (R (R Z7419 u16 16) u55 55) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2492 49),Z4352⟩,⟨⟨Z930,(R Z6186 u24 24),Z930,Z930⟩,⟨Z1760,Z7496,Z1760,Z1760⟩,(R u113 Z2708 113),(R Z4800 u8 8)⟩,⟨⟨Z1095,(R (R Z6779 u16 16) u80 80),Z1095,Z1095⟩,⟨Z1957,(R (R Z7681 u24 24) u64 64),Z1957,Z1957⟩,(R u124 (R Z3099 u108 108) 124),(R Z4968 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5014,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1147,(R Z6806 u24 24),Z1147,Z1147⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z7749 u108 108),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,Z3320⟩,⟨⟨Z282,Z5366,Z282,Z282⟩,⟨Z1395,(R (R Z7188 u16 16) u80 80),Z1395,Z1395⟩,(R u45 Z2306 45),(R Z4002 u8 8)⟩,⟨⟨(R u11 Z573 11),Z5653,(R u11 Z573 11),(R u11 Z573 11)⟩,⟨(R u93 Z1529 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2524 49),Z4534⟩,⟨⟨Z986,(R (R (R Z6346 u16 16) u64 64) u80 80),Z986,Z986⟩,⟨Z1823,(R (R Z7551 u64 64) u108 108),Z1823,Z1823⟩,(R (R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64) u184 184),(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5095,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1232,Z6834,Z1232,Z1232⟩,⟨(R u109 Z2116 109),(R Z7786 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3430⟩,⟨⟨Z392,Z5437,Z392,Z392⟩,⟨Z1424,Z7248,Z1424,Z1424⟩,(R u45 Z2334 45),Z4094⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5720,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64) u160 160),(R (R Z7458 u16 16) u80 80),(R (R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64) u160 160),(R (R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64) u160 160)⟩,(R u113 Z2557 113),(R Z4733 u8 8)⟩,⟨⟨Z1019,(R Z6458 u24 24),Z1019,Z1019⟩,⟨Z1845,(R Z7611 u64 64),Z1845,Z1845⟩,(R u126 (R u124 Z2983 124) 126),(R Z4889 u8 8)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z5127,(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R u93 Z1292 93),(R Z6862 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2184 u108 108),(R (R Z7831 u64 64) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3635⟩,⟨⟨Z478,(R Z5510 u23 23),Z478,Z478⟩,⟨(R u124 Z1452 124),(R (R Z7403 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z4172⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6006,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7479 u16 16) u55 55) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2615 113),(R Z4757 u8 8)⟩,⟨⟨Z1036,(R Z6642 u108 108),Z1036,Z1036⟩,⟨(R u109 Z1905 109),(R (R Z7653 u24 24) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u124 Z3035 124),Z4945⟩⟩,⟨⟨⟨Z188,Z5173,Z188,Z188⟩,⟨Z1348,(R (R Z6941 u16 16) u80 80),Z1348,Z1348⟩,(R (R Z2240 u75 75) u108 108),Z3813⟩,⟨⟨Z506,(R Z5567 u23 23),Z506,Z506⟩,⟨(R u93 Z1489 93),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2506 113),Z4422⟩,⟨⟨Z934,(R Z6218 u55 55),Z934,Z934⟩,⟨Z1765,(R Z7506 u24 24),Z1765,Z1765⟩,Z2734,(R Z4807 u8 8)⟩,⟨⟨Z1114,(R (R Z6783 u16 16) u80 80),Z1114,Z1114⟩,⟨Z1966,(R Z7704 u64 64),Z1966,Z1966⟩,(R u124 (R Z3104 u108 108) 124),(R Z4974 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4991,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1122,(R (R (R Z6789 u16 16) u55 55) u80 80),Z1122,Z1122⟩,⟨Z1974,(R Z7726 u64 64),Z1974,Z1974⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R u65 Z227 65),Z5321,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1355,(R Z6970 u64 64),Z1355,Z1355⟩,Z2249,Z3855⟩,⟨⟨Z511,Z5599,Z511,Z511⟩,⟨(R u93 Z1496 93),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2511 113),Z4450⟩,⟨⟨Z967,(R (R (R Z6302 u16 16) u24 24) u80 80),Z967,Z967⟩,⟨Z1811,Z7516,Z1811,Z1811⟩,(R u126 Z2777 126),(R (R Z4816 u8 8) u23 23)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5073,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1183,Z6813,Z1183,Z1183⟩,⟨Z2067,Z7757,Z2067,Z2067⟩,Z3351⟩,⟨⟨Z288,Z5376,Z288,Z288⟩,⟨(R Z1409 u75 75),(R (R Z7197 u16 16) u80 80),(R Z1409 u75 75),(R Z1409 u75 75)⟩,(R u109 Z2318 109),(R Z4022 u8 8)⟩,⟨⟨Z581,Z5666,Z581,Z581⟩,⟨(R u93 Z1534 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2530 49),Z4564⟩,⟨⟨Z993,(R Z6374 u108 108),Z993,Z993⟩,⟨Z1828,(R Z7567 u24 24),Z1828,Z1828⟩,(R Z2942 u125 125),(R Z4850 u8 8)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5104 u23 23),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1244,Z6842,Z1244,Z1244⟩,⟨Z2151,Z7803,Z2151,Z2151⟩,Z3496⟩,⟨⟨(R (R Z403 u71 71) u80 80),Z5454,(R (R Z403 u71 71) u80 80),(R (R Z403 u71 71) u80 80)⟩,⟨Z1440,(R Z7271 u64 64),Z1440,Z1440⟩,(R u126 (R u109 Z2358 109) 126),(R Z4134 u23 23)⟩,⟨⟨(R (R Z696 u13 13) u142 142),Z5796,(R (R Z696 u13 13) u142 142),(R (R Z696 u13 13) u142 142)⟩,⟨Z1650,(R (R (R Z7464 u16 16) u55 55) u80 80),Z1650,Z1650⟩,(R u49 Z2579 49),(R Z4739 u8 8)⟩,⟨⟨Z1025,(R Z6518 u55 55),Z1025,Z1025⟩,⟨Z1854,Z7621,Z1854,Z1854⟩,(R u124 Z2988 124),Z4910⟩⟩,⟨⟨⟨Z174,Z5139,Z174,Z174⟩,⟨Z1321,Z6869,Z1321,Z1321⟩,⟨Z2189,(R Z7847 u64 64),Z2189,Z2189⟩,Z3644⟩,⟨⟨Z491,(R Z5516 u23 23),Z491,Z491⟩,⟨(R u124 Z1457 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R Z2482 u108 108),Z4318⟩,⟨⟨Z897,(R (R Z6042 u16 16) u80 80),Z897,Z897⟩,⟨Z1734,(R (R Z7486 u16 16) u80 80),Z1734,Z1734⟩,(R Z2652 u60 60),(R Z4763 u8 8)⟩,⟨⟨Z1042,(R Z6694 u55 55),Z1042,Z1042⟩,⟨Z1937,(R (R (R Z7669 u24 24) u55 55) u108 108),Z1937,Z1937⟩,(R u124 Z3083 124),Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4996,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,(R Z6794 u24 24),Z1137,Z1137⟩,⟨(R (R (R (R u39 Z1998 39) u47 47) u55 55) u167 167),Z7739,(R (R (R (R u39 Z1998 39) u47 47) u55 55) u167 167),(R (R (R (R u39 Z1998 39) u47 47) u55 55) u167 167)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z267,(R Z5333 u23 23),Z267,Z267⟩,⟨Z1359,(R Z7009 u108 108),Z1359,Z1359⟩,Z2257,(R Z3974 u8 8)⟩,⟨⟨(R u15 (R u11 Z524 11) 15),Z5608,(R u15 (R u11 Z524 11) 15),(R u15 (R u11 Z524 11) 15)⟩,⟨(R u29 Z1502 29),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2515 113),Z4490⟩,⟨⟨Z972,(R (R Z6318 u16 16) u80 80),Z972,Z972⟩,⟨Z1815,Z7525,Z1815,Z1815⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z4821 u8 8) u23 23)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5083,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1197 u71 71),(R Z6819 u24 24),(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7767 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3359⟩,⟨⟨Z293,(R Z5424 u23 23),Z293,Z293⟩,⟨Z1413,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1413,Z1413⟩,(R u109 Z2324 109),(R Z4032 u8 8)⟩,⟨⟨(R (R (R Z613 u75 75) u80 80) u108 108),Z5675,(R (R (R Z613 u75 75) u80 80) u108 108),(R (R (R Z613 u75 75) u80 80) u108 108)⟩,⟨(R u93 Z1581 93),(R (R Z7451 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2550 113),Z4602⟩,⟨⟨Z1003,(R Z6402 u24 24),Z1003,Z1003⟩,⟨Z1832,Z7582,Z1832,Z1832⟩,(R (R Z2969 u60 60) u62 62),(R Z4859 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5110 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1252 u120 120),(R Z6849 u108 108),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2159 u170 170),(R Z7818 u108 108),(R Z2159 u170 170),(R Z2159 u170 170)⟩,Z3505⟩,⟨⟨(R u65 Z441 65),Z5459,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1444,Z7278,Z1444,Z1444⟩,(R u109 Z2362 109),Z4156⟩,⟨⟨(R Z720 u80 80),Z5974,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1656 u80 80),(R (R (R Z7469 u16 16) u80 80) u108 108),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2602 113),(R Z4744 u8 8)⟩,⟨⟨Z1029,Z6558,Z1029,Z1029⟩,⟨Z1863,(R (R Z7642 u24 24) u64 64),Z1863,Z1863⟩,Z2999,Z4915⟩⟩,⟨⟨⟨Z178,Z5150,Z178,Z178⟩,⟨(R Z1328 u154 154),(R Z6877 u64 64),(R Z1328 u154 154),(R Z1328 u154 154)⟩,(R u11 Z2209 11),Z3729⟩,⟨⟨Z497,(R Z5532 u23 23),Z497,Z497⟩,⟨(R u29 Z1470 29),(R (R Z7414 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R Z2486 u80 80) u108 108),Z4342⟩,⟨⟨Z920,(R (R Z6174 u16 16) u80 80),Z920,Z920⟩,⟨Z1750,Z7490,Z1750,Z1750⟩,(R u124 Z2669 124),(R Z4793 u8 8)⟩,⟨⟨(R u93 Z1082 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1951,(R (R Z7674 u24 24) u55 55),Z1951,Z1951⟩,(R u124 Z3091 124),Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5005,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1144,Z6801,Z1144,Z1144⟩,⟨(R u56 (R u39 Z2033 39) 56),Z7743,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R u124 Z3309 124)⟩,⟨⟨Z276,Z5358,Z276,Z276⟩,⟨(R u11 Z1380 11),(R Z7026 u64 64),(R u11 Z1380 11),(R u11 Z1380 11)⟩,(R Z2267 u60 60),(R Z3990 u8 8)⟩,⟨⟨(R u11 Z567 11),Z5619,(R u11 Z567 11),(R u11 Z567 11)⟩,⟨(R u29 Z1508 29),(R (R Z7438 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2521 113),Z4518⟩,⟨⟨Z983,(R (R (R Z6334 u16 16) u55 55) u80 80),Z983,Z983⟩,⟨Z1820,(R Z7538 u64 64),Z1820,Z1820⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z4831 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5091,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1228,(R (R Z6828 u24 24) u64 64),Z1228,Z1228⟩,⟨(R u45 Z2084 45),(R Z7776 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3417⟩,⟨⟨Z298,Z5433,Z298,Z298⟩,⟨Z1418,(R (R Z7234 u24 24) u55 55),Z1418,Z1418⟩,(R u45 Z2330 45),Z4070⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5712,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R (R (R Z1627 u16 16) u24 24) u31 31) u160 160),(R (R Z7455 u16 16) u80 80),(R (R (R (R Z1627 u16 16) u24 24) u31 31) u160 160),(R (R (R (R Z1627 u16 16) u24 24) u31 31) u160 160)⟩,(R u113 Z2554 113),Z4650⟩,⟨⟨Z1016,(R Z6422 u108 108),Z1016,Z1016⟩,⟨Z1836,(R Z7596 u64 64),Z1836,Z1836⟩,(R u124 Z2975 124),(R Z4870 u8 8)⟩⟩,⟨⟨⟨Z161,Z5120,Z161,Z161⟩,⟨(R u93 Z1281 93),(R Z6856 u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2180,(R Z7824 u108 108),Z2180,Z2180⟩,Z3613⟩,⟨⟨Z471,Z5475,Z471,Z471⟩,⟨(R u124 Z1448 124),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u109 Z2409 109),Z4166⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5990,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2612 113),(R (R Z4754 u8 8) u23 23)⟩,⟨⟨Z1033,(R Z6626 u64 64),Z1033,Z1033⟩,⟨(R Z1869 u108 108),(R Z7647 u24 24),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u124 Z3029 124),Z4939⟩⟩,⟨⟨⟨Z185,Z5159,Z185,Z185⟩,⟨Z1341,(R (R Z6902 u16 16) u80 80),Z1341,Z1341⟩,(R (R Z2237 u75 75) u108 108),Z3794⟩,⟨⟨Z501,(R Z5537 u23 23),Z501,Z501⟩,⟨(R u93 Z1485 93),(R (R Z7421 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2494 49),(R Z4378 u23 23)⟩,⟨⟨Z931,Z6194,Z931,Z931⟩,⟨Z1761,(R Z7500 u64 64),Z1761,Z1761⟩,(R u113 Z2719 113),(R Z4803 u8 8)⟩,⟨⟨Z1101,(R (R Z6780 u16 16) u80 80),Z1101,Z1101⟩,⟨Z1961,Z7689,Z1961,Z1961⟩,(R u124 (R Z3101 u108 108) 124),(R Z4970 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5022,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1175,Z6807,Z1175,Z1175⟩,⟨Z2041,(R Z7751 u108 108),Z2041,Z2041⟩,Z3323⟩,⟨⟨Z284,Z5367,Z284,Z284⟩,⟨Z1401,(R (R Z7191 u16 16) u80 80),Z1401,Z1401⟩,(R u109 Z2313 109),(R Z4006 u8 8)⟩,⟨⟨(R u11 Z574 11),Z5654,(R u11 Z574 11),(R u11 Z574 11)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u49 Z2525 49),Z4535⟩,⟨⟨Z988,Z6350,Z988,Z988⟩,⟨Z1824,Z7552,Z1824,Z1824⟩,(R (R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64) u184 184),(R Z4839 u8 8)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5096,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1233,(R Z6838 u64 64),Z1233,Z1233⟩,⟨(R u109 Z2121 109),(R Z7795 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3488⟩,⟨⟨Z395,Z5438,Z395,Z395⟩,⟨Z1425,(R Z7250 u108 108),Z1425,Z1425⟩,(R u45 Z2336 45),Z4098⟩,⟨⟨Z671,Z5732,Z671,Z671⟩,⟨(R (R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64) u160 160),(R (R Z7459 u16 16) u80 80),(R (R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64) u160 160),(R (R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64) u160 160)⟩,(R u113 Z2558 113),(R Z4735 u8 8)⟩,⟨⟨Z1020,(R (R Z6466 u24 24) u108 108),Z1020,Z1020⟩,⟨Z1847,(R Z7612 u108 108),Z1847,Z1847⟩,(R u126 (R u124 Z2984 124) 126),Z4905⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5128,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u93 Z1293 93),(R Z6863 u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2185 u108 108),(R (R Z7832 u64 64) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3637⟩,⟨⟨Z483,(R Z5511 u23 23),Z483,Z483⟩,⟨Z1453,(R (R (R Z7404 u16 16) u80 80) u108 108),Z1453,Z1453⟩,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z4254⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6014 u55 55),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7481 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2616 113),(R Z4758 u8 8)⟩,⟨⟨Z1037,(R (R Z6650 u64 64) u108 108),Z1037,Z1037⟩,⟨(R u109 Z1906 109),(R Z7654 u24 24),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z3051 u127 127),Z4946⟩⟩,⟨⟨⟨Z190,(R Z5313 u23 23),Z190,Z190⟩,⟨Z1349,(R (R (R Z6942 u16 16) u55 55) u80 80),Z1349,Z1349⟩,Z2243,Z3823⟩,⟨⟨Z507,Z5588,Z507,Z507⟩,⟨(R u93 Z1490 93),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2507 113),Z4426⟩,⟨⟨(R (R Z957 u3 3) u23 23),Z6222,(R (R Z957 u3 3) u23 23),(R (R Z957 u3 3) u23 23)⟩,⟨(R u39 Z1770 39),(R Z7509 u24 24),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u56 Z2750 56),(R Z4808 u8 8)⟩,⟨⟨(R (R Z1117 u24 24) u150 150),(R (R Z6784 u16 16) u80 80),(R (R Z1117 u24 24) u150 150),(R (R Z1117 u24 24) u150 150)⟩,⟨Z1969,(R Z7705 u108 108),Z1969,Z1969⟩,(R u126 Z3195 126),Z4980⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19307 ok19307)
