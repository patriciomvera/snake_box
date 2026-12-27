import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s29059 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135002774548742190) (lf 1044936279760633894) (lf 57349)) (node (lf 8781505959233624260750) (lf 7527055302971760164908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 1080987069562224716) (lf 16309215443) (lf 16309215443)) (node (lf 140204310323383) (lf 16845946950) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 9740205152082650513412) (lf 138551552344142) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 136901614297269) (lf 819750794927980590) (lf 136901614297269) (lf 136901614297269)) (node (lf 6375989279) (lf 1130480481410842632) (lf 6375989279) (lf 6375989279)) (node (lf 3244301) (lf 1071931485487235080) (lf 3244301) (lf 3244301))) (node (node (lf 2080563219) (lf 7527055295275178770462) (lf 2080563219) (lf 2080563219)) (node (lf 17114325175) (lf 1008905279020580916) (lf 17114325175) (lf 17114325175)) (node (lf 16040927463) (lf 1071941932995690510) (lf 16040927463) (lf 16040927463)) (node (lf 3227975) (lf 9529851918) (lf 3227975) (lf 3227975))) (node (node (lf 1368103) (lf 1080987066475216926) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 8265042170506912530496) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203907735787) (lf 1071947981182058534) (lf 140203907735787) (lf 140203907735787)) (node (lf 10940039198) (lf 8781388851895389683734) (lf 10940039198) (lf 10940039198)))) (node (node (node (lf 1597587) (lf 963870386754863158) (lf 130854232637488) (lf 1597587)) (node (lf 16308920467) (lf 1080963977670213676) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568553951382) (lf 131955757334606) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775456441) (lf 1130538761970434152) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13758472325) (lf 16913031292) (lf 13758472325) (lf 13758472325)) (node (lf 1548459) (lf 918829986730311726) (lf 1548459) (lf 1548459)) (node (lf 942181) (lf 1098963530357309448) (lf 942181) (lf 942181)) (node (lf 3473695) (lf 8560226073697495678984) (lf 3473695) (lf 3473695))) (node (node (lf 963870385950048390) (lf 9297969747952281223198) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 581699) (lf 9150593965840568942644) (lf 581699) (lf 581699)) (node (lf 13282196222757367775272) (lf 936833944576983060) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3539291) (lf 828744804740546580) (lf 3539291) (lf 3539291))) (node (node (lf 26940786663433) (lf 918829986595848232) (lf 26940786663433) (lf 26940786663433)) (node (lf 936859236700815496) (lf 8265105220901695832128) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175145169) (lf 138004279394352) (lf 16175145169) (lf 16175145169)) (node (lf 95668450738216) (lf 891813891356016662) (lf 95668450738216) (lf 95668450738216)))) (node (node (node (lf 13221568645) (lf 109956397858883) (lf 936856486981271620) (lf 13221568645)) (node (lf 6936804533563976614036) (lf 7896125292435443646508) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810635) (lf 136353804124246) (lf 1810635) (lf 1810635)) (node (lf 1711436586065756252) (lf 8781289765007005958152) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 11745222791) (lf 1135043458626453624) (lf 11745222791) (lf 11745222791)) (node (lf 4362575917) (lf 136351119769646) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 137998104920076) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 7305649320498383061004) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 9371810767442782191646) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 8265042165009354391606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958123) (lf 1130517865746268182) (lf 1958123) (lf 1958123)) (node (lf 3285391) (lf 7231871355800711905300) (lf 3285391) (lf 3285391))) (node (node (lf 8633859947400709554314) (lf 918844280247222312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027432077) (lf 112163608428616) (lf 14027432077) (lf 14027432077)) (node (lf 13724918087124272316468) (lf 130854233006190) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 138549404860456) (lf 101166076002340) (lf 138549404860456) (lf 138549404860456)))) (node (node (node (lf 2617434119) (lf 13691805772) (lf 9002947964452679057476) (lf 2617434119)) (node (lf 105015777091751) (lf 1080981569856520236) (lf 105015777091751) (lf 105015777091751)) (node (lf 794717) (lf 1117024663345496150) (lf 794717) (lf 794717)) (node (lf 3195139) (lf 82472499068936) (lf 3195139) (lf 3195139))) (node (node (lf 3422740499) (lf 1144001175226744862) (lf 3422740499) (lf 3422740499)) (node (lf 4362592311) (lf 7896026217641687826484) (lf 4362592311) (lf 4362592311)) (node (lf 1876165) (lf 16845471756) (lf 1876165) (lf 1876165)) (node (lf 3350935) (lf 675618012652552206) (lf 3350935) (lf 3350935))) (node (node (lf 1351843) (lf 1008893184392675358) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 16107618358) (lf 1646665) (lf 1646665)) (node (lf 16980418733) (lf 1098968479434702884) (lf 16980418733) (lf 16980418733)) (node (lf 3539325) (lf 1107986673335975956) (lf 3539325) (lf 3539325))) (node (node (lf 25841409253391) (lf 139646433083432) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412361) (lf 9298122893429356281928) (lf 53331750412361) (lf 53331750412361)) (node (lf 69827109511223) (lf 1130537660042870852) (lf 69827109511223) (lf 69827109511223)) (node (lf 1135001675037114412) (lf 8781541981979301953572) (lf 1135001675037114412) (lf 1135001675037114412))))) (node (node (node (node (lf 1106053) (lf 12080930868) (lf 7674728331454972461094) (lf 1106053)) (node (lf 35737416605737) (lf 6715425585324827770924) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761367) (lf 1135039061183922252) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968363702) (lf 1130534362313244752) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1006739467) (lf 14362894422) (lf 1006739467) (lf 1006739467)) (node (lf 1116998273120780468) (lf 1080963977804431406) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101321375) (lf 1130494775062216712) (lf 15101321375) (lf 15101321375)) (node (lf 3260687) (lf 1044936277747367944) (lf 3260687) (lf 3260687))) (node (node (lf 30238650327059) (lf 8264925058224903012382) (lf 30238650327059) (lf 30238650327059)) (node (lf 1581121) (lf 117659824472116) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 16845488142) (lf 16577847527) (lf 16577847527)) (node (lf 3391821) (lf 12349194254) (lf 3391821) (lf 3391821))) (node (node (lf 88859811120682653817520134) (lf 1117024659587399710) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028745) (lf 9150503900445091135552) (lf 7047028745) (lf 7047028745)) (node (lf 140203907735727) (lf 1130538757541249062) (lf 140203907735727) (lf 140203907735727)) (node (lf 963857187447791646) (lf 7231871356900223533078) (lf 963857187447791646) (lf 963857187447791646)))) (node (node (node (lf 1409359877) (lf 1144014371850010678) (lf 1044942872669356080) (lf 1409359877)) (node (lf 11363716799950764785684) (lf 105564659515436) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8120967255) (lf 131956428505166) (lf 8120967255) (lf 8120967255)) (node (lf 136905708437688) (lf 1130537662861443182) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1171471) (lf 131955757965398) (lf 1171471) (lf 1171471)) (node (lf 1564843) (lf 9150503890549486485550) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 10402988040) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 130851011411976) (lf 3195173) (lf 3195173))) (node (node (lf 188437) (lf 819741998834958366) (lf 188437) (lf 188437)) (node (lf 1630403) (lf 1135039059573309492) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 1130534358286712852) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490145) (lf 8559964871516177481748) (lf 3490145) (lf 3490145))) (node (node (lf 57727649128485) (lf 1008901980485435432) (lf 57727649128485) (lf 57727649128485)) (node (lf 1044949476249731208) (lf 9371909865326282195008) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986896979) (lf 135250333057072) (lf 7986896979) (lf 7986896979)) (node (lf 109955994943523) (lf 8560172038198548529174) (lf 109955994943523) (lf 109955994943523)))) (node (node (node (lf 11074183301) (lf 963880277192015907) (lf 1071965575314260038) (lf 11074183301)) (node (lf 9002857884217955877012) (lf 963864884029276204) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 136354475212896) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 6124985639985762959368) (lf 2089087) (lf 2089087))) (node (node (lf 1171597) (lf 783713199668396062) (lf 1171597) (lf 1171597)) (node (lf 499765) (lf 1080981569990737966) (lf 499765) (lf 499765)) (node (lf 1876069) (lf 891797947766325260) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 9076536751577721241612) (lf 3211569) (lf 3211569))) (node (node (lf 10551960982613777367054) (lf 7896107270340352737310) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 98531217821735768226848834) (lf 8265060179407863906358) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16980517099) (lf 1107970730551590934) (lf 16980517099) (lf 16980517099)) (node (lf 3309941) (lf 101165002260500) (lf 3309941) (lf 3309941))) (node (node (lf 90671650296583557193433100) (lf 1008916274136809512) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523139599) (lf 1117002666804363336) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104933028069) (lf 138005219573878) (lf 139104933028069) (lf 139104933028069)) (node (lf 783720904101576748) (lf 1107975676205858852) (lf 783720904101576748) (lf 783720904101576748)))) (node (node (node (lf 10134560903) (lf 1135019267223158860) (lf 135253084520516) (lf 10134560903)) (node (lf 135802102669479) (lf 9150593961442522431532) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305037) (lf 9372081014206750490710) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 90169080578056) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 7379472335485979164702) (lf 14161207443) (lf 14161207443)) (node (lf 4228309039) (lf 8265006135112823734324) (lf 4228309039) (lf 4228309039)) (node (lf 15369543845) (lf 738675560569667598) (lf 15369543845) (lf 15369543845)) (node (lf 3473729) (lf 738668407435853838) (lf 3473729) (lf 3473729))) (node (node (lf 1351717) (lf 1144001175227056158) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 8265105215404137693238) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992568731861164) (lf 91269867372582) (lf 1080992568731861164) (lf 1080992568731861164)) (node (lf 3441023) (lf 8560172037099036901396) (lf 3441023) (lf 3441023))) (node (node (lf 91277957943850287122169894) (lf 16643981352) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513262256791060552) (lf 9372062992111659581512) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140204444672243) (lf 16845930564) (lf 140204444672243) (lf 140204444672243)) (node (lf 900815587817930787) (lf 114360215797796) (lf 900815587817930787) (lf 900815587817930787))))) (node (node (node (node (lf 1597573) (lf 1008905283517022260) (lf 8781587019075087368230) (lf 1597573)) (node (lf 1466419) (lf 9150395803058917769260) (lf 1466419) (lf 1466419)) (node (lf 65426781003799) (lf 9372081008709192351820) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372058511608756486326) (lf 1130538760359821392) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1155085) (lf 1966243) (lf 1155085) (lf 1155085)) (node (lf 516157) (lf 105564793733166) (lf 516157) (lf 516157)) (node (lf 1843297) (lf 882790748243132424) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 7674728314962298044424) (lf 3391773) (lf 3391773))) (node (node (lf 118208171532435) (lf 9371729702649489375262) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047702576) (lf 138550545711156) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577781927) (lf 747682760227078164) (lf 16577781927) (lf 16577781927)) (node (lf 3178833) (lf 107761669537806) (lf 3178833) (lf 3178833))) (node (node (lf 819750800901554310) (lf 9372062969021915398174) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107132035271) (lf 131954280874048) (lf 128107132035271) (lf 128107132035271)) (node (lf 9372026984762366017710) (lf 16845832240) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 1116999920575774750) (lf 101165136478230) (lf 1116999920575774750) (lf 1116999920575774750)))) (node (node (node (lf 2483134469) (lf 963875879145463872) (lf 1044949469739221040) (lf 2483134469)) (node (lf 134702591025331) (lf 9150449846254446313516) (lf 134702591025331) (lf 134702591025331)) (node (lf 794697) (lf 136355548954702) (lf 794697) (lf 794697)) (node (lf 2056315) (lf 16846274670) (lf 2056315) (lf 2056315))) (node (node (lf 43433863667727) (lf 1135024762163740739) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466523) (lf 1008901980485697582) (lf 1466523) (lf 1466523)) (node (lf 1876163) (lf 698139315498287116) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 828743704692031500) (lf 3162407) (lf 3162407))) (node (node (lf 1302683) (lf 9150404802561591132190) (lf 1302683) (lf 1302683)) (node (lf 11953940561512800755778) (lf 105565330604086) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 136905372803273) (lf 1130494776001740822) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260771) (lf 738671705970737172) (lf 3260771) (lf 3260771))) (node (node (lf 10920940892388331929608) (lf 963869282075574312) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1679437) (lf 9371954901322555981888) (lf 1679437) (lf 1679437)) (node (lf 16577880275) (lf 107764488822852) (lf 16577880275) (lf 16577880275)) (node (lf 10939383848) (lf 114359276273686) (lf 10939383848) (lf 10939383848)))) (node (node (node (lf 1105927) (lf 1135017065582231619) (lf 13960151120) (lf 1105927)) (node (lf 65424633159703) (lf 1144008871808450604) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 16913399932) (lf 2056403) (lf 2056403)) (node (lf 115457101795695841518534718) (lf 7674512142180183867400) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1155209) (lf 900806791724859422) (lf 1155209) (lf 1155209)) (node (lf 1024061) (lf 9150593962542034059310) (lf 1024061) (lf 1024061)) (node (lf 7852564549) (lf 1130531059214909452) (lf 7852564549) (lf 7852564549)) (node (lf 3391797) (lf 8560172032700990390284) (lf 3391797) (lf 3391797))) (node (node (lf 1581215) (lf 112160789856286) (lf 1581215) (lf 1581215)) (node (lf 127008023060679) (lf 963870381587415094) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980467885) (lf 90170355744804) (lf 16980467885) (lf 16980467885)) (node (lf 3449251) (lf 1071938082557001748) (lf 3449251) (lf 3449251))) (node (node (lf 11611185293) (lf 13690830888) (lf 11611185293) (lf 11611185293)) (node (lf 61028331806735) (lf 123158724870216) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135043461982863588) (lf 1130512371275055172) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 918828892922937388) (lf 1044936279626416164) (lf 918828892922937388) (lf 918828892922937388)))) (node (node (node (lf 11208351879) (lf 639043) (lf 9076843033735778336848) (lf 11208351879)) (node (lf 135801968320663) (lf 9298276000423524368428) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 9372063005305799114848) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 7674593206973476683784) (lf 3514795) (lf 3514795))) (node (node (lf 434197) (lf 7895981169550786134046) (lf 434197) (lf 434197)) (node (lf 8523341871) (lf 8265042163909842763828) (lf 8523341871) (lf 8523341871)) (node (lf 7047274567) (lf 137998239137806) (lf 7047274567) (lf 7047274567)) (node (lf 3178821) (lf 8560027918612425900046) (lf 3178821) (lf 3178821))) (node (node (lf 88255274414891845003001860) (lf 136350046027806) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 9150593966940080570422) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 882796796832153638) (lf 1957999) (lf 1957999)) (node (lf 774708756708950046) (lf 127553281785876) (lf 774708756708950046) (lf 774708756708950046))) (node (node (lf 131403384971431) (lf 1135024762163740712) (lf 131403384971431) (lf 131403384971431)) (node (lf 132506252353741) (lf 1117004865827618892) (lf 132506252353741) (lf 132506252353741)) (node (lf 140204444672215) (lf 1130531063107223622) (lf 140204444672215) (lf 140204444672215)) (node (lf 918841538044854318) (lf 9076870031144286797860) (lf 918841538044854318) (lf 918841538044854318))))) (node (node (node (node (lf 1597575) (lf 864791194952532022) (lf 134151559610406) (lf 1597575)) (node (lf 12148170899) (lf 819749695416352812) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 16643981390) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147497) (lf 1130534363923857512) (lf 8121147497) (lf 8121147497))) (node (node (lf 9887797121270128132100) (lf 16643981379) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 417835) (lf 7527172397661583638574) (lf 417835) (lf 417835)) (node (lf 15101305041) (lf 1044920334828765192) (lf 15101305041) (lf 15101305041)) (node (lf 3522845) (lf 107761266884616) (lf 3522845) (lf 3522845))) (node (node (lf 118209782145159) (lf 7527082316872943042590) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559225) (lf 9150548929844295155764) (lf 12953559225) (lf 12953559225)) (node (lf 13282196222757368004680) (lf 101165472841748) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3342675) (lf 114358739402766) (lf 3342675) (lf 3342675))) (node (node (lf 8486322024707295297670) (lf 918828887084204072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 16107700288) (lf 114912455598217) (lf 114912455598217)) (node (lf 1144045712696983726) (lf 138001997414448) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 1144021518340046878) (lf 1071939182068629526) (lf 1144021518340046878) (lf 1144021518340046878)))) (node (node (node (lf 4630814725) (lf 1144019869408149568) (lf 15972810800) (lf 4630814725)) (node (lf 101716973625493) (lf 109962706092076) (lf 101716973625493) (lf 101716973625493)) (node (lf 1007711) (lf 1144050653250650190) (lf 1007711) (lf 1007711)) (node (lf 2089211) (lf 16846323828) (lf 2089211) (lf 2089211))) (node (node (lf 9961593105864873598986) (lf 1135030262339436640) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 2056347) (lf 1144009971320078382) (lf 2056347) (lf 2056347)) (node (lf 1892547) (lf 1130493675819008012) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 6125057699778824273932) (lf 3309863) (lf 3309863))) (node (node (lf 6241296397) (lf 105563719991326) (lf 6241296397) (lf 6241296397)) (node (lf 11953940561512599404548) (lf 9371810780636921724982) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117020816129425608) (lf 882790749182656534) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309929) (lf 8560027921910960783380) (lf 3309929) (lf 3309929))) (node (node (lf 11611234443) (lf 1008906378532012072) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 9298276011418640646208) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867123) (lf 114361558589520) (lf 68727597867123) (lf 68727597867123)) (node (lf 123156241842216) (lf 7305658340891777351716) (lf 123156241842216) (lf 123156241842216)))) (node (node (node (lf 4764803079) (lf 112163272900684) (lf 7674737355146901635140) (lf 4764803079)) (node (lf 11437512780695877238806) (lf 136350985551916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956932425629850) (lf 139654889193596) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1148555359906676926) (lf 828744803935240200) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1204243) (lf 1008893184392364062) (lf 1204243) (lf 1204243)) (node (lf 12685058221) (lf 1144046258425413678) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 1130537656284774412) (lf 16443580645) (lf 16443580645)) (node (lf 3424567) (lf 828743704826249230) (lf 3424567) (lf 3424567))) (node (node (lf 303139) (lf 9298077834343338311710) (lf 303139) (lf 303139)) (node (lf 963880284776317062) (lf 1135007169977630774) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16980517069) (lf 891802894427799588) (lf 16980517069) (lf 16980517069)) (node (lf 3391869) (lf 936849887495585812) (lf 3391869) (lf 3391869))) (node (node (lf 34637904994343) (lf 123151745400872) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465358) (lf 139651399532616) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135041812513980596) (lf 1130531062973005892) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 963864889196724268) (lf 8560172045895129923620) (lf 963864889196724268) (lf 963864889196724268)))) (node (node (node (lf 13356032135) (lf 16106766403) (lf 13356032135) (lf 13356032135)) (node (lf 9076626847213796245654) (lf 7896017207143898185774) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338079) (lf 1144052859924365436) (lf 6510338079) (lf 6510338079)) (node (lf 3227913) (lf 101164196954120) (lf 3227913) (lf 3227913))) (node (node (lf 98966046916740) (lf 9297933719155262193694) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953575583) (lf 9298077846437966217268) (lf 12953575583) (lf 12953575583)) (node (lf 7449927719) (lf 1130512367651176462) (lf 7449927719) (lf 7449927719)) (node (lf 3293509) (lf 90169483231246) (lf 3293509) (lf 3293509))) (node (node (lf 1026919682631049378) (lf 1080981568916996126) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874309) (lf 9298276005921082507318) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503584176538450182222) (lf 936839992360697894) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 864780749256523806) (lf 828752501456273430) (lf 864780749256523806) (lf 864780749256523806))) (node (node (lf 1071961176664260774) (lf 1144037459110920232) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206729) (lf 16107798604) (lf 15101206729) (lf 15101206729)) (node (lf 136905775308983) (lf 1130537660177088582) (lf 136905775308983) (lf 136905775308983)) (node (lf 963877534318641198) (lf 1044926379994775590) (lf 963877534318641198) (lf 963877534318641198)))))) (node (node (node (node (node (lf 90117) (lf 1135014320159031342) (lf 1071957877524906022) (lf 90117)) (node (lf 26941189365801) (lf 783720898397323308) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 9150593979034708475980) (lf 14430134419) (lf 14430134419)) (node (lf 140204310192311) (lf 1044949473161969744) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 13490004103) (lf 139651063988302) (lf 13490004103) (lf 13490004103)) (node (lf 136902151184567) (lf 100067235512366) (lf 136902151184567) (lf 136902151184567)) (node (lf 8523603999) (lf 698139315229851656) (lf 8523603999) (lf 8523603999)) (node (lf 3162383) (lf 9127198728) (lf 3162383) (lf 3162383))) (node (node (lf 3691241495) (lf 783713201815928862) (lf 3691241495) (lf 3691241495)) (node (lf 12819226783) (lf 1116991671688085556) (lf 12819226783) (lf 12819226783)) (node (lf 16577798375) (lf 1130534357884059662) (lf 16577798375) (lf 16577798375)) (node (lf 3260743) (lf 891813890819145742) (lf 3260743) (lf 3260743))) (node (node (lf 30239724216359) (lf 9150593953745941037086) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047094345) (lf 1080973874617188416) (lf 7047094345) (lf 7047094345)) (node (lf 132507192090799) (lf 1130534359494672422) (lf 132507192090799) (lf 132507192090799)) (node (lf 10603749406) (lf 9076536757075279380502) (lf 10603749406) (lf 10603749406)))) (node (node (node (lf 7158066364012550996100) (lf 131953610481718) (lf 1507376) (lf 7158066364012550996100)) (node (lf 1482805) (lf 9150404810258172526636) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 1117010363385823310) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641238713) (lf 15570526312) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13758734477) (lf 17046986878) (lf 13758734477) (lf 13758734477)) (node (lf 1548443) (lf 112161863598126) (lf 1548443) (lf 1548443)) (node (lf 876647) (lf 1130537656016338952) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 9002947931467330224136) (lf 3490079) (lf 3490079))) (node (node (lf 963870386419851398) (lf 9371756724247253647390) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 614467) (lf 9298167918430513791028) (lf 614467) (lf 614467)) (node (lf 13282196222757233557544) (lf 1044920335634071572) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3318163) (lf 7231799298206673846292) (lf 3318163) (lf 3318163))) (node (node (lf 57727649128487) (lf 95662746484776) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560226109437932765320) (lf 1080981571198697536) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507124957392) (lf 130852286480432) (lf 132507124957392) (lf 132507124957392)) (node (lf 95662008287272) (lf 936849887629803542) (lf 95662008287272) (lf 95662008287272)))) (node (node (node (lf 10000375941) (lf 109964249645128) (lf 1098986073566904388) (lf 10000375941)) (node (lf 9002857885867424759972) (lf 9298077842039919706156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056413) (lf 138552827412566) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675216444) (lf 78074452492296) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11745353871) (lf 1144052854756982908) (lf 11745353871) (lf 11745353871)) (node (lf 532541) (lf 138550143057966) (lf 532541) (lf 532541)) (node (lf 1990851) (lf 101165472776204) (lf 1990851) (lf 1990851)) (node (lf 3359023) (lf 8560027917512914272268) (lf 3359023) (lf 3359023))) (node (node (lf 1288063580368977934) (lf 7527172388865490616350) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1026930679425286276) (lf 918834384776822838) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925323) (lf 1044920335768289302) (lf 1925323) (lf 1925323)) (node (lf 3309935) (lf 7674593213570546450452) (lf 3309935) (lf 3309935))) (node (node (lf 1417261) (lf 109956397858856) (lf 1417261) (lf 1417261)) (node (lf 14832738501) (lf 9371864833728054919240) (lf 14832738501) (lf 14832738501)) (node (lf 139104933028083) (lf 138004682702958) (lf 139104933028083) (lf 139104933028083)) (node (lf 138551552344104) (lf 882795691481890852) (lf 138551552344104) (lf 138551552344104)))) (node (node (node (lf 4764917767) (lf 963882476215304259) (lf 114362363281476) (lf 4764917767)) (node (lf 105015777091735) (lf 9150548925446248644652) (lf 105015777091735) (lf 105015777091735)) (node (lf 8389369933) (lf 1135039061855010902) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 738665108900970504) (lf 3219847) (lf 3219847))) (node (node (lf 10134659219) (lf 6420241643651337650206) (lf 10134659219) (lf 10134659219)) (node (lf 4362592303) (lf 8264961099116549947444) (lf 4362592303) (lf 4362592303)) (node (lf 1876133) (lf 698139315632504846) (lf 1876133) (lf 1876133)) (node (lf 3375425) (lf 828744804337893390) (lf 3375425) (lf 3375425))) (node (node (lf 1368227) (lf 131951999172638) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 136351656640566) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980222125) (lf 1107975678689460260) (lf 16980222125) (lf 16980222125)) (node (lf 3359103) (lf 12349243412) (lf 3359103) (lf 3359103))) (node (node (lf 61026049810471) (lf 14362001448) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395977) (lf 1080987069293789256) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528440148023) (lf 1107993270875504708) (lf 66528440148023) (lf 66528440148023)) (node (lf 1144008874291871788) (lf 9002902910864219226148) (lf 1144008874291871788) (lf 1144008874291871788))))) (node (node (node (node (lf 1138821) (lf 12080144436) (lf 8560172046994641551398) (lf 1138821)) (node (lf 1369121227842879528) (lf 7896017206044386557996) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 7986667591) (lf 1144046260438679628) (lf 7986667591) (lf 7986667591)) (node (lf 9372063017957968232630) (lf 1098992668690514000) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 13624254603) (lf 15033720928) (lf 13624254603) (lf 13624254603)) (node (lf 136351858475188) (lf 9150404811357684154414) (lf 136351858475188) (lf 136351858475188)) (node (lf 17114587351) (lf 137997836484616) (lf 17114587351) (lf 17114587351)) (node (lf 3408153) (lf 1071957875511640072) (lf 3408153) (lf 3408153))) (node (node (lf 47830836371475) (lf 1080959578684112926) (lf 47830836371475) (lf 47830836371475)) (node (lf 1441187619047702576) (lf 123157382692916) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040911047) (lf 698140415546802196) (lf 16040911047) (lf 16040911047)) (node (lf 3457357) (lf 7305793436785970806798) (lf 3457357) (lf 3457357))) (node (node (lf 88859811120685952352403462) (lf 1135039058096914462) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614661) (lf 9298077853035035983936) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773485231) (lf 11141341222) (lf 140203773485231) (lf 140203773485231)) (node (lf 963877533244899358) (lf 7674593214670058078230) (lf 963877533244899358) (lf 963877533244899358)))) (node (node (node (lf 2483101701) (lf 12886237248) (lf 13153894448) (lf 2483101701)) (node (lf 11363716799950764670996) (lf 7896071249239915102252) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 794711) (lf 1117015860944044110) (lf 794711) (lf 794711)) (node (lf 1121531563521933496) (lf 1108016360619688046) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 25840603750411) (lf 131955757334595) (lf 25840603750411) (lf 25840603750411)) (node (lf 1564827) (lf 9371864819434403758126) (lf 1564827) (lf 1564827)) (node (lf 1892581) (lf 16845438984) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 6051171644292049518604) (lf 3227941) (lf 3227941))) (node (node (lf 188425) (lf 100066161770526) (lf 188425) (lf 188425)) (node (lf 1663171) (lf 1144046258828066868) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 16845537300) (lf 136905372803301) (lf 136905372803301)) (node (lf 3514795) (lf 9002686729286012026900) (lf 3514795) (lf 3514795))) (node (node (lf 57727112224777) (lf 131953072652328) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302231115) (lf 1080987068756918336) (lf 5302231115) (lf 5302231115)) (node (lf 7986896947) (lf 138005219033136) (lf 7986896947) (lf 7986896947)) (node (lf 109962102112296) (lf 7674737329858134196246) (lf 109962102112296) (lf 109962102112296)))) (node (node (node (lf 13221666949) (lf 963880282359513160) (lf 13289062470) (lf 13221666949)) (node (lf 9002857885867424645268) (lf 1008900880974069804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056415) (lf 138553498501216) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902529086) (lf 666607514862911496) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14026924173) (lf 810734797835272222) (lf 14026924173) (lf 14026924173)) (node (lf 8389107765) (lf 9150548926545760272430) (lf 8389107765) (lf 8389107765)) (node (lf 7852597349) (lf 1130512367516958732) (lf 7852597349) (lf 7852597349)) (node (lf 3244337) (lf 101164465389580) (lf 3244337) (lf 3244337))) (node (node (lf 10671546511) (lf 8265042151815214858270) (lf 10671546511) (lf 10671546511)) (node (lf 98530627489893313900199942) (lf 9298077847537477845046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175161549) (lf 10403102742) (lf 16175161549) (lf 16175161549)) (node (lf 3252619) (lf 891794094777827348) (lf 3252619) (lf 3252619))) (node (node (lf 11068316686594672508940) (lf 131954817695784) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 61028331806791) (lf 1135017065582280776) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104933028021) (lf 1507483) (lf 139104933028021) (lf 139104933028021)) (node (lf 810742501865848876) (lf 11006246948) (lf 810742501865848876) (lf 810742501865848876)))) (node (node (node (lf 11208302727) (lf 1144026466477916236) (lf 8560226107782356140102) (lf 11208302727)) (node (lf 135802102669463) (lf 9298167914032467279916) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980386013) (lf 1117024664016584800) (lf 16980386013) (lf 16980386013)) (node (lf 3326211) (lf 747672308155727880) (lf 3326211) (lf 3326211))) (node (node (lf 1220629) (lf 7527046288075924013086) (lf 1220629) (lf 1220629)) (node (lf 4228309023) (lf 9371810779537410097204) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 747682759824424974) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 828752500919402510) (lf 3506497) (lf 3506497))) (node (node (lf 29140078370853) (lf 117658348077086) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436416071) (lf 9150548930943806783542) (lf 5436416071) (lf 5436416071)) (node (lf 1135039063197843628) (lf 137999849750566) (lf 1135039063197843628) (lf 1135039063197843628)) (node (lf 3506559) (lf 7674737328758622568468) (lf 3506559) (lf 3506559))) (node (node (lf 91277957880799342247591950) (lf 16912449576) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 123709085556937) (lf 9372081006510169096264) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905775538391) (lf 936857584546742342) (lf 136905775538391) (lf 136905775538391)) (node (lf 900815593925050414) (lf 8781695104366632828964) (lf 900815593925050414) (lf 900815593925050414))))) (node (node (node (node (lf 1138823) (lf 131953476263988) (lf 114360350015526) (lf 1138823)) (node (lf 3691421747) (lf 9297969755648862617644) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 14362001486) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 13959913552) (lf 2039929) (lf 2039929))) (node (node (lf 3020005387) (lf 1966147) (lf 3020005387) (lf 3020005387)) (node (lf 499763) (lf 8265006131814288850990) (lf 499763) (lf 499763)) (node (lf 6510338129) (lf 1130511267736879112) (lf 6510338129) (lf 6510338129)) (node (lf 3440925) (lf 8560172030501967134728) (lf 3440925) (lf 3440925))) (node (node (lf 100615985488007) (lf 6715425577628246376478) (lf 100615985488007) (lf 100615985488007)) (node (lf 175926223028272) (lf 139650057355316) (lf 175926223028272) (lf 175926223028272)) (node (lf 15503777959) (lf 1130494775867523092) (lf 15503777959) (lf 15503777959)) (node (lf 3211601) (lf 7674737325460087685134) (lf 3211601) (lf 3211601))) (node (node (lf 1035927981531652258) (lf 9372080983420424912926) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912455614601) (lf 1116998268757852224) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080995317913796782) (lf 107762541953072) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 1134996726899245086) (lf 891795194289455126) (lf 1134996726899245086) (lf 1134996726899245086)))) (node (node (node (lf 4630618117) (lf 131954281570368) (lf 1071971067906097200) (lf 4630618117)) (node (lf 103916265447589) (lf 9298023798844391161900) (lf 103916265447589) (lf 103916265447589)) (node (lf 991329) (lf 138554572243022) (lf 991329) (lf 991329)) (node (lf 1024123) (lf 1108019659154571380) (lf 1024123) (lf 1024123))) (node (node (lf 9961448981879698046982) (lf 1135024766928781398) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 2056371) (lf 131953072914478) (lf 2056371) (lf 2056371)) (node (lf 1876131) (lf 1130484879725854732) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 7231790286609372577804) (lf 3211559) (lf 3211559))) (node (node (lf 1269907) (lf 9371765731446508404766) (lf 1269907) (lf 1269907)) (node (lf 11953832472922519257092) (lf 7896071254737473241142) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9150666052579048063176) (lf 85222217875478) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178857) (lf 828752501322055700) (lf 3178857) (lf 3178857))) (node (node (lf 1400875) (lf 1008905279020367912) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1117024661869101120) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880243) (lf 138001864130628) (lf 16577880243) (lf 16577880243)) (node (lf 13086867496) (lf 747687701318516772) (lf 13086867496) (lf 13086867496)))) (node (node (node (lf 1006706695) (lf 1135017070347386952) (lf 15570763880) (lf 1006706695)) (node (lf 11437260579116744491030) (lf 117659287601196) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728667) (lf 17047617662) (lf 1728667) (lf 1728667)) (node (lf 1148555360443678942) (lf 8559955857719852957704) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1712269) (lf 918821190502776862) (lf 1712269) (lf 1712269)) (node (lf 12953559221) (lf 9298167915131978907694) (lf 12953559221) (lf 12953559221)) (node (lf 7852564517) (lf 1071941932861472780) (lf 7852564517) (lf 7852564517)) (node (lf 3424565) (lf 8560226075896518934540) (lf 3424565) (lf 3424565))) (node (node (lf 1843359) (lf 7896125284738862252062) (lf 1843359) (lf 1843359)) (node (lf 118210990497927) (lf 1008906378532208694) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980517093) (lf 101166076878884) (lf 16980517093) (lf 16980517093)) (node (lf 3187075) (lf 9932505108) (lf 3187075) (lf 3187075))) (node (node (lf 846771849111306380) (lf 1008918473160097832) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197556239) (lf 16107765832) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298276040563618513076) (lf 936856485035114564) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 918841537910636588) (lf 1071957877390688292) (lf 918841537910636588) (lf 918841537910636588)))) (node (node (node (lf 13355835527) (lf 1597518) (lf 127557308317776) (lf 13355835527)) (node (lf 7010591510958326464662) (lf 9372062976718496792620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338135) (lf 9372081019704308629600) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 8560036922513145774088) (lf 3547567) (lf 3547567))) (node (node (lf 98966046916740) (lf 8264916051025648255006) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523341855) (lf 918833285265195060) (lf 8523341855) (lf 8523341855)) (node (lf 7047274535) (lf 101165472792590) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 8781388847497343172622) (lf 3195205) (lf 3195205))) (node (node (lf 99517413499013) (lf 138549069316126) (lf 99517413499013) (lf 99517413499013)) (node (lf 4899528713) (lf 9371954895824997842998) (lf 4899528713) (lf 4899528713)) (node (lf 69826438324271) (lf 1130511269750145062) (lf 69826438324271) (lf 69826438324271)) (node (lf 783715955963707422) (lf 134150351650836) (lf 783715955963707422) (lf 783715955963707422))) (node (node (lf 131404458746023) (lf 131956428505128) (lf 131404458746023) (lf 131404458746023)) (node (lf 15101206733) (lf 1144026463994495052) (lf 15101206733) (lf 15101206733)) (node (lf 140204444672183) (lf 1071965573368102982) (lf 140204444672183) (lf 140204444672183)) (node (lf 107214061289518) (lf 134151425392676) (lf 107214061289518) (lf 107214061289518))))) (node (node (node (node (lf 1204363) (lf 918834390481076278) (lf 107764488110128) (lf 1204363)) (node (lf 16308936883) (lf 100067101294636) (lf 16308936883) (lf 16308936883)) (node (lf 135804116066455) (lf 16912449614) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131113) (lf 1099005862830047336) (lf 8121131113) (lf 8121131113))) (node (node (lf 11610988683) (lf 16644595832) (lf 11610988683) (lf 11610988683)) (node (lf 11585104751533025017898) (lf 900815588220796974) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 123709958095056) (lf 1130531058946473992) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359007) (lf 7674737322161552801800) (lf 3359007) (lf 3359007))) (node (node (lf 819742003734659206) (lf 98966650126366) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115624304824) (lf 9298122882434240004148) (lf 106115624304824) (lf 106115624304824)) (node (lf 13282196222757368004648) (lf 882790749048438804) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359067) (lf 130851414065166) (lf 3359067) (lf 3359067))) (node (node (lf 26940786663461) (lf 94563234840616) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 136352327729216) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194345) (lf 114359611818032) (lf 16175194345) (lf 16175194345)) (node (lf 94568939094056) (lf 1107967979624464406) (lf 94568939094056) (lf 94568939094056)))) (node (node (node (lf 9463472261) (lf 918844280247222339) (lf 16375513136) (lf 9463472261)) (node (lf 134702591025317) (lf 7896107278036934131756) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696389844770111562) (lf 1144052852273938510) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2056435) (lf 16510050422) (lf 2056435) (lf 2056435))) (node (node (lf 9961593105864873598982) (lf 138554572562556) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9224227824150015983770) (lf 117659421818926) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892515) (lf 747682759690207244) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 738667307924226060) (lf 3326247) (lf 3326247))) (node (node (lf 156136825323532) (lf 7896071241543333707806) (lf 156136825323532) (lf 156136825323532)) (node (lf 112713432342661) (lf 900819986267308086) (lf 112713432342661) (lf 112713432342661)) (node (lf 1117024664621465800) (lf 891797948437413910) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3342697) (lf 90169885884436) (lf 3342697) (lf 3342697))) (node (node (lf 15772000427) (lf 1135007169977434152) (lf 15772000427) (lf 15772000427)) (node (lf 13758980237) (lf 9372062987713613070400) (lf 13758980237) (lf 13758980237)) (node (lf 68727597867061) (lf 138002669437008) (lf 68727597867061) (lf 68727597867061)) (node (lf 16107724840) (lf 8560036937906308562980) (lf 16107724840) (lf 16107724840)))) (node (node (node (lf 1543626759) (lf 13690830883) (lf 8560181070686570725444) (lf 1543626759)) (node (lf 11437512784544503480342) (lf 138550008840236) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810525) (lf 1080987070233313366) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 7231799291609604079624) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1543675923) (lf 131951998861342) (lf 1543675923) (lf 1543675923)) (node (lf 16980091061) (lf 9372062977818008420398) (lf 16980091061) (lf 16980091061)) (node (lf 15638241477) (lf 1107970729880502284) (lf 15638241477) (lf 15638241477)) (node (lf 3359035) (lf 81373390077966) (lf 3359035) (lf 3359035))) (node (node (lf 319523) (lf 9371864810638310735902) (lf 319523) (lf 319523)) (node (lf 1035937878814244998) (lf 1144014369366589494) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980517037) (lf 1130512369127571492) (lf 16980517037) (lf 16980517037)) (node (lf 3416479) (lf 1044936278552674324) (lf 3416479) (lf 3416479))) (node (node (lf 26941189316623) (lf 16106766376) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 8265105225299742343240) (lf 1712209) (lf 1712209)) (node (lf 1135043461982748852) (lf 1071964473856475204) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 963877534184423468) (lf 8781532974780047196196) (lf 963877534184423468) (lf 963877534184423468)))) (node (node (node (lf 7305658333200028598407) (lf 136347495546915) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653869361651826838) (lf 8264952088618760306734) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523604055) (lf 9372081032898448162936) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 882780298319101960) (lf 3293449) (lf 3293449))) (node (node (lf 98966046916740) (lf 9371720695450234617886) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114341567) (lf 9371864822732938641460) (lf 17114341567) (lf 17114341567)) (node (lf 7986798663) (lf 936833944174329870) (lf 7986798663) (lf 7986798663)) (node (lf 3342661) (lf 7674593210272011567118) (lf 3342661) (lf 3342661))) (node (node (lf 1026915284114751620) (lf 9150548917749667250206) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 9372062982216054931510) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503516619794991923246) (lf 1130517866820010022) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 900806791725080606) (lf 7231862349700968775702) (lf 900806791725080606) (lf 900806791725080606))) (node (node (lf 1071952929991475342) (lf 136355548954664) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16174948553) (lf 136353133035596) (lf 16174948553) (lf 16174948553)) (node (lf 140204310421719) (lf 1107994370387132486) (lf 140204310421719) (lf 140204310421719)) (node (lf 1008901984982138926) (lf 11140464678) (lf 1008901984982138926) (lf 1008901984982138926)))))) (node (node (node (node (node (lf 90119) (lf 864790095440904244) (lf 12349390886) (lf 90119)) (node (lf 35737416622125) (lf 7895990184446622285868) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309182611) (lf 9371954907919625748556) (lf 16309182611) (lf 16309182611)) (node (lf 135805189939383) (lf 1130531063778312272) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 13490004101) (lf 14362632278) (lf 13490004101) (lf 13490004101)) (node (lf 136902151184565) (lf 7896026214343152943150) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101321431) (lf 738675560167014408) (lf 15101321431) (lf 15101321431)) (node (lf 3211535) (lf 882806691161735176) (lf 3211535) (lf 3211535))) (node (node (lf 5838725143) (lf 95668115193886) (lf 5838725143) (lf 5838725143)) (node (lf 17114325167) (lf 1135006070466002996) (lf 17114325167) (lf 17114325167)) (node (lf 15638257863) (lf 1098963530759962638) (lf 15638257863) (lf 15638257863)) (node (lf 3293511) (lf 936849887092932622) (lf 3293511) (lf 3293511))) (node (node (lf 88858040197222780681601030) (lf 9298167906335885885470) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416009) (lf 112163071557696) (lf 5436416009) (lf 5436416009)) (node (lf 140203907735783) (lf 1098969578946330662) (lf 140203907735783) (lf 140203907735783)) (node (lf 13087522846) (lf 747680004737122326) (lf 13087522846) (lf 13087522846)))) (node (node (node (lf 1089541) (lf 1116992774085738550) (lf 891820483057057840) (lf 1089541)) (node (lf 64324987297813) (lf 9297978762848117375020) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553853078) (lf 1135024762163740750) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905708437736) (lf 16846225512) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 112711552835717) (lf 17046683715) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056381) (lf 8265060175009817395246) (lf 2056381) (lf 2056381)) (node (lf 843843) (lf 1107970729612066824) (lf 843843) (lf 843843)) (node (lf 3522847) (lf 114358336749576) (lf 3522847) (lf 3522847))) (node (node (lf 7896026205551422750854) (lf 7379517371482252951582) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 680003) (lf 9371954894725486215220) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 1130531059751780372) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375457) (lf 7305586274501646270484) (lf 3375457) (lf 3375457))) (node (node (lf 57727112241161) (lf 11677319208) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044945627757707400) (lf 9150548936441364922432) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1990771) (lf 138004682096688) (lf 1990771) (lf 1990771)) (node (lf 98966985670696) (lf 12349259798) (lf 98966985670696) (lf 98966985670696)))) (node (node (node (lf 11074117765) (lf 13422362691) (lf 13154844740) (lf 11074117765)) (node (lf 9002857885867424759956) (lf 9371864818334892130348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810587) (lf 139652339056726) (lf 1810587) (lf 1810587)) (node (lf 1711436586065559612) (lf 5534689829625983565832) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 783713206178758790) (lf 1144052856904466556) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8389140541) (lf 139649654702126) (lf 8389140541) (lf 8389140541)) (node (lf 1990819) (lf 138001058463756) (lf 1990819) (lf 1990819)) (node (lf 3506479) (lf 8781388846397831544844) (lf 3506479) (lf 3506479))) (node (node (lf 1288081174635470870) (lf 900806792127774750) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1026932878448541828) (lf 112162400469046) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925291) (lf 1071941933532561430) (lf 1925291) (lf 1925291)) (node (lf 3482023) (lf 8560036929110215540756) (lf 3482023) (lf 3482023))) (node (node (lf 26941055131685) (lf 13422362664) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758931085) (lf 13422411848) (lf 13758931085) (lf 13758931085)) (node (lf 136905641320629) (lf 134152767889524) (lf 136905641320629) (lf 136905641320629)) (node (lf 139648916504616) (lf 891802890870849572) (lf 139648916504616) (lf 139648916504616)))) (node (node (node (lf 4765048839) (lf 131955086876748) (lf 9076843027138708570180) (lf 4765048839)) (node (lf 135802505339063) (lf 9298122878036193493036) (lf 135802505339063) (lf 135802505339063)) (node (lf 761933) (lf 1144046261109768278) (lf 761933) (lf 761933)) (node (lf 3227907) (lf 828752500516749320) (lf 3227907) (lf 3227907))) (node (node (lf 14161191059) (lf 6641602572536254922782) (lf 14161191059) (lf 14161191059)) (node (lf 4362592287) (lf 105565196386356) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 698140415144149006) (lf 16443547845) (lf 16443547845)) (node (lf 3408193) (lf 8781325797102559870990) (lf 3408193) (lf 3408193))) (node (node (lf 1400995) (lf 1116979577060179998) (lf 1400995) (lf 1400995)) (node (lf 4899528773) (lf 138550679928886) (lf 4899528773) (lf 4899528773)) (node (lf 1135039063198040268) (lf 11007123492) (lf 1135039063198040268) (lf 1135039063198040268)) (node (lf 3383707) (lf 7305793440084505690132) (lf 3383707) (lf 3383707))) (node (node (lf 34637770711055) (lf 15033172008) (lf 34637770711055) (lf 34637770711055)) (node (lf 1513254010252525640) (lf 9150593976835685220424) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 69826975031351) (lf 1130538759554515012) (lf 69826975031351) (lf 69826975031351)) (node (lf 1144021519279570988) (lf 9076689887159191650340) (lf 1144021519279570988) (lf 1144021519279570988))))) (node (node (node (node (lf 1204357) (lf 13087703092) (lf 7674737338654227218470) (lf 1204357)) (node (lf 1369129474381430828) (lf 8264952087519248678956) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839052823) (lf 9298276018015710412876) (lf 5839052823) (lf 5839052823)) (node (lf 9150697582724241866934) (lf 1130537660848177232) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11476787339) (lf 15033172035) (lf 11476787339) (lf 11476787339)) (node (lf 136352328261814) (lf 9371765740242601426990) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967038111) (lf 101165472743432) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 12349145096) (lf 3424537) (lf 3424537))) (node (node (lf 47832447049751) (lf 9150368773764572102686) (lf 47832447049751) (lf 47832447049751)) (node (lf 1441187619047702576) (lf 16107601972) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040911015) (lf 675621316220600340) (lf 16040911015) (lf 16040911015)) (node (lf 3359055) (lf 7674728318260832927758) (lf 3359055) (lf 3359055))) (node (node (lf 100617059360903) (lf 1144046257351671838) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 12885540928) (lf 128106595147973) (lf 128106595147973)) (node (lf 140203773452463) (lf 16845684774) (lf 140203773452463) (lf 140203773452463)) (node (lf 131952335372318) (lf 8781397859094644441110) (lf 131952335372318) (lf 131952335372318)))) (node (node (node (lf 4630585349) (lf 12885450816) (lf 936857579513495600) (lf 4630585349)) (node (lf 101716973740197) (lf 8265006130714777223212) (lf 101716973740197) (lf 101716973740197)) (node (lf 712777) (lf 1135030259721961550) (lf 712777) (lf 712777)) (node (lf 136905708339384) (lf 1130538762373087342) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 43432789794827) (lf 1117010366271782998) (lf 43432789794827) (lf 43432789794827)) (node (lf 2056383) (lf 11677581358) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 698136016963354636) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 5534689831825006821388) (lf 3309861) (lf 3309861))) (node (node (lf 172041) (lf 7896026205547059920926) (lf 172041) (lf 172041)) (node (lf 1728707) (lf 9372080995515052818484) (lf 1728707) (lf 1728707)) (node (lf 132506789388489) (lf 738675561106538518) (lf 132506789388489) (lf 132506789388489)) (node (lf 3539297) (lf 82473304375316) (lf 3539297) (lf 3539297))) (node (node (lf 57727649128457) (lf 918833285130780712) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980235) (lf 9150593972437638709312) (lf 13758980235) (lf 13758980235)) (node (lf 16577896691) (lf 1269808) (lf 16577896691) (lf 16577896691)) (node (lf 112161125400616) (lf 108861718052886) (lf 112161125400616) (lf 112161125400616)))) (node (node (node (lf 13221798021) (lf 963880284506996808) (lf 1044949475108126800) (lf 13221798021)) (node (lf 1499191) (lf 1116987273641574444) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 139653010145376) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902398014) (lf 7231790284410349322248) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1171593) (lf 819741997224230942) (lf 1171593) (lf 1171593)) (node (lf 499757) (lf 9298122879135705120814) (lf 499757) (lf 499757)) (node (lf 7047258181) (lf 936833944040112140) (lf 7047258181) (lf 7047258181)) (node (lf 3309873) (lf 12349177868) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 9371846796239801221150) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 9371864823832450269238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175161517) (lf 16845553686) (lf 16175161517) (lf 16175161517)) (node (lf 3277175) (lf 936830091722620948) (lf 3277175) (lf 3277175))) (node (node (lf 11068316684945203691532) (lf 1117002666804314152) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535523106831) (lf 1144024264971239496) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905641205941) (lf 2056376) (lf 136905641205941) (lf 136905641205941)) (node (lf 819749701120606252) (lf 882806693040783396) (lf 819749701120606252) (lf 819749701120606252)))) (node (node (node (lf 13355786375) (lf 1144026468625399884) (lf 114362497499206) (lf 13355786375)) (node (lf 135801968418983) (lf 9371954890327439704108) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353229) (lf 1135039062526099552) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 828753600028393480) (lf 3350935) (lf 3350935))) (node (node (lf 172051) (lf 774706002561171486) (lf 172051) (lf 172051)) (node (lf 8523341879) (lf 7527172400960118521908) (lf 8523341879) (lf 8523341879)) (node (lf 7449944167) (lf 1130494775464869902) (lf 7449944167) (lf 7449944167)) (node (lf 3522881) (lf 7231862345302922264590) (lf 3522881) (lf 3522881))) (node (node (lf 88253503491431971867082756) (lf 123155906297886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729796874311) (lf 9371909859828724056118) (lf 57729796874311) (lf 57729796874311)) (node (lf 1135035764260307116) (lf 101166211096614) (lf 1135035764260307116) (lf 1135035764260307116)) (node (lf 3539327) (lf 8560181044298291658772) (lf 3539327) (lf 3539327))) (node (node (lf 91277957943850287122169870) (lf 1008923970718318632) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178579145) (lf 13690847308) (lf 132505178579145) (lf 132505178579145)) (node (lf 136905775538359) (lf 1130517868967493702) (lf 136905775538359) (lf 136905775538359)) (node (lf 900815587818102830) (lf 9076843009546522525732) (lf 900815587818102830) (lf 900815587818102830))))) (node (node (node (node (lf 1204359) (lf 1116991674574110772) (lf 127554489745446) (lf 1204359)) (node (lf 92487031301390908245950482) (lf 9371756731943835041836) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164807) (lf 15033172046) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393833) (lf 16846028880) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5167489035) (lf 1966275) (lf 5167489035) (lf 5167489035)) (node (lf 516147) (lf 1080969475362652206) (lf 516147) (lf 516147)) (node (lf 1585320401457348688) (lf 1130512367248523272) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473693) (lf 9002893888271801679880) (lf 3473693) (lf 3473693))) (node (node (lf 118208171532423) (lf 7084360459103108497438) (lf 118208171532423) (lf 118208171532423)) (node (lf 175926223011888) (lf 8265105214304626065460) (lf 175926223011888) (lf 175926223011888)) (node (lf 9076870068535266164902) (lf 85222083657748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244369) (lf 8560226076996030562318) (lf 3244369) (lf 3244369))) (node (node (lf 1035923583015338118) (lf 783720896249823272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147913) (lf 117660629778496) (lf 128106595147913) (lf 128106595147913)) (node (lf 1144046262788374702) (lf 138001863180336) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 1135014319085289502) (lf 936831191234248726) (lf 1135014319085289502) (lf 1135014319085289502)))) (node (node (node (lf 2483200005) (lf 1116998271643877440) (lf 13959299120) (lf 2483200005)) (node (lf 103916265447573) (lf 7527172396562072010796) (lf 103916265447573) (lf 103916265447573)) (node (lf 991305) (lf 139654083887182) (lf 991305) (lf 991305)) (node (lf 1040507) (lf 1130538762775740532) (lf 1040507) (lf 1040507))) (node (node (lf 9961593097067773902854) (lf 1144031964036055126) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1400987) (lf 1116988373153202222) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 698140415009931276) (lf 1925351) (lf 1925351)) (node (lf 3227943) (lf 6051207673089068548108) (lf 3227943) (lf 3227943))) (node (node (lf 1269899) (lf 7379562407478526738462) (lf 1269899) (lf 1269899)) (node (lf 97926681079912863791333380) (lf 8265006136212335362102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117024664621465828) (lf 137998776008726) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3211625) (lf 7231862348601457147924) (lf 3211625) (lf 3211625))) (node (node (lf 3154485291) (lf 12214255656) (lf 3154485291) (lf 3154485291)) (node (lf 12249052440094493458444) (lf 1135039060378615872) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9224480056519836713138) (lf 108864000450630) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 1335336) (lf 828753601907441700) (lf 1335336) (lf 1335336)))) (node (node (node (lf 1543577607) (lf 1144024269602144328) (lf 15973417070) (lf 1543577607)) (node (lf 11437512784544503578662) (lf 123156845821996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2056395) (lf 138555109113976) (lf 2056395) (lf 2056395)) (node (lf 1148555360443678910) (lf 81372987424776) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1712265) (lf 10603528222) (lf 1712265) (lf 1712265)) (node (lf 12953559213) (lf 9371954891426951331886) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 1130534357749841932) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 5534689832924518449166) (lf 3359031) (lf 3359031))) (node (node (lf 1843393) (lf 8265060166213724373022) (lf 1843393) (lf 1843393)) (node (lf 127008023044231) (lf 131953609785398) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175112397) (lf 882795697320525860) (lf 16175112397) (lf 16175112397)) (node (lf 3219847) (lf 882806691967041556) (lf 3219847) (lf 3219847))) (node (node (lf 1433647) (lf 1135019264605519912) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 136352864600136) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135043461982863540) (lf 1130517868833275972) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 107213927071788) (lf 12349374500) (lf 107213927071788) (lf 107213927071788)))) (node (node (node (lf 11208417415) (lf 117658683621454) (lf 130855843250256) (lf 11208417415)) (node (lf 9076653869361651925158) (lf 7527082325669036064814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338127) (lf 1135043461646352504) (lf 6510338127) (lf 6510338127)) (node (lf 3178761) (lf 8781397851398063046664) (lf 3178761) (lf 3178761))) (node (node (lf 10000416900) (lf 1080958479172468766) (lf 10000416900) (lf 10000416900)) (node (lf 12953575607) (lf 112162266251316) (lf 12953575607) (lf 12953575607)) (node (lf 7986864231) (lf 882790748645785614) (lf 7986864231) (lf 7986864231)) (node (lf 3227973) (lf 9002749776382260445198) (lf 3227973) (lf 3227973))) (node (node (lf 125906229502117) (lf 139648580960286) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 1117024661198012470) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076637231) (lf 891803996086911014) (lf 61030076637231) (lf 61030076637231)) (node (lf 783713201077731358) (lf 6125057705276382412822) (lf 783713201077731358) (lf 783713201077731358))) (node (node (lf 131403384938639) (lf 1117015860944044072) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948557) (lf 117661435084876) (lf 16174948557) (lf 16174948557)) (node (lf 136905775440087) (lf 1130534361642156102) (lf 136905775440087) (lf 136905775440087)) (node (lf 11677491246) (lf 101166210220070) (lf 11677491246) (lf 11677491246))))) (node (node (node (node (lf 1597579) (lf 12215148598) (lf 114361557975088) (lf 1597579)) (node (lf 12282388627) (lf 7896026213243641315372) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 17046683726) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554793) (lf 1130537662458789992) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13758472331) (lf 16912769148) (lf 13758472331) (lf 13758472331)) (node (lf 1564861) (lf 109962840309806) (lf 1564861) (lf 1564861)) (node (lf 843877) (lf 1071941932593037320) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 8560181037701221892104) (lf 3408159) (lf 3408159))) (node (node (lf 963857191810515078) (lf 7896017198347805163550) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1597507) (lf 9371909858729212428340) (lf 1597507) (lf 1597507)) (node (lf 13282128667113555558440) (lf 891797948303196180) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391835) (lf 6124994653782087483412) (lf 3391835) (lf 3391835))) (node (node (lf 22542605918217) (lf 11543085096) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 138551351017536) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175194321) (lf 138002668585008) (lf 16175194321) (lf 16175194321)) (node (lf 107213926793256) (lf 10066722838) (lf 107213926793256) (lf 107213926793256)))) (node (node (node (lf 10000343173) (lf 918844288233209928) (lf 16509747248) (lf 10000343173)) (node (lf 134702591025301) (lf 918828887218683948) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827037) (lf 123159664394326) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 16846340214) (lf 2056427) (lf 2056427))) (node (node (lf 11745222795) (lf 138554572824700) (lf 11745222795) (lf 11745222795)) (node (lf 1548349) (lf 123156980039726) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 1130494775330652172) (lf 1990891) (lf 1990891)) (node (lf 3457321) (lf 828752500785184780) (lf 3457321) (lf 3457321))) (node (node (lf 156136825651220) (lf 8265006123018195828766) (lf 156136825651220) (lf 156136825651220)) (node (lf 1026932878649893058) (lf 109963377180726) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1117024664621449416) (lf 1130512368188047382) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3162479) (lf 747678905225494548) (lf 3162479) (lf 3162479))) (node (node (lf 11745452171) (lf 1144014369366392872) (lf 11745452171) (lf 11745452171)) (node (lf 14027432133) (lf 9372081002112122585152) (lf 14027432133) (lf 14027432133)) (node (lf 68727329300533) (lf 127555698122856) (lf 68727329300533) (lf 68727329300533)) (node (lf 136350381572136) (lf 8781397866791225835556) (lf 136350381572136) (lf 136350381572136)))) (node (node (node (lf 2617368583) (lf 13691543628) (lf 108864805060676) (lf 2617368583)) (node (lf 101717107957927) (lf 139649520484396) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321741) (lf 9150593984532266614870) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 7305586267904576503816) (lf 3162371) (lf 3162371))) (node (node (lf 3422724115) (lf 1116979577059868702) (lf 3422724115) (lf 3422724115)) (node (lf 16980091053) (lf 9372080992216517935150) (lf 16980091053) (lf 16980091053)) (node (lf 15638241445) (lf 1130538755796418572) (lf 15638241445) (lf 15638241445)) (node (lf 3391803) (lf 6051207674188580175886) (lf 3391803) (lf 3391803))) (node (node (lf 352291) (lf 10603839518) (lf 352291) (lf 352291)) (node (lf 8486466154191170060422) (lf 117659958689846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16174915757) (lf 1044925283906158628) (lf 16174915757) (lf 16174915757)) (node (lf 3441021) (lf 1071957876316946452) (lf 3441021) (lf 3441021))) (node (node (lf 61026184060967) (lf 136347495546920) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523156041) (lf 1080981571735568456) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023543) (lf 1130534361507938372) (lf 2023543) (lf 2023543)) (node (lf 131952939393068) (lf 9076680879959936892964) (lf 131952939393068) (lf 131952939393068)))) (node (node (node (lf 1122313) (lf 136352529055822) (lf 1122313) (lf 1122313)) (node (lf 9076653868811560468630) (lf 1080962878292787246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054815) (lf 107762542403652) (lf 6376054815) (lf 6376054815)) (node (lf 3326217) (lf 936823494652854280) (lf 3326217) (lf 3326217))) (node (node (lf 12080816260) (lf 6715398556030482104350) (lf 12080816260) (lf 12080816260)) (node (lf 12819292335) (lf 12080234548) (lf 12819292335) (lf 12819292335)) (node (lf 7986798631) (lf 1130517865209397262) (lf 7986798631) (lf 7986798631)) (node (lf 3162439) (lf 91268994875406) (lf 3162439) (lf 3162439))) (node (node (lf 1026919682161262724) (lf 9298122870339612098590) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047028805) (lf 9372080996614564446262) (lf 7047028805) (lf 7047028805)) (node (lf 13503584176538449985582) (lf 1044926383417786406) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 900827138461597726) (lf 7305649325995941199894) (lf 900827138461597726) (lf 900827138461597726))) (node (node (lf 1071961176664260750) (lf 139654083887144) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16175079633) (lf 138552156323916) (lf 16175079633) (lf 16175079633)) (node (lf 140204310421687) (lf 1130538759688732742) (lf 140204310421687) (lf 140204310421687)) (node (lf 131953073610798) (lf 882806693175001126) (lf 131953073610798) (lf 131953073610798)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 900818886352986164) (lf 7305793449980110340134) (lf 77978150488493595035746308)) (node (lf 35737416622121) (lf 8264925065921484406828) (lf 35737416622121) (lf 35737416622121)) (node (lf 1089988771729391762) (lf 1117024662674407500) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9372063017957968363734) (lf 1071971070926241872) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 109960357789828) (lf 14362001475) (lf 109960357789828) (lf 109960357789828)) (node (lf 105565532897460) (lf 8264961095818015064110) (lf 105565532897460) (lf 105565532897460)) (node (lf 17114603743) (lf 747682759421771784) (lf 17114603743) (lf 17114603743)) (node (lf 3244303) (lf 936849886690279432) (lf 3244303) (lf 3244303))) (node (node (lf 5838921751) (lf 7895990176750040891422) (lf 5838921751) (lf 5838921751)) (node (lf 17114325151) (lf 1144013269854961716) (lf 17114325151) (lf 17114325151)) (node (lf 15638257831) (lf 1107970730014720014) (lf 15638257831) (lf 15638257831)) (node (lf 3342663) (lf 1071957875914293262) (lf 3342663) (lf 3342663))) (node (node (lf 88859811084653856798556166) (lf 9371954882630858309662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 8265060184905422045248) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507192058031) (lf 1107976778201088038) (lf 132507192058031) (lf 132507192058031)) (node (lf 963859941058854942) (lf 828753600967917590) (lf 963859941058854942) (lf 963859941058854942)))) (node (node (node (lf 872488965) (lf 1135007172595253302) (lf 936856480001851440) (lf 872488965)) (node (lf 11363464594523139899412) (lf 9371765739143089799212) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076798001593970114710) (lf 1144031961552699470) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521933496) (lf 1099009161364930670) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 918828891447050372) (lf 17047249022) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564851) (lf 1080976072432517166) (lf 1564851) (lf 1564851)) (node (lf 843811) (lf 1130538755527983112) (lf 843811) (lf 843811)) (node (lf 3178789) (lf 127552476479496) (lf 3178789) (lf 3178789))) (node (node (lf 1543675913) (lf 7527091324072197799966) (lf 1543675913) (lf 1543675913)) (node (lf 1614019) (lf 1117024661063794740) (lf 1614019) (lf 1614019)) (node (lf 132506789404873) (lf 1071941933398343700) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408225) (lf 7674521155976508391444) (lf 3408225) (lf 3408225))) (node (node (lf 26940786647049) (lf 963865983540641832) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044949476249747592) (lf 9298122889031309770816) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986913395) (lf 138005084799024) (lf 7986913395) (lf 7986913395)) (node (lf 100066497314856) (lf 7674728322658879438870) (lf 100066497314856) (lf 100066497314856)))) (node (node (node (lf 13221601413) (lf 13423370312) (lf 936857586492899398) (lf 13221601413)) (node (lf 9002839869819446395028) (lf 11543363628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827027) (lf 16107962464) (lf 1827027) (lf 1827027)) (node (lf 1139548161054572732) (lf 6051198663690790535176) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 9597722761) (lf 774706000279437342) (lf 9597722761) (lf 9597722761)) (node (lf 4094074925) (lf 8265105211006091182126) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 882790748511567884) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178801) (lf 9002749775282748817420) (lf 3178801) (lf 3178801))) (node (node (lf 1288081174635470862) (lf 109961766567966) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1630279) (lf 7896125297933001785398) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 1098963531296833558) (lf 16040943819) (lf 16040943819)) (node (lf 3195253) (lf 91269397528596) (lf 3195253) (lf 3195253))) (node (node (lf 26941055082509) (lf 963880277192015912) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 963880277192065096) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104664576181) (lf 135252279517302) (lf 139104664576181) (lf 139104664576181)) (node (lf 139651063988264) (lf 1044925280483147812) (lf 139651063988264) (lf 139651063988264)))) (node (node (node (lf 9597689991) (lf 131955086164035) (lf 127556503011396) (lf 9597689991)) (node (lf 101717107859607) (lf 9371909854331165917228) (lf 101717107859607) (lf 101717107859607)) (node (lf 1024093) (lf 9298276023513268551766) (lf 1024093) (lf 1024093)) (node (lf 3260675) (lf 7231862342004387381256) (lf 3260675) (lf 3260675))) (node (node (lf 12013723795) (lf 7084324430306089467934) (lf 12013723795) (lf 12013723795)) (node (lf 8523358271) (lf 7896071253637961613364) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 1130485979371716622) (lf 16443547813) (lf 16443547813)) (node (lf 3440961) (lf 6125057700878335901710) (lf 3440961) (lf 3440961))) (node (node (lf 1466531) (lf 1134993975838097438) (lf 1466531) (lf 1466531)) (node (lf 57729259987013) (lf 139650191573046) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135039063198040236) (lf 16845668388) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3408255) (lf 7674728321559367811092) (lf 3408255) (lf 3408255))) (node (node (lf 61026049777679) (lf 1966120) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513262256791076936) (lf 9371954905720602493000) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 113038991888536552793096246) (lf 13154607172) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (node (lf 810743601377476654) (lf 108862657576996) (lf 810743601377476654) (lf 810743601377476654))))) (node (node (node (node (lf 1335429) (lf 963869287243235380) (lf 8560226090190170095654) (lf 1335429)) (node (lf 1369129474381430824) (lf 1080962878158569516) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 7986667543) (lf 9372062994310682837068) (lf 7986667543) (lf 7986667543)) (node (lf 9372063017957162926262) (lf 1107999867945271376) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7453250302387237781643) (lf 15033983072) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 136352328261812) (lf 7527136368864564609070) (lf 136352328261812) (lf 136352328261812)) (node (lf 17114587295) (lf 138001058430984) (lf 17114587295) (lf 17114587295)) (node (lf 3375389) (lf 7305793433487435923464) (lf 3375389) (lf 3375389))) (node (node (lf 100615985488019) (lf 9297942726354516951070) (lf 100615985488019) (lf 100615985488019)) (node (lf 175926223028284) (lf 136351522422836) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577781959) (lf 738675560972320788) (lf 16577781959) (lf 16577781959)) (node (lf 3457359) (lf 8560172033800502018062) (lf 3457359) (lf 3457359))) (node (node (lf 127005875364007) (lf 9298275992726942973982) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 963875879145553984) (lf 110514274869385) (lf 110514274869385)) (node (lf 1144046262788374758) (lf 12349300784) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 131951999082526) (lf 9076545764274534137878) (lf 131951999082526) (lf 131951999082526)))) (node (node (node (lf 1409392645) (lf 13087801408) (lf 13288128560) (lf 1409392645)) (node (lf 101716973740181) (lf 1080969475228434476) (lf 101716973740181) (lf 101716973740181)) (node (lf 991319) (lf 1144037459110920270) (lf 991319) (lf 991319)) (node (lf 136905574121656) (lf 15973179502) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 43432789794823) (lf 1135024764781297750) (lf 43432789794823) (lf 43432789794823)) (node (lf 1466539) (lf 963865983540903982) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 1130481581190922252) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 6051198665889813790732) (lf 3326245) (lf 3326245))) (node (node (lf 153933104447496) (lf 8264961087021922041886) (lf 153933104447496) (lf 153933104447496)) (node (lf 1613893) (lf 7527136373262611120182) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 747682760361295894) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162467) (lf 6125057704176870785044) (lf 3162467) (lf 3162467))) (node (node (lf 10920688686960707141640) (lf 12080021544) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1053954476615417994) (lf 9298167925027583557696) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443662547) (lf 2056240) (lf 16443662547) (lf 16443662547)) (node (lf 112163272884264) (lf 8560226081394077073430) (lf 112163272884264) (lf 112163272884264)))) (node (node (node (lf 7231862348606289805445) (lf 131954817695811) (lf 1107999869891428432) (lf 7231862348606289805445)) (node (lf 65424633258007) (lf 1135001672419491884) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728715) (lf 16644964472) (lf 1728715) (lf 1728715)) (node (lf 14093884496544365527102) (lf 7305577260705321746440) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1712271) (lf 864777994169024542) (lf 1712271) (lf 1712271)) (node (lf 8389107757) (lf 1080987067548958766) (lf 8389107757) (lf 8389107757)) (node (lf 7047258149) (lf 1044920335097200652) (lf 7047258149) (lf 7047258149)) (node (lf 3277107) (lf 7674728317161321299980) (lf 3277107) (lf 3277107))) (node (node (lf 8191210140077751713934) (lf 918821190637289502) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217821732469624815622) (lf 12214452278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980467917) (lf 747687708499165220) (lf 16980467917) (lf 16980467917)) (node (lf 3342711) (lf 1044916484390125588) (lf 3342711) (lf 3342711))) (node (node (lf 11611234469) (lf 1144024264971190312) (lf 11611234469) (lf 11611234469)) (node (lf 52232238784527) (lf 117661166649416) (lf 52232238784527) (lf 52232238784527)) (node (lf 139104664461493) (lf 891820488761327684) (lf 139104664461493) (lf 139104664461493)) (node (lf 864785697394393132) (lf 891813892295540772) (lf 864785697394393132) (lf 864785697394393132)))) (node (node (node (lf 10134610055) (lf 1335374) (lf 127556637229126) (lf 10134610055)) (node (lf 135802505322663) (lf 1144046258291195948) (lf 135802505322663) (lf 135802505322663)) (node (lf 138553499295948) (lf 1144046261780856928) (lf 138553499295948) (lf 138553499295948)) (node (lf 3482023) (lf 7231871349203642138632) (lf 3482023) (lf 3482023))) (node (node (lf 172037) (lf 94568603549726) (lf 172037) (lf 172037)) (node (lf 4228243487) (lf 109963242962996) (lf 4228243487) (lf 4228243487)) (node (lf 7986815079) (lf 85221681004558) (lf 7986815079) (lf 7986815079)) (node (lf 3547567) (lf 7305649321597894688782) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 16107421726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453641) (lf 1080987068085829686) (lf 44535120453641) (lf 44535120453641)) (node (lf 1135039062795190444) (lf 138001058676774) (lf 1135039062795190444) (lf 1135039062795190444)) (node (lf 89620801191966) (lf 8560226080294565445652) (lf 89620801191966) (lf 89620801191966))) (node (node (lf 91277957943850287122137102) (lf 131955757334568) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432137) (lf 131955086180428) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672231) (lf 1044943975603830854) (lf 140204444672231) (lf 140204444672231)) (node (lf 918829992434565166) (lf 127554355527716) (lf 918829992434565166) (lf 918829992434565166))))) (node (node (node (node (lf 1335431) (lf 1135006073083625524) (lf 130853024677926) (lf 1335431)) (node (lf 12282405043) (lf 7084369473998944649260) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068487) (lf 1966158) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147509) (lf 1071984265065775208) (lf 8121147509) (lf 8121147509))) (node (node (lf 5167751181) (lf 16644333688) (lf 5167751181) (lf 5167751181)) (node (lf 516139) (lf 9298023799943902789678) (lf 516139) (lf 516139)) (node (lf 15101321425) (lf 936833943771676680) (lf 15101321425) (lf 15101321425)) (node (lf 3490077) (lf 9076680864566774104072) (lf 3490077) (lf 3490077))) (node (node (lf 118209782210711) (lf 7379508364282998194206) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575609) (lf 1080981570393391156) (lf 12953575609) (lf 12953575609)) (node (lf 1908841) (lf 137998641790996) (lf 1908841) (lf 1908841)) (node (lf 3293521) (lf 8781587005880947834894) (lf 3293521) (lf 3293521))) (node (node (lf 1035927981061849222) (lf 900814488306286632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 123158187999296) (lf 128107132035269) (lf 128107132035269)) (node (lf 1144046262788341934) (lf 108862053597232) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 1144003926154002462) (lf 1044917583901753366) (lf 1144003926154002462) (lf 1144003926154002462)))) (node (node (node (lf 4630683653) (lf 1135012670153392192) (lf 15570108464) (lf 4630683653)) (node (lf 134702859493557) (lf 900814488709169196) (lf 134702859493557) (lf 134702859493557)) (node (lf 778333) (lf 1135043453861691470) (lf 778333) (lf 778333)) (node (lf 2072827) (lf 16375832692) (lf 2072827) (lf 2072827))) (node (node (lf 9961593105863866925062) (lf 1144031966183538774) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2056363) (lf 1135002771931119662) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 738675560435449868) (lf 1990887) (lf 1990887)) (node (lf 3260711) (lf 828744804203675660) (lf 3260711) (lf 3260711))) (node (node (lf 4093812749) (lf 7527136360068471586846) (lf 4093812749) (lf 4093812749)) (node (lf 11953940559313576148996) (lf 9150449851752004452406) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1080992019110461640) (lf 101165472858134) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3228009) (lf 7305649324896429572116) (lf 3228009) (lf 3228009))) (node (node (lf 11745468587) (lf 963870381587218472) (lf 11745468587) (lf 11745468587)) (node (lf 13758980293) (lf 1144046259633373248) (lf 13758980293) (lf 13758980293)) (node (lf 2007157) (lf 138001998348358) (lf 2007157) (lf 2007157)) (node (lf 1597480) (lf 7231871364596804927524) (lf 1597480) (lf 1597480)))) (node (node (node (lf 2617319431) (lf 112161125417036) (lf 16376070260) (lf 2617319431)) (node (lf 11437512784544503578646) (lf 16107536428) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1663131) (lf 139654620758136) (lf 1663131) (lf 1663131)) (node (lf 1148555360443547838) (lf 6124994647185017716744) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 114358739894408) (lf 963857187447570462) (lf 114358739894408) (lf 114358739894408)) (node (lf 16980123837) (lf 1117024660661141550) (lf 16980123837) (lf 16980123837)) (node (lf 1908965) (lf 1098963530625744908) (lf 1908965) (lf 1908965)) (node (lf 3408183) (lf 666610813397794830) (lf 3408183) (lf 3408183))) (node (node (lf 15033958558) (lf 9150503881753393463326) (lf 15033958558) (lf 15033958558)) (node (lf 1035945575462789314) (lf 1116992771199713334) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16175112365) (lf 891802896575283236) (lf 16175112365) (lf 16175112365)) (node (lf 3375485) (lf 891813891221798932) (lf 3375485) (lf 3375485))) (node (node (lf 26941189349415) (lf 639016) (lf 26941189349415) (lf 26941189349415)) (node (lf 100948774286038799349235726) (lf 138551887888456) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1117027414004498612) (lf 1044942876092203076) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 11544059948) (lf 7305793448880598712356) (lf 11544059948) (lf 11544059948)))) (node (node (node (lf 13355901063) (lf 117660831105102) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651925142) (lf 98967723868206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523620447) (lf 1144050660901109880) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 91268592222216) (lf 3211529) (lf 3211529))) (node (node (lf 12080816274) (lf 9150359766565317345310) (lf 12080816274) (lf 12080816274)) (node (lf 12953575599) (lf 8265060178308352278580) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 891797947900542990) (lf 7449927751) (lf 7449927751)) (node (lf 3260741) (lf 9076536752677232869390) (lf 3260741) (lf 3260741))) (node (node (lf 810742502000967812) (lf 8265105202209998159902) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436416069) (lf 1135039059707527222) (lf 5436416069) (lf 5436416069)) (node (lf 69826438094895) (lf 1130512369261789222) (lf 69826438094895) (lf 69826438094895)) (node (lf 819744752982736926) (lf 738672805482364950) (lf 819744752982736926) (lf 819744752982736926))) (node (node (lf 855780147877691534) (lf 1135030259721961512) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 132506252353737) (lf 123158993305676) (lf 132506252353737) (lf 132506252353737)) (node (lf 136905775440055) (lf 1098987171132375110) (lf 136905775440055) (lf 136905775440055)) (node (lf 963865988708352046) (lf 936839987327270950) (lf 963865988708352046) (lf 963865988708352046))))) (node (node (node (node (lf 1335443) (lf 12214362166) (lf 127555697705008) (lf 1335443)) (node (lf 16308953267) (lf 8264961094718503436332) (lf 16308953267) (lf 16308953267)) (node (lf 999917328870719638) (lf 1008923970718318670) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554745) (lf 1108013062084804712) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11610988677) (lf 16912449603) (lf 11610988677) (lf 11610988677)) (node (lf 1548467) (lf 9150485876150976970798) (lf 1548467) (lf 1548467)) (node (lf 876645) (lf 1130534357481406472) (lf 876645) (lf 876645)) (node (lf 3440927) (lf 108860778528776) (lf 3440927) (lf 3440927))) (node (node (lf 963870386419851410) (lf 8264952079822667284510) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 565315) (lf 1080987067951611956) (lf 565315) (lf 565315)) (node (lf 108807751456828358694338600) (lf 1130512368053829652) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490139) (lf 675621311187435540) (lf 3490139) (lf 3490139))) (node (node (lf 57727112241189) (lf 900815587817930792) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044949476249747652) (lf 139650862661696) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507192074449) (lf 127553751547952) (lf 132507192074449) (lf 132507192074449)) (node (lf 95660598951971) (lf 882806692101259286) (lf 95660598951971) (lf 95660598951971)))) (node (node (node (lf 11074084997) (lf 109956397858851) (lf 891820490707484740) (lf 11074084997)) (node (lf 134702322458773) (lf 112161729380396) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 16107880534) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 7231763262812585050120) (lf 2072701) (lf 2072701))) (node (node (lf 10671480967) (lf 1135043456478969976) (lf 10671480967) (lf 10671480967)) (node (lf 4362575925) (lf 16107552814) (lf 4362575925) (lf 4362575925)) (node (lf 1925315) (lf 85221546786828) (lf 1925315) (lf 1925315)) (node (lf 3375405) (lf 7231862344203410636812) (lf 3375405) (lf 3375405))) (node (node (lf 156136825651212) (lf 9150449838557864919070) (lf 156136825651212) (lf 156136825651212)) (node (lf 918844288368394372) (lf 7896107283534492270646) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925227) (lf 936833944711200790) (lf 1925227) (lf 1925227)) (node (lf 3244399) (lf 828753600833699860) (lf 3244399) (lf 3244399))) (node (node (lf 15772016811) (lf 1008911876090232872) (lf 15772016811) (lf 15772016811)) (node (lf 114912724033677) (lf 918844280381472840) (lf 114912724033677) (lf 114912724033677)) (node (lf 13724936103172250681444) (lf 138004280049768) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 136352529055784) (lf 91270471270436) (lf 136352529055784) (lf 136352529055784)))) (node (node (node (lf 4764852231) (lf 13690830915) (lf 8560226106682844512324) (lf 4764852231)) (node (lf 135802102669491) (lf 8265105209906579554348) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389402717) (lf 9371954913417183887446) (lf 8389402717) (lf 8389402717)) (node (lf 3187075) (lf 7674521149379438624776) (lf 3187075) (lf 3187075))) (node (node (lf 5570207763) (lf 1134993975837786142) (lf 5570207763) (lf 5570207763)) (node (lf 1564735) (lf 7527091336166825705524) (lf 1564735) (lf 1564735)) (node (lf 2007269) (lf 10403020812) (lf 2007269) (lf 2007269)) (node (lf 3506491) (lf 6124994650483552600078) (lf 3506491) (lf 3506491))) (node (node (lf 417827) (lf 963857187447881758) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 123157516910646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980418765) (lf 1071946881670430756) (lf 16980418765) (lf 16980418765)) (node (lf 3506557) (lf 1098979474081218580) (lf 3506557) (lf 3506557))) (node (node (lf 61026184060943) (lf 138546787237928) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412365) (lf 9150548940839411433544) (lf 53331750412365) (lf 53331750412365)) (node (lf 69827109511255) (lf 1098986071620747332) (lf 69827109511255) (lf 69827109511255)) (node (lf 1116987276527599660) (lf 8560181053094384680996) (lf 1116987276527599660) (lf 1116987276527599660)))) (node (node (node (lf 4899282953) (lf 138549404860494) (lf 4899282953) (lf 4899282953)) (node (lf 106115288719541) (lf 7527091332868290822190) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523604047) (lf 698134917183275016) (lf 8523604047) (lf 8523604047)) (node (lf 3195149) (lf 1044909887320358920) (lf 3195149) (lf 3195149))) (node (node (lf 1237015) (lf 7084333437505344225310) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 963869282075787316) (lf 12819292319) (lf 12819292319)) (node (lf 6912794663) (lf 1044920335231418382) (lf 6912794663) (lf 6912794663)) (node (lf 3211591) (lf 936826793187737614) (lf 3211591) (lf 3211591))) (node (node (lf 8412526040113556504708) (lf 9371909846634584522782) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899512329) (lf 109964048269376) (lf 4899512329) (lf 4899512329)) (node (lf 13503584176538181550126) (lf 1130531060959739942) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 918823944785068062) (lf 8560027923010472411158) (lf 918823944785068062) (lf 918823944785068062))) (node (node (lf 1071961176664227982) (lf 7379481350381815316524) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470512451469747699730) (lf 139651667968076) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140204310323415) (lf 13288824902) (lf 140204310323415) (lf 140204310323415)) (node (lf 1116999921649516590) (lf 936849888703545382) (lf 1116999921649516590) (lf 1116999921649516590)))))))
set_option maxRecDepth 524288 in
private def p29059 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a0a39fc74b0e7d44d689a820aa3d703140ea820aa3d3006c06251e7807a021a8f2c14b02391b6e3b286db0535478e16c8248a31f056c0d0918ea3c3020427f83210cfa19ec37087230e0e1ae41a781072325477e1ea91cb23b5477626b85410b3615a28edc4f707aa0d328ebc32923ad4766194850523af0e541ad51d582c6176a3a7c5e70e9e1aea878c16321e1474e16a81d2a3a317e421151cfa34645b21a1c327068547361a691cb816e47263438700895b12b42c951c78a0614d28e2c44f089210728e1c2af03ed44d689a86b0a3830a840fb51ad873646b28dfc26b024146ce1938047236546f6147828d05fe08be11a822f057546ee11e80f6a37312e425d8022a36f0c841289177232645fe8bf8704a36b0ca426b8047071a46ce1e28340882b105422c51b18bd2131a137c059230d09b6136826f057546be2cd91a48e9f1b843a746f982c6065a2dfc02d226216fc334c6690df146b626d8538a35708f42eb51a98a8215a28d3c269032d46962a08592a347054414651a18b3614042c9519f88120934090519d8b36164a8cdc6910d3946660df82baa32f00b4898519582b613f41288188a327056c27f8188a323141c87c518f83b6061a8c6c1d50189462e382917f030d4626021911aa30f0c8427d840b069d46162d385e6a307002400a80f4a3031bcc37f517f8e461ae28bec4bd0b3145ee8938732a2f307740c35131863e134419b442586520e3c89844238846111c21250cf80f2433a376c3270dd945a61289168a2ef13ec209834ea2eb1c8c33d427b80d2021a13cc279054e09ea8b9c4d90c4614e28b4c15b22d145c60ad81db030e02cc8b7c6b50d0f1d2c343516d801a002408d516b801204728b4c4f300c206228b3c5ad0c3e18321abc32906ad092e039835a848f092c14f8246a16f41f40a245db80f242da091c443087a0c0432b411f8246005408f45d58be643ca2b7c5db095e17522b5c56f095a15aa360c7450d8145962dd8b9c84cb13c428f425f84ca097c15d516381c6047239dc6e10e75458607180f88c1f15042b6460b8c1612dc307515f82c606662888198a2bb095c8adc7690db31d4436c51598c12181c138841ea2af1bfc3a3c7550e8d44e602c9138a2ab005c263515389fe0d36190834ca2a30c84032834ea29f085c15d514d85460ad40e9514b82c6143426351498b2e19d2897c36f225d451e286806b0329451604086a98d521d5433b51438e6e1b2e3a586caa283147489fc187227b165c39947178e461c5a89ac7530d8d44be8979135010144ee8938710a2730c841a6913781021bf489ac7530ce944ce0db81f6a26301041a145b1898e18ec2d88458a25f0c840ad86b10dfa06242f1834ea25b0b8c186512b85c60c3a894c2c3061d0cd618f83349d6700c401c8eb286930c841a451278ea61bf2892c44508ae0f1a0b7c15902dd448e0fb8592a23f18ec88f5121863e13341bc8334a23f16bc22c511d899a0df428f511b81c603d288cc48f060e196288bc6390916180c32b51158caa09a40ff511385d6040c0a2511185de02c40a3504f85c6413a887c2cf0c89443624a831122171ca439586eaa21318e417d8658a20f18dc32385ad09be131a07bc0f7001a03f2331c161007e139c11d817c8cc3001c331866086bf01dc1af51058c7217a432b84470b69440e24a864f22031d8c392468d8ea21a321afc3290836143c1af50ff860a196a87ec4db067943ee26e8536a1f3058c1338196a1ef13b429050f5899e05ba879c3010ca943c62838196a1df087c15d504f858a0c42826d04d0c32413a876c01b023943ae3a987328cb718e432d50e9864e05840268022a1cf0e3485950e589c20f0c1a2473d8ea61cf2334c6690e91438e6818d0108b14386274804d0681437e39186f8a1bb1d5435450db84460a2286cc3912167141486b46af809208fc07c466d8cda1aba047c135011d1a6e859869a86b30ca41ac50d786520d6a86ac51303f1433e19490cea18b11e42408a4a8d43431434d466f8ae207f21ebc3d70cde1a82320c6330c81434e2a0858ea1a318e40cc850d0a22196a867c51306b543362888196a197058c0cc50c981ce046a863c0e3023543163b28724a18706dc0fe50c186520d7a85fc3290a260d7a85ec1630a26066285dc46907d60f1a340c74b0d011c363b2870ca17316b42e846f38eaa1bca85bc513032d1c3e34887268cdf19bc38750b58eb21c9a859c7650ead42c637c87230d5942be36987510d25195631c8654a15b1bcc3aa8734a15716ec1658642a15315042b350a7836e07e229ec5030a6514ee29d84ab0a79429625b84bd0b1d428e25584ad0b1d428618a875ea13f1424304509d8ec61d5a84cc2c92131426e0b2816705751cbe319872ea13318cc23385bb0c85425e843830ea12b1b94348c75b0d21424e843830c8da31d6c368509186560cb422c508f845a422a846c217211706dc16c82baa113119c09e50878eb21b92842c21304ad1cbe23386428ddb13941a146a78d4e165e3a986b08b2b165425a85968ce719cc376465f8cbe1cbc25446c38eca1b0a3acc75b0eb1420e37190818eca1a6a83fc14720fb1dac351c72b0d451d8e3b28762a0f70c4434bc7630eca1b8a338c47508f2259218ac6710d2d0c4e18a8291062541e623082c3027941de23c82e50289301e60383df1861) (ReplayFast.packedGroup 6 0x3df206fc3ad011d03766ab8d5b08b102e67f4806904f6003401280410076037406f811d0242050412680b902a20f247558eed1dd20ecc6ac921d1dce210427f8ef30a02467c77591731dea134419a86f10b2e062c1038b82a33f48043598ef18de60cca6acd1911dd521067739153107f210438043c9879a017c91e83c9219a141c0ca81d501761a1434386f30e020d3424e84fb1fba3b241e7c3b306690f2602f83cd1d723edc91b8089016a07ce34286870de61c0409cc335093a0d3205cc27b001a01a408e81410242037c06e90d1007601040128fe91dde3b047eb8089076604e4283819503aa0ccc378868301720f447f084d70b3614da09ccfc51dde3b04044824d1f723f3c02e81db04d602cc7f2868709fa48e206fc06901ba434413d804101bd04de1e68fe681bf44547f440dd84f600340348fe9246a0474090824d107e03741338eeb079a3f3a06ec141007a00ec02080251fd203747788eef1d563bb477391fb0de2165c8c981a31dd103761e683c9079e3f7c6ac8ec11fae3cdc7dc8089063e47ec0ad805d0de2197434180df01ba02cc09c813703c207940f9483f9fd209ec020803b233e009441f8ef11d563bb41d991fb0dea210638a83e4907f01a413d800d024204740a092351fd2010401d919f007a009441f8841138649041338fcf1d7a3f347998fd100be48fa920d23b00be48f475c8fb71e5e3eec91fc08923f603b432e86f0a47b017c91187010d0e02d405d808903b63aea91dcfdf1f72068c7e2519f80d2467a91cc6b5031548de75c83b31f6d48d60348358a46742b4902519f86b2467c7ef83791fad48c61c183771fb148be90284cd006e48b639a922b8de6480a914d0810289489e1d883e4a44b13c41a6521980ba076c2798186a40b133428e513b89e20d3489d83e6a3ff0e0c7784b838b362e0a8bfd17f232547ee1d99120a36f18bc2d6862ca33f0db41b18fd8a31f13fc0ed9141a282454a8c5c02f0cc145de91184ff03b64502779c3cd07963bca8b7c0b722de061a8b8c1e707a22aca8acc40b1f91450638386bb030d44be2868194a22b0ddc1b58fd6a21f093408f50f787060dac7ef50f58a260d72868c50506b942ae27e912e8ecb4244902475b8a2245623aac07524311d4e02e91708b7f0dfc2df4751860244523a6c4f322811d2e27990f68e8b13dc8c5474182c643421dfc327077d1cc61b891fe8e57014c8fd472980ae463a391c065236d1c8619091768e3f056487a471d8c66443a0b6c15902d905c60ac817086630c7c1984333863e0cca19cc31f0671062e0ad818a830b056c0c2434f86420d3a0c3c15b030d192e31a864a8ca318d4328464d8c6a193238dc6332155190e319864286970c841a546458c661912327c6350c9d1bbe1be919e8d4b1bbc35246998dde1a62367c72b0d9d1b8639587288cd71b84335467d8dc219f2382c7230e091c2e3a2870a8d7b1d1435e46d38ea21b4a333c75b0ccd0a6e3ad829a8e131d6c38446dd8eca1b7236ac7650da908563a082148e331d043a647158e961c5233fc7550cfd19763a9865c89531cc4254443b8e4210ea36ec71b08751b3e38f843a8ccf1c7421d43ff8e320ffa14dc6dd053508563678214800f199c00346658cca001a32ec65d000d19ae3358006a44713fc03283cd069948862858356a3b7017c8ed519380ca464a137c37304dd092e194824aa28f058c8a3515380ca454a759c0351d6544462409110a1cb0c9c87250fd864e43f290fc50721f516d631d85b4838305940e046538c72194a32bc6390cad196631c8658832b058c0ca419382c6064a1d7c32b075d05fe0b0817e82fb05840be417982c205e20bdc16102f506460b18190867f0c9c19f4345864e0d12323c6370c8d0d76194835c880f0cb4203417782c205da0a7c131029d1cbe168872e86830c9c1a0433d864e0cf2866c075219947c628791f0a32301d48c851178602445a88cc639223142f603c90bca1c30c9c870521d80be019477343bf877e0d0290dc2af055209d290cc163023e030c0c852118d061bc289ec37d24210626279815b227a062290bc38f21ad07ce21d829b03e61c7a90ac06d21ad46ce04480b6a33f00dc19b5141834645028c0c50b21ad44fe2a08564a1d746041a646b189e21ac48758264a11b13848d946df85fa42320f9c72b0dbd065e0358163228e14340f881f3032d1bf603591a68d771b8435d46b182b60c8435886fd0312467c1a74197832e097612e82baa1ef068c0ad90f703ba44fa8a0c15b03ba4502909c48b21fd484601b911d215a0cda89ed13d0a3d43360b182712199483e8bd851ca41b179c2508518a417075408f8141017548260b182690a22064a07ec23501f9469e0b191a6a357187c8d54337863e133419b5207a12a0c2a8fec32123f9459e288826922cd481688f845901d2101a901c31f066d48060ad8188a317056c8ed81e72315066603a816304e206628ffc4cb0c3609922edc1630bb547f6206834ea2f3056c8bc45db84ce176a8fdc4f3231d47e626684ed0a3946ae2d684e52355469e28891a6a3ef054c08f467b8e4619ec04051f580f242fa39dc67d0e76147220bc73b0cf9105620b84148d9b19ec10587230d9947ce282835b86520d6a8f8c32900ee106c1ae435b86c20d6a881c477220547be2568536a3db13442e046838ea6)) (q (ReplayFast.packedGroup 6 0x17c278834d224e1ccc38187190e021a1c035810b22b23f2475d85190112128405b85e703aa09340c847a981120ecc3d44d5b85ea0c6a39ec033076604e61f287130e221bcc8938138826f03f402f8fe9079a02e403580ab06c204dc7e380d11d8602243448feb0a1a065437c81d5016e1a1c380834b230e10347f682711efd1a2602f91db03be472a09bc0fd0156017c7f483cd017201ac1b084f1069a1c0434381370a1a03440ca81d5016e022475e41379fd20f3402f80ab06c213c41a687010e2a0f9c219805f09e20d3489387330e021cfc28c849f1f8215ec7e940fd817201ac0558fe91f6e021439e8d571ab63f7c1cf81371dea14340cb86f904ce3df409480fd1e6d04de05c80d11d82022437e8fe50c323f147f480ab06c21a247f081df026e0f941d885228d131bf47f2861909de01ac28691470df2075412682671efa016c92080b70d121a0c38c873324193ede39e8fce9eef1d9c3274f759ef63afc02d91b29e6b06fc2634ef789be18ba77ad0bf24713bbe20785e69dcf099c905819097bf017c8ed834b081a3e022bdc1df0af52e0e25a85648e7b02e403590be826f13b438887150e7a1cdc2bd849f0a31042e30c8fc10dfa3f2206cd0ad0a3102e605c8ef8817710cc09b40b99f7e02e402f80ab06c23fa491187070d7613fc06c81db03160f3438086870176040c05c805f01560d847f492230e0e1aec27f80d903b60f343808687016e02240858b8281b302e47f480ab06c203647bb8bdf07363f0c06892230dfe056c02f83cd064248f475d808900663ae6080866097bf02ac1b080b91fd2488c38386bb0e021a1c27f805f079a0d1c7e581db0176062c0858103231d036691186ff02b6017c1e6832100d2034491e8ebb028202248b1811d1e6203648c5410b9dce02ea05cc0ab06c23fa405c8fb9072a01b41c7810b1f7603447db92371d720f9435bd2310ea502e67f480ab01723f9a09bc42b18c102e61b08395071e0344036805d1dde02e4279813703462f7c90c86b70b2e022439992051d7d02e60ed805d01723f647618ef381120ecc05b86830e220f92777cfc71f863aec279875307661bd438a8eef17be0f92777cfc71ddb1d4c3798735099a1462774c49102ad3b9e0a0910f03153b7628084d70b3614d2755c4d70a6904de0d1813697bf01b41e880b921821864287850b1fe12f7626c85030c3a14d2420c30105751a1685286108a4713841a243c98a16430219cc05d22ed04de90c85970a45042e1e890c10a163ef205cc3d12182142c7f540ab81720f24055806b21ea042c76e86851ddd042e055806b21ea3fa409b8fe901720f24055806b21ea042c0438025008200ec283819503aa07cc34283388f5302dc90883328d0b10345e7433980b63f5c7608fcf011243dc8b980b71fc61a1426886f3067107ce7be8f7b1d6a0f3402f8089076607cc05b410b815601ac87a83c901723fa4085805b010e0094020803b007a1ea41e6884117ba04a479c4bdd89e20d3437f88498de60cda420c1291e691ea602d8fdf1fae3b0479b831f0ea60ecc04480db0de21bd4341865d0d0221243d48099020a02cc1018fc48ea700cc8fd410b80d643d40438041007643aa055c3c901723fa43a9919f01563b747738eef10823bcc28080d11d56042c77591731dea13fc030840d069e1c0438187150e322f749238bde97bb184c3108ef704a2461251dc31b053e09ca420c0ab0ea6467c77783c91fd20344755884102170ec41d98ee91dd902ae3a983c901723fa451d83cd00be02ac7ba80d11d72022408580b5178f1a1c380840d0695042e044805f079a0c84080810510920d2c37f87010cc21c540198fb7244e3ba2055ca3b1fd20f3405c83c90ea6488c37f87070d762f74068923d24762f1c27f815b00be0c84209810b021a062c0ed80ab1d763f2433092490066136c7e1523b9fd202e41e48a3b079a2f74068923d24461c1c35d84ff00be040c0c581db1f812f7691187010d0e017c1e68f7703b602dc0448b8381a23ad251dc753233e3f9a492c9251292040c59f4925820e041449247539df20f2405c8fe9246a463c0688a3b079a3f7c7dc8fc51d8248ec2798089138e04143a94a3ba31e016c4e1923b17063eec75c8fb309e202241a687010d0e1c5405a80b707ca041410183b1246e2f7451d80410aae0d025c1c05b1706488c91e870702061aec0c581db1f95491e21983e8a48b022435b518f9efa0f348c751ff938e0414468511583b6061a332c665016d43de1d883b31fae3ba602084db06812e0e27984ff1fbd1ade0ed916e87933fa435b83c923fe467c1b58eee8d6f4454020806b010d0f267f49115008202e45c1923521ee0f2406892451dd202241b584db2492016c7dc81db248e3f94920825103161ad435b86870e3202dc91c85010dda14e47f186132309492628186210a71491e27584fd0a7218847f24b839fd22e0c88a804100da021a8c7cf7500ba3df47bf8f770346463a922c36b1f892a06557810d15013f467e88fb503463f02921c49d066919963438664a1d73ad47bf8f7d1ef613c41e6805f006643ac8fd5241881a103c7f252318e2a1bd288ad11500da434491845238e661486291849d0a4148fe2068eb4a4730f441e68fe0a46b01b41ac519f80da4342774c36b1d813566247814e97070dac7e743c986d6) (ReplayFast.packedGroup 6 0x346c0938d391b624b46133916ca59f04cc09881271aa634b4966c26702354b2e0258d0ea593321495781ad032a141c6ae52c782620ff40ab52c59962049c65a52c383be082a960c0c521c54afe2838194a57b020420b9204a577033c0fe52b9a572077c0ed8d80a573115c226844508a633ac0ee90e2a56f04d409880c4a56b35c40ed8cf4a56704cc09a92b29deb04d409880c503aa3bd2959c17b02c212c401147d385ca0c3a3e8c133026a1f443e98022a5634ab41cd92afa55e066c0d38c86a55f353c0d08c84a55b4ab40d481a31a9d4ab66ae819b1af94aae1938de6a55308ec0bc52a7812e04fa952c54b0aaa131a8fec3df08ba025c09f91fd07554a8e22f92a1a12e191294fc2e104a60c3c373c6d90dcd4a762309232a51b044408a80228ccf11dc31a84610ccd08fe11f928ca53706f40fe43ab88ba0eaa94cc5530a92131a2e7c5c70b9e131a94bc4b70956175a94ac3a90742141486052938e1e1252948c52706a20e7a8d4c59d23514a3e1bd83791d4d419e8318e99070e419a946c4e702fd4a2e18281ff8be2122c32b41fb83fe0aa40fd52898b124a02943d21b03f14a16339843aa507121c940c3050cb107b6058857703d949fe2888192a4fb117c38d527b887e108293cc071032149de17984830c9d49d6163816b045549ce271817aa47703ac91d527184ce01d4863466f815219ba937c6c503d949b603a8190a4d7138c0bc471d8be6195a362c6a30d890ed6231871c87570eac1da52698b96191a933c5710c9d49962fe860124c7155c2a684c6a48311ec920526185ce193292fc09f0136008a92ec2170489496e0db80c4a4b313841a15093a126190a907c483241d495e18690870c89495616e925388d6191a928c6d90d3d493e2868192a49b162418281f9249701c40fe52478ec6193a7fcc19d1ff149160c680c103ed49062ef864c829312040588148a47f138c0be523d85a2119c322523b8b6e09121ecc3ab07b148e607582468d0b142434252378aee193a919c0f10279489e23f920ea4231794326520f85da1784326520d818607f2851d0a32417140429b52018a0e064a345c68b025d47f63858694a3f70ebc22c468b8d221a2a8f4c0ff0bba09da8f2c4dd02f1476605889aaa39701dc1ac4ebb89aa3aea8e4c03f02f5467e1ca919ea36713fc0c3518fa28a3aea8c5c071026d049612681d5029601bc8f48124a30b01bc8f25179820e464a8bbc02b228a3f9a8acc13703ea045c062514780ae02028a1c4f3099e14728a0c4870cad43e60399180a1ef167c29b49ad81e226b233dc67b0d71042e038810a8d7f02240c280b3021219820f2c4cf005613cc02986770cea43742cb871f02e21cac1a5920104260b1c0f081e50db61afc0e550eb80520dfc9014fdb89d23f6a2bfc0490afd432e02280d69fe301d487c4fed8092139c11f817c9fd7011c19f44e589ca0d1220cc41921813f9e2678eba9fcb13a402683449fc71b941874fe18d96082a7efc4f106ea00ac39dc4cf0e751cfe26784ed0e7e3aea7eec02700a602027edc04d06851cee39d80809f930ec419a43bf87160efa7e2c0e31f8708e40794ec189da0f2c7604fbd89b60e5c1df4fbb80961bb21dfc047077d3ee627c91788aff13742bec23902f9128e2be84a30afd3ede03b90b29f030ec47bfc4d506693b162828ec49df313e40138ef8879f13541e74ec789ee009c7634f7d842e09da7bdc6fb0cfa02027bac4db06853cde03990b29df3079c77ac0811dcf45240c34ec989ee3b1e1e591389d8b0e441254ec38a260652760d20f06993afe02e92449d7700c40e3816e9d6b139c0be4eaf8416450c2904cb9887a10825efc03f010d2f1e26e817a8e7f437439a851c8e070f3489d4701881a0dac1a746f78a0e137437c819502fa1b7c0bd468789d205f22f3c4e902f515ee03691d8894300fc0bb449f80da42ca1a5c4f3034a061a0f9c4ff00ca07741e59140832f00dc199413783ea1434865410b83ea44ba07ed2330ea502e603191fc816f170c26340ab81563be205ac5a72262179c38c86f6815702e405a80ab07360e541b08fe90216127c09b806b0a0e06540ea80d1079a03f402f81f3247e3ad465b8cb906961bfc38086f30d0e02dc09480031d5e44c47638ebd0c4608f40cb8319051d07ce02f83cd011200cc05b8bc703e503f602f80fd1eea47241a54137893e042c7f480b9016a01ac0688507032a0754055839b06c20f3409b805f17be1bfc38086f30d0e1c5405b8003011244c491f8ec71d7a188c611843307cd127e0858fe9017202d403580d10a0e06540ea80ab07360d848c890cd079a127c75e805f079a3bca24fc05f1d7e3f7404491cb230d04de02f8fdb1d7e476c04491ca821702d405583951fcd03f62068f7a816b02e405583611fd203f41e6805f026e1bf406880b51fda3b0c27d8089069a1c0434380b703aa451c7f581df1f8d02d67f480fd079a017c055836109e20d343808687026e02e40358ee71fd20f3402f836109e20d34380868701a21bf408580b50942022434480b7093e07548a344a18c323b2224fc6191fe102d602f84f1069a449c39987030e321c0439f86870dfa01ac28c849f094215ec05a850d228e1be40ea824d016e0224764923f0bcd02d602f834d0e061c6438086871fe23b147c0840b0112179c08180b48217))) (q (q (ReplayFast.packedGroup 6 0x36b411f835b0a0a135c1948457056a0a8c2228fdf078e065c2a0859b0ad215940e98161098e3b74858c5c30c8d065e0138329026604d48588161004601249838057010219dc33a86f30b2e3ee47038ddb1a4e0ecc0cb5307a16204d4099832902c2008c02491e5825a3442858c02723ca35e46b88d4f1d760f3e85883cea3cb009c02b80810cee19d486e85971f72357c75d8dda9fcf35e46b88d4f0766071c51a4fdfa1ce0d6a4d2c38d1c5d0d6e1a3823f01b236b40998135199e32647018d7d004e068402b835b1c2e26946eb90e91aba035c96e918f093a3bd24d2c0570342009c1d9837b010219dc33a86f30b2e0cd424e8729030e3f7c67f435b80ae06840138133026a07747dc86b50d721b2c8ba820b0102071c1bd8d5d21d2375a11fc0d91b5a08fc4d28ccf1c2e326401391e5261a4c1c6be81a100ae3ee435986b921ba45d404083611fce33fc1ad91b9009601246eb8e1b1ab94c1e1948133026a058c2898023009601246eb8d5d034e3aec3569175260e0d6e1ad8fdca61b03644d28c99257704b469151e581b2269411f82b5055637bc95d91e4a6174b446a151e581b2269464c823f23ca385a983c0cf19fd47966d68ccf026a04c41b98d05018a33fa4d2cca923ca36b406782b5047e0aac0fe85a1134a141c28292b9261206844d549a5a3ca36b406782b5047e0aac0fe85a109ae4c1c0ca92b9261206844d25309997636046ba8d0519d54c1e1c88536a3cb04d409982a3056a47940e990e90b42135c1b091bb0a0a14da982c1f9256d4bfe013802d198d479611f82b505564aec95b823f1b5a4afc95c91e519524bfc1f790d923762a7297fc5a1054611142b58647019e4bfa981c1a71aa54bfe2d084d70ad212d4654823f1b5a0ad415581fd25fe06840ca85350c4635b297fc2b5047e0aac0fe85a109ae15a425a8dad032a4ae44d5522b8636055a8f2c4d7077a0e5c19e4ca585460ac4283853523ca4acc37c85cb00920a04122423f8a821674652922b047d4bd60158027196d4b5e38e858ea457135c8d485670a020a8c22682ab088a163c1f785330c8e187432b4e1b834e3aea11fcca5194203646d68ccf1932375c01392d7047e357475d84d50d5a45d470d918f1fba015c67f92d91af9386e1b08369230237ba11fcc992456138c8d492d725ea08fc02992d919fd08fe27191a907624b5c6508dd7010219dc379833509a2386c11f81971a4508fe024823ea5eb35f41f78057230202046f78675019e13fc973c5970e5233fa96bc5410342069c6be8d5d1b7a058c28684e325664b5c00884c6994b03646528e22a26f016489b826ea59b14042c74ca5a59a1134280859d0a820aac65252cd8a02167415182b503a6138c29a85010a82167415182b503a6138c222861d0c8e4b9c2b252718bd2163a915c135026643a41b09181195246ee6f383691bfd45668ac8381070e374a8accc9706f2324206cc0d9071232a28a3cdcf21ab138497a4fe7856a0aac09a8131018a43541254ca189c232827efc1d5256d38be87c80d69b97373c6b08d549a73049c69c44bd897a15b26e2ccb71992358602c8fde9a8f01943a64d0581120f543444cdf80be4732652c6570b1d1cfe0d48fe6826f0cec01140d981b232a409b8de71b5a06b4099813521d21cfc65b84cf0056148439a90dd02e2088c095812d196a32c4641c04b22c11cfe39f8135026643a40d68c8322ea1ce42904ca1877a46a2641c027026604c4040812b00ae354c69692cd1a9d1cfe0d68fe721ba1cd429041379b5a06b409981350c3618646f390e91942320c66b8dc51ac245dc39f805700a6389c6c28d0504d204da650c1ad19b6358c8bb873f00ae014c7158d8725b2341a641c135026643a419381ad19be35948bb873f00ae38ba06ccdad195206b46d680d90c3200b46a38c830de21bcc893873523f232948a38ca11bfe10bc1324ca19942142c2878e2a994b36b406c8d4719061bcc39a91f90c3213ac2788ca49a8f00b42668d0ba45619da132c059069d036606c81ad04ca19dc8ba86f30e724bfc88e426581b206b42668c830de61cd48fc911d25ee09942758ca589e6372c6508cc91be637ec6ba8fdd04d2462c67b4ca1889a114c09a90c11942361c2108e2b19b645647ee8d0699430d7c0958d4a990706b401686ef2262320c6618fdd0ea633cc0678db89907020464180571b0a46ec6884c83826202040958059190649c407b823d1a8d320e68e85db1a1503ee099804901e903662668c7f191a00cc07d81a90346321464380d90dde44c46418fed194103668d38ca509de036207dc0fb09de13cc65291a7190d03ee01984cd0266147c89e873519061bcc86e91311d763284642823d009203ea97fc4f309e213bc27692ff1952465c71b8e3b1c5f137c2d68e2f1b164c062a0914aa5ff0ca46ff52fd81aa0e7a97dc19f1aa14be627092eaa5ef13bc30c851ea5eb0ef419e52f3899a133c6c9804d1aa14bc60b981d2a5df06ac6c7857d1aa14bb609980f4a5d70ef41a052e987360d0a8dcc133026a46e2973c3ef0a6d16fe26885bea5cb12d42b652e381120262970c059026a04c406281f519764b7e0d084ff1de94b761b0838721f237ba96dc373070a37aa96cc135026207d406252d78562114c8d392d6a17f108485f52d7a55216d296ac0cd03f91aae7f086aaa5a7) (ReplayFast.packedGroup 6 0xa8c22682ab088a114c09a8131064e43a40e991dd066619fc06e8df3034e071c07d83d10d9233dc86e80c502da07e40b1802301e2012c68e467f88ae11342228453026a04c402c83cb079a357c87181a7038e031404081d50d990cce1998cc8827304cc09a92f521d24bfa04ccca9032e0264664836f1b5a08fc06c83cf027213dc66992e101ad04e689c81a1034e32ec65b8cc30afe4644962409981260ecc6f38dad056a04cc151813521d2074c09a813321d2291c0e38d64800b0d8c01983e50e7a1c4c002867f0131024e654823f032e4b6c04940fb826a04c4961820b231a33da049cdad047e03640cb83cf026604d40498cc900b203ec0d081a7197632dc8748c7f25fe331c2cd813906670f2c66940fb80b236b4099813501f632dc87492ff198e020433b86790de61c5419a8df7093a334c89c8137879a4b8465640fb80b2135c15a82a302d200ac0e980810cee19d433c86f3224e1c547bf8cc71bee334c2a0859b23ba159c42d8cbb244613fc77a8cac812708fc0498dad01f6069c15182b502d2074c09981350f3626643ce8997026e449207dc0931b5a08fc06c8197079e115c15a8133054611342228453026a03ec0e980dd06664abc98181632322469c69684271ac6104c3ed8a41259e008c96591248667016401384d71d8e02046af86750a82166c8ee91270ace449442d8aec81f7024c6d6823f01b2065c1e784570266111409a90e9078e03ec09a813302c20ccc4cc87af004601240b989ad1a390cce0d087111ae903ee22b823f088a04d409990e9078e024c0138dad032e016407d86ff0e0e1bcc33f867d25c602040d08c9d07960ccc27dcddb09f633d264ec135026643a41d08bbe81f708fc0498dad01b2065c07d83ce89f7042c6b840fb80b204d409990e9004e03ec27d8c9d19e6454c1a692431ae133ce22682ab07960f3467985410a023b7431086570b36163a679c457056a1134155844508a604d409881f9258132762bf8059026a04cc874919118fe166c679873d07963272679cd391a3513ee2bf80590df619f404081a123ca016409a813321d246448d384fb079631fc2cd8c9d9fbe20f263fc3a1243d13ee1a684fb1c7503ee02c8135026643a40138db118fe06846b68c9d0e2603ec37a868125c633cc0858dc11bef0f2c1f240fb826a04cc8748db102620cd424e826501f6102468c811d024e34da64ec6f30cfe0cd4971849d19e60d3408583cb1b8131fe09a813321d236c40408ef10ced024e0138dad047e03640cb83cf09ae115c0998445026a070c0e380930cee19d433c86f3224e1c5463f90e9078e477409a813321d232741f283cb1b6a373c95491311bed32766ed8dc122624aa47134c7f88ae1134222845301ba354c02c8aed2322469c69687211ac52bb602c92af1a9e488c27f8ef519d1216e193850102660a8c222813502c6452c011833b216214ca049cdad047e03640cb83cf0126016402b80551aea34ec8c88db4812736b40e38027047e03640cb83cf010206840498d751aae1c466da91910afe34ec0938d1c812736b40d081c7047e03640cb83cf026604d4190885b07ca1c44893834d09d613dc049832721d2353c6af8c871aa5216e1908dad0342071c099813507960f3404990e91a9e357c96481f519d1024e6d681c70386036411f8197079e115c22283c723ba376c049883d9abe37042bf8d268127009c04980ed06661bc442d865c879f115c0998445026a04c46678c991c0637bc013836f00b20f3c57681c71aba058487483c70746375c41e80230092348c7788677010206840938d7d261636f2576cccf1932380c6f783cf06de115c0998445026a31fc6ae816121d20f1c1d18a35107a008c02481731a4603c45764c7f879e01641b78027026a04c40d38ec70102463c70b8677093a19fc9718cff1dea03140fa8d7c879f01641b78027026604d409883b31bae43a46ae81a7038e02048c78679093a1b2c89c83cd23d633fa0cbc0d9032e31fc64c83cf026a04cc19481630046012c95d43cf9b5a036411f8c7f1c063264667813502660ca40cb8163004600946eb83cf1aba01246918c910bb636f2648c1271a850f3e1bd83cf1c3532362e185b4990f058c7174c7f832e08fc226845321ce31fc2ed91a708424a548684c8586fe0e146e94c7f847e0a8c155831b13ff111422689a589360d6e0988156832f0d6c8f98c8d047e065c64b8c7f08ae04cc2228135134a43a41e38c9113a30ecc4e849a586b627fc2cd8541047e135c22b82b5054611140e989a5078e15a24ffcc8d032e321c11f8c7f06b636b415a813305460aac09a81f9193a077498690e9071a074c64281c713fd4c3664b8c7f08ae11141e38c9107662682646c197190e08fc64b8c7f06b614141948dad08ae0ad409982ab088a04d49578c8d02c243a41e38c91076638bc0fc8c9d260f07745514e2f89ae0ac422985411dba131c31186210b69065e1ad8dad032e06849578d6d0afe47920cbcdad047e0d6c28284d70652115c15a82a3088a065c65d8057260e38bc1e392ff198e020433b86750de6165c7dc8cd30a82166c2b4856503a6058489884c719ae170c76e4e2fa60e065c65d80571b5a0d6c099813521d20e3471792f519a6452604091491f714c1e0cb823f070a33320cbc35b23e6065a717c23f1c5d3f7e0938d44832f)) (q (ReplayFast.packedGroup 6 0x6946cf46c98906483c83e9112812b0ad42ae82ab012601e403981f700ee0144098859d0d9a4ae4013820b11921e7c3d189a10d92025433081011a951ec66e28cce8f430dbc76346cd8126014465d84fb19a51aae00b80190a0238ba27dc1dd226a3ee21e7c4d70a6d0e662f8841c832f04cc01492f51f8632c209bc1291a21037609b837d01b904de6e783711bad03761b28dee81b31384020839925d5024e04c80d50125026604c80d90a1a037409b8e03032e1be209bc0930132058c06e80d90a1a04cc2268453026a1be409b84e3007e05f401183291bd636e48d38ff10cc60a047078d3f084e382c2098615188104de06e8dad056a0a8c0e981371fd206a44ce40dd812602640b187b1079e1b3406e836d06f2373a06ec6cd079e026406c850d032a075406e85710126058c3d881810d56373c27d84f100be02241e691cc8d5704d4099809902c61aac01184b10d9a36b41e780d90a1a06540ea86f90216037422b844501261ec41e382a3089a0aac229813107661d4c3d786f503521b2c38a83e90922055c184831b041a469c7f8827f0386109c0bf80aa8d571b346d683cf0132024c0b187b101b2143437c81970216037415a82a3007e074c35583b30ea61bd437d87150cda0f9439f8ce9079a355a366c0990126058c06c850d026604d419487db00451aae01f80fb0fa202144cb43cf8132115c222809302c61ec41e380d90a1a1be40cb810b1b5a037415a8133054604d46eb83b3079e0ca4011803f03a635740e38a3e879f33fc3d88dd7026604d46f78363079a21643668bbe832f14342a0844d0556065a06ec09901b214342a0844d05561be406e8ccf032f166c96b8edc81bb36b404c80d9021632b428686f90126058c3d88cc7026604d4098837901ba138c01f817d00460ca466483cd00be44ec248815704fe330a06ec1630f62331c1bc8cad026604d465b81a901ba008c1948cc9079a1eca06eccb70352058c3d88cc7007a32c466191a719b613bc91740d9879e024c04c81631b5a04cc09a80dd032e333470180d906523b0c01181d5007e3fa40d483338d561cfa06cc3cf032e380c70380930132058c3d88dd3199a36b46f583671a0a03620cbc09301320ad41558333007e46e40cb43339b5a024c04c83cf01ba115c22281630f620f1c15a82a303a61e8419985130fb7021486b433388ae11141e38333147a266c3e883b3196e06a466747d19bae06a46aa433386661f441d98085146a0d8c1bc8dee8fa3373c1e58dda8f4304cc09a8023096212fc2d1856881bb070c3d080dd026d1e8601f92b281bb058c3d880fb01ba0de435bcccf038e357206ec1630f6203ec099844d08a604d435b80dd0652144c011803d0f42071c6a985db234e108486047a1996e333c6698cb1035213b491746b78f6203ec0998135068e1adc65b8ccf066606a43d989c30d9b021401146b7838e0ecc6ae8d5f0d6e37da1e7c09301320ad41558507032f4b540ca4137999a071c7f440fb832e331a002c3b30009026609b809881bb115c226844508a633240e380dc81330a8c15a83cf03a6384c0498dad055607dc36680fb257204e4956867f038e1c4439f86ad21be02643a992b48133010404c471199fe076c6be467f9a9e076c67441398a82468207dcdad0d9a0aac15a81f702720a8c1e781d3012603ec25d87c9038e025c6ab87ef242e449207dce131b5a1b3415582b503ee04e415183cf03a6024c22b8133088a04d43d883c70e2203ec1b080230cfe4ab44ca81c71aaa0de46ae467f88ae113422284530cfe42cc3d047b1826604d4193804100451c467098dad0d9a0aac15a81f702720a8c1e781d30126115c099844d088a114c09a83c701f6008c38892ad0f620e543d0c7a11ae91ec69568457089a111422990b31fce1e860cd80dc8e2302144cf46cd85560ad40fb8139079e384c0498dad199232ec6568cb70336076c1948133026a19fc3d080228cff115c2228041078e02144d1899f07ba268209cc3cf1c2636b415a82ab026e07dc09c8cbb195a32dc0cd83cd03b6268a09cc2ab056a04dc0fb845702720a8c1e781d31c26024c6d684450cfe1c441e386cd07661ec43e881c7010a28d23e8cd4f243a33a427f83cd0112076c8e647b1826604d401187d10fb6215a388c2ab056a07dc33f8133026a01048dc802309821c4495c919d255a1e6c3d887db838e0f3467447118fd64ac43d0467f86c61b34020867e8d9b355467a8d71038e0f340ed8a028cff0d8492c423f856a0aac9824139826e04e20cbc1c71aa904e615182b5079e074c22b8445064e0f1c7098dad055607dc09c819725724774956823f1afa35c4278836d01f90f3e70980931b5a115c15a81330556111409a816121d200fc1e391b9004603ec09b81f70272065c95c91a50b3608fc6be8ceb1ae20db41e6805f0e7908fe27f81db19ea0d8c67f81a301f9065e3f887f307660f3467a4139997632b41e681db0fe504de066809281f70ca40498dad1992373c1d980cd065235d415a82ab03ee33dc0ed87f081b3033467d4099826604d43cd879d0045024e11f8e13195204e40498dad01b208fc0cb83cf01320f7407d816d0766332409b833282db373c02c83cb079a376c67a85410b3614042c981f525be35c207dc093195204e404c83dd1b5a08fc1d880d9032e0f3c22b82b50266) (ReplayFast.packedGroup 6 0x167466687b1018232b23d8c093012a005c00c807d01ba4a9426384e109c6155c1d189950f62265c04b89c0999b167406e85090e4237bc6648d751a7637ac6fd8027070e19ec8b4472181ba32d4013872106e635f46a187231c3d1c8627583751ac2020433a9175224e1ce4290851d0c26132c3908d2f1a7e42ac6a447218e42358c7198dc704764a5a65acccf196a32ec66d83750e4532b60498009195a065e0138197198532b606e809300a2025403d807100de37fc65683731afa47846a14cad896e1504049805101ba1134155837509e202048ba87390b32147432b84cb0b5a38da03dc09500f637fa355d107089a0aac32b407b812a024c028800901ba388c1ba807b00ea1aac01380810cea449c04980751a9613c405c46ab89e20dd406e8cad196a1aac3a2c675224e02e2355c6ab198501ee27883750126014406e82b5055607dc03d8027197e32b465d872b0e8a0ce435c8cd3199a1c142a0859d069e08342058cda80f701f4049807b09e20dd402880dd0262020433a8597224e0d3c2048d111a3a33aa688c37509e2024c02880dd010219d4893834f0812165c15582b503ee01f403d81311a2235a468ed10f2325344627880dd06ea44e41e6844d055648649848d790a8216742ca820d0cad26662668334932b0dcc1b08def070e0e048a38dea8d6f33a48ed8d5e81f70f5489c4095812601f403980d7012601e404a82ab00e60ad40fb805100120374540838b01f635f46a78d6919761adc6b8438b87164be207dc09300a203ec6d18e171abe334c6ed86b7870245da07dd2f5229a024c0288cdf0d7245d4040899903ce265468880fb07021ada688cd9f0702364a66fc4f91f72061c0f38cee992335f46c091f91ae11b361c586cc95031504285859d0b25266667f838119e91fce03980d6821333ec69f8ccd1af21aac013808903b60422355c0811fba065a04ac09300e601f404a8d9f01ae32fc049807319de01e46b4805100fa03743f98ef90d56368a3f9c36107021b346c9409581260024271817b03860aac03982b500f207dc03e80dd0d564ae406b809513551b361de90e08d570aac0498073056a01e40fb85410a16164c2ce80d6832735e40ed8cfa81bb064c06e899909c61f6c04980090d5605f411c86cd00ea1fcc0d68c911a451fce0c980dd0d9a26643ed809300ea1fca4ccc9991b3e06ac6a84999835a069c6ae40dd81ba32a23f9c1931a66367c0d58d5109c61f6c049800925de049c68a46ab9b7a06b46c7419381ba32a40c989991501064e0c9899909ae337c3ed8093001205f422682ab08a61aac252862124921fcc32c827f0c160d4c20f41938326266606e8cdf0fb632a4049807500ee01bc68886ab00fe2664049805119e6068465f8cef03ce02248ef8d9699e74c246b4499b8502047a0c9c0dd1952064c283899a8327337c3ed809300122f1c26b817d0032037465481610562114c67986ab047616d4263854d0a6a0a044cd82b5055601c40fe819299e7135c66f87db012600240be801901ba32a40b082b505560ac4229827719e63444038819303fa150426385c50b6934466b681a11b1d33ce155844d09ae0a8c22281310a6a168424d922a8fb701143ed4cdf81ba32a46b281a71b59331e15a82ab2412492c8d34a81825634da4d2c60304f919a633491ec8fb7138c0e8817a81bb0374034809881bb037401e92ec81bb037469b81291a311e8e06380928e23079c1ea87019502240a06ec2b50556037404c806700d601b403481f71a5e34cc6728d3b0346076c6a186ab1a8a0f5455646c787aa337a252c621238d037606e80090076024a1adc2a3088a15ac2b484df0c8d04de0998135097e130401140dd81ba035404c806700d601b41ad84a501fe1134229841f25da04dc0cd80aa894b1aac26b806d00d6019c25280832491026606a80d10131129622680ff08a6109c15582b503ee366c6778d971ad2368c6d487db03ce104c557435ba55a367c97d8d6881bb0354271817d02f6074406e809301064962106c5090b2503760e880930472198c271816101ba020c10640dd8126020c1ad809300da01ac03380dc86b7115c22283c70126019c0368d9b19de32fc6c98d97079a129206ec2ab056a07dc04980510f460374248871081bb03fc226845302620d6c13f841f01ba2492106c453012601b4035806700a200640e182b10d5649242da89a50fe6153418484c709d604dc66392b9041a1b1c2cb91270316094470787011bf5331e22b8445078e024c033806d1b3633bc65f8d931b2e1f6c25249a5889a111429d8285134932de01e80f4993b0a0408d4109821219d263fc0d301252bb6099813502c601e4011465d89aa00e48a2816e894b0ecc1b18083177d06160f384f907a245ba084c15b0d06165c0c3818501661294084865c8e7706741c384f30e7529060608092947b120c0a34a3580e64ada4ffc36f25b9270e8ac92bd1ba526b66cd8e071f7235e24d1c12b1a89268622682ab0cb126761688644933736b40d08d8a9333368c0d08d8090b7444442bd083061d1fce96389fe8fe31ecc3edc3d1079a37ca3e8c0791d851ece22b844d088a114c67d90e3079633da388c7111aea068c6f747a399fe068c67547118f46380c1e687108f47068c3818d788e231c44556470386da1c0a366c6cd1ad206b46be46cd8342)))) (q (q (q (ReplayFast.packedGroup 6 0x37404086770cea1bcc2cb8fb921d6011406e849d09aa061c6af81d5001e004426b82a3088a15042cd85910d5602962b280a50acd025609680550012024c04a80430a0a004422684531a3246446438cc7217d025600480930086479203dc5050b420e441e7405580aa0e2402a807b06c242346eb837b01a6380a02ac07b01ba05fc6cf81e51bae00b402a8d7d047237bc10784ff00ae020404a92e70ce9083e0bf80551afa015c03d820f0fb6357211cc17f00aa35f402b807b1b3e07946eb802d01ba04d411c800900e6083c67f80811aba19dc33a81d10de6165c0539115065f0ec49214239865205fc03d8133026a08e46ae8161008a008a11cc07b00aa05fc6be80dd00ae07946eb802d010219dc37984d5240501560bf807b02620cbc1948aed047236f402a930a847305fc03d81e51bae0cbc1948aed008a357426a8238865f07946eb802d01ba04d46f78059065e35740e88045014e0ec41e080811c0619dc37983350192127467f8337879a44e2197c1e51bae135402c8239805a037439d420f83ca375c26a802d01ba04d4040865d0cee070c3798fc9014d07962708047132905fe03d813502fe083c0f28025005a00ac1ba8239014e0d6c39041e5841e05fc03d832f03ca0cdc354832907150efe0968d1a866f01ec0bf832f06520cdc1c5caed008e010c3d8433780f605fc107832f03ca03740998135066e43a41ad8fe91c0e366c6bc84cf0b390cde6b8852300ae0cdc040435b89c20efa19bcd93257219b20f2c3750122037409a800900a201e403980a70e3e07441c58d55010231f46b881e519e90cbe107817f00f6037415a82ab026a0cbc1ad83370012014403981f70e3e0f0454080a703860744040865d1aa219fc336471f9b361cac6bc433786b6083c0bf807b066e1aa638f8d7900ae1aa238fc2b505562a0406581f68d531c7c06e84f30d523bd4395ccfb0cf61caa354c0dd056a0aac354471f81ba0ad41558d691b36015c27986a995023bd40fb433786b61334197820f02fe0ca403d80dd066e35a46cd80570d52010c0968d148d530f0406e8133026a008c0538161038619746a843378a464ae419b8053010219b633a91750b2e1ce41a58c90866f33ac19b859d80ae1d32291c07d01520cdc06584ed1af2015c4e1435b80f605fc1948aed008a010c03c84cd041e0374916812d1a1e34848fc83c11a4e150496c859d19c6014c32e81c306b50cde22b844d088a114c87180cb1c0d083e0bf807b01ba1aa42918009008e010c022871f0e8a0cdc96c87b1099a48b48fc92050a42357c69384ef0c2638ac6e0826922be075437786f50df61b2c336820f02e20c2486d47b182624b4a19bc047008a010c19480dd066e355468d8cf5099e014c040867722ea437439c81710a3a089427784ed1bbe378c3d88dda866f037419b81310df61bcc33e873501024814029805509de3394683827122d91ec62a085ad09be452a3a2c07b0d52148c02380dd1b264bcc0648cef00a61cee68580808e3f01ec29180430d52037438f808100ae479238fc07b0a460114023800f0d5205fc06e91750e721c7c3a280570e751d168ba87390cee1bcc19480dd1ae232442a0850b226248146c284ef09be361c2d684c68e3f35546a786ad899a13cc28e45238d5205fc194807b01ba04cc09a8aed0a460ec41e286ad0e3e020433b86750de6165c3a291211aaa35c40b0872b004601cc106471f826604d40288057004605846a746ad80f61aa4291817f06522bb406e87b1078a0ec406e867722ea1bcc39c9121228635c2291c17f06522bb4354807b01ba04d405381c30a461c7c35691750f63020402b8053019233aa291c135014e07441948aed01ba35446a7805709e6020433a91750b2e1ce4395834b240a148a354c07b004a00b401589970471148e10681d5146908e63ed8d5482ff01ec06e86a9004a00b401580290a460f146e58d1b09c607440bf82391b61148e09a80a703a2148a354c8490f6203743548059010219dc37989ff076226641ba49ff81ba0164040867721ba1bcc09a80a70386074438f83370a47148c6aa46a981ba04d46f583c10196029c67b81c303a2014c6ab80810d521c7a424c7b101ba212433b808100b2268e02980c919ed21263798997066e21224cbc4e1132b0f141a2484981ba372c6e7816909e244e406483cd04191ec6022804701ba04c43d886770102016402b80551aea34ec9688db48f6303744248dca8e8b0ec41e083c51b3644846c947238386029a390c1d11fd10dd61e083c51ba5083609a8cf519d20f140cbc1d1014d025602b8009004a3bd203dc0dd0126014404a807b00e201bc0cb8995041a0dd465d8d751a5e009c278874501010dd606e809300f601c40cb8095132a0834037837525fe009c0148cbf199232d46698cb11a8e132c66191ab19ad0dd6049806f00a2037404086750b2e0d2c1ba81dd025634ca1bac09300de268a106c09300a2367c6678d7d1c2e009c8a4419780f6033c3d88541012601ec0378071012a03741ba8a41032e37bc6be8d430e46083470f4197812a01ec1ba809300a2002406e87210d7245d40cb80808e43037404a807b0f6229042a0809300de01c48d2820d0e4235d469d91691bf51c86049807b00de01c4028872086eb27fc70183751bd51ec62a0809300f601bc038809500a2) (ReplayFast.packedGroup 6 0x185428f4055844a05c2028c00921ad010e266837d0e99000e0018ca90086019c3d1404380aa0264035806900da03542268453083e0aac15a81f706c20374049908d00a237ac0218d3f081a269a028c05106c203741b5838319ee33246ba8def011205fc0c28df28127024c6f583771b9d024e1b2836b1ba5015606e8099056a11341558453026201b4041806b00d207dc20f899f23fe34cc69781db19c9014e05185648087064c6cd4025807213540b7400380aa009400180432376029496d404380fa010c049807301ae015400180250086024c03b80a509ae14141b085a10a66113422980530c4210841ab405386fe36c2021c00306c242340698c84800736b4012805501ba0ad409982ab026a02540b6800306522bb41c88ec503ee2a0495c87eb0046014403b80d305560ad40fb92b90fd21fb404086770cea165c341804319be362a021c457089a11142298cd31b02438c35f8d4480070154012809502da02942d080031b5a135c06e8dcf0086024c00c801700a2020433b86750de6165c02980711aea3ee46f985410a02163c2c9823f03aa1594197818680a7000c02a8025012a02946e78043199236b40b680dd0126014404086770cea1a0c2cb831f056a0aac67b8239011237cc0fe8cdf03be35d405980750f3e3ae469d404381ba04d41e080cb014e33dc0e880530086355a04ac0031b5a009406e80fb021204dc3ed8d57005602546f9820d032e373a106c16301ba04cc09a8327078a008c053805100e2070c0408cf70cf2077c7f040958212000c02a80fb026e1f6c6ab850702c6009426b80dd0a82166c0cb8dcf064e0f1426380950ac9065e4d18042826f03ec3ed8109000635d402b8dad01f6015406e8d570056020433a85971f7237cc2a0859b0a02032415a82ab2245010e01580810cee1bcc09a865d00863dfa084c0fb01920ca40128aed0212015c0298cea82130aac194802515da0ad40fb8dad026a04cc0cb802302c204dc07d8055236a141406e919d0211065e07d8055236a0ca40128aed1b5a037415a82ab00a201cc0fb81970fb604220cbc505235d04260cb81091ba626b4016867a832f04d46af8ddb0056197404081c30cee029c3798f80821304d408481c3014e0ec40cb8fb90d6a1ae438a917507ca02041e8802d19e9065e6a78d7100563dec7bf410989f6353c32e8d7081f701f404987f301ba00946d680030126042407d8051002e006402a84d700fa332401380810cea165c06b80711aea3ee46f985410b3614040cb410980a200646f58aed00ee01cc0848db881f70ec4049807d041a1fcc0498051000636b402a80dd199205fc01380810cea19e42cb871501f50836892800300aa0e346ff40fb80a237cc7dc83e51aea01c43f8400380aa03ec013802900064bd4658857f1985000e02a802501f605b4015802d000636b426b80dd0fb63fa46aa8327078a03241068339079a1a246a78d5f02c6141c2a0859b032f163c11f856482db00ac0168135014a4bfc6aa83c1032d03ee02c802500aa037409a820f02da03ec05283c10196029c0e181d1010219d489386b70cba33d48ed8dda81f705b41078059068e009406e87db0192020433a91270d6e03ec3d987f123b6381a07dc05901ba020433b86f3026a44e407d84f70386029c1d883c51efe376a0b6c20f00aa135c2a0859b02da1594051856682db0154280859b0a82083c02c802509ae037415a82ab026a025415180810cee1bcc2c980c903ee452c0b680a7194a0ec41e092ab1efe0cd46748fe9093a0cda0b6c20f0386074406983271b5a01546b2805901ba020433b90dd068e05bc32e849d1ba605b489c42a38032455204ac5010b36150426184c5012908fe2a082a3088a1aaa107c055004a083c11cc093002e135c28080190a82131c2cd82b108a63b7411c85b50b8a170c0be914d0acd08e600b84d70a0200642a084c70b3649c2107c05901ba020433a85970cee024c1908dad00aa115c226844508a608e41078075047e127425384f719a6438c6a2918f0112198406d883c847f01640408675224e44e41a7823f081a351211fc3d5081a339211cc059010219d48938597012601c40378239069e08fc7dc840d1a5d08fe02c80810cea449c049807104720d3c03785971b0245e46a2423989ee13fc6c0420f868e33cc95c91b282ff005c00c84d70a82166c28084c70a66163c22682ab0bd2195a052c39725f1010e1d88722804b36b40048055056a0aac0128507008602940fe819481f719dc33a90dd224e0d3424e84f702de357a052c00900f70324049404380aa009428380090126135c2a0859b0149009603d80430012024c02a84d701ba083c0048093008e35c46ba8369004a360411f84f701f633aa03dc0430012024c023805501ba060402b91bb00f605fc11f92b9047219d42cb8fb9030e13fc6f94239804a02020bfc5a10012024c26b854102fd01ee0048093008e010c8dd805509ae01f406e807b0742166c905420f8a82166c0bfc501014b02942a0800f0022025615184450d56163a03dc181004a002411f807b19ee33ec0f98d0080f7015c0c080810cea165c8938fb9135a488c6f940438012024c02a809500f6015c28280450086011c01280dd190a0efc0bf8d0f0102197433b867503861bcc2cb8f7f1f720ec48ee8d2682ff011c6428057004a)) (q (ReplayFast.packedGroup 6 0x163a337d0810ec619ba70bc2bf1c15358e23d8d6284ab084c12a4e139a5e0f02707c2830635095631a85e104a9382e173830e9c0f0b841738b729bf711f462f464b8602192a05bc46d0c8e153c2af80b69be714142634def853e09da69fc2ff1a7d37ae17586d52102094c0a18181015207da6e5cdcb1b8d378e172830a9bbf074c6edc4e31ba5375e10e82ba9ba700fc0be4dcfa1021d8c57682af0cdd07be0db8dc50ece1a7433741eb83de0a5c0f54dcb8d321d8484c4dc788ce0f02373c6e706153716168846713fd19be179866e9b831a3c1e0453385d614ca343c04d0d0d36f634986d3044d095e086847d04ae49440a24db98da61a7a6dac16b1fa936c617b831a9b53119c6d1c75f062a0f02330c58b0cc1367e12280490485366e127868e9b2f120c1798144947b0bcc51e4d939ad200fc1204cbb99762f426c7c30f210632c26c5c351074d361e2db92389b0b041c08189769b0315c405481fa9afb137c2b34d798a2218326bac76d0c9d196e245865a9ae349441294d6da4ee0bcc241907e9ad309046aa817a999b33346584d6589c6159a6b1c5e50ca1148e10b85cd0b8a148a6b0c63d2331346626b8535096a159a127c7631a3218d417590810ec628f412780a90db606cc0fe410f8226043c0114d5f9aba01d40fb424f85da120c12c824f02891ae631d86b89abb07f40fb8d598a1a1be23f6c2db24d1197e236854f0fd916e62dc865e86230b041884cc385fe330a6abc7570c892bb624182f321021d8c576471d86021c726aac24109ce09126a9c2ff04e9164610b85909aa327fc34e468d8486138c3d8412f8d3e1a3409749a38ed61a8c0c241cb9346072a6a7c2e70621095617487630daa095436d4d4b891a053a6a4c5f304ed3516298862e9a87421c3974d3f891a045c0a74d3b85d20bc45b94d39862a1daa69bc2fb063507264d181c89a670bbc178898699d714046754d2fa12a0c3a691cd231f8e3fe473f4d239a4606940d58fb29a5b019c03581f68fdb18dc0b79119091e14243f64d279d063fec0ce8fca9a47398c0cf8e6a9a430d147f2804703a53476008802101e9346e0d681a1200134662b892769a2b0b448444d118a4a18b2687c4010bd617143d94d0b85e6120c85b92769a0f3a9c0d48e6899b70bcc66d4d019cee3a0c0d18ea699ff3a0c67dcf53024e3e72520c2d108ce290267bc1291ca933d60d089a899e717441214cef80d2046a675c5030cb532468ad8c908d170b44345908899d31b543474ce5842e17cc13a4ce380d2048266fc6d90195336e0db81f7214e02a42b88ccd1479335e927927f0ca9334e0fe81f70a1a333e03586f8999b41f493b4745860a1d12664c5f302dd331e74186791ff5330e2fc811704ed32fe0818256997710d46244cb581fe09f2658c483222532b62318644995349fc85e819100ea108a652c2e1061d1cee075873a9923041c2f280ca8fd7123c18387ea8c97180c32d425584aa192a0d7c183035d321e2848610990b163487f47458b1a162c3a24109a232160408447eda122441a3f5c7ed0fd619b263ec47f246d1db62f3876c95db09648f481449503059c3a6466fa4ee19bc51e4a418c8a42840b64a358c7a06ec15d417585b205d42e682428d371a6c32142558532078c12a49ff8eb219124e1c1330432422a4d6c46705a2269e09e90a10e5d268e3608694932f16dc32146698b4e1854334499580ea0652424c46f08b120f624091128fe70b9442b81848fe30b8c17289088fdb06643a0807101f512b625584ac8fd7462c3a08075029d1c8e15782a1056a1c8a3f4cb69020a24ba3d9c21b0b6919a6334835a8f63090c122804902f51e8e10d85c522091e7e2f892128e9b0864011474585b2422c84d821b098d1cf688882ef24dd1cee2db82488cbb180432e472b8cf6002402090c1074d1c7e0fc871f03f91c8e84d8f3505751c8617282e1125d01160228bc68e3f01c437c46bfa12a0c4a35cc21b05751ade1938329073d1aae15d909b0376131a354c85722251a26841830a8d07006c090467f83063fea33dc3a9073e01b4860467980d6064233bc1b705b2000c84781d2811b02340e0422d845a0aea336c48f060e196a330c58d098d19762fe84c68bcf19cc187459185fe0aea299c10d08fa0512291c4c7094e063c13a44a78bda17dc263449f8b06161c263449d86c61cf222bc6352205106616292a287ff0b348fe43f186e644da1e1c36d1d8103f61bc80fc8127132c049405589a601521d5c3df07550f061649232877f06ac6b043b7806e480a1cbc05d22290e4619283fe842b057c10a431f859a0c7a12cc48304b108e6176823882db0b440b6438b80ca46ca1bac37f232d0d6e01b9130869b142c20c434b8346486219cc04d0bcd0cde03c90f4865f0bcc8408763090609640a285dd01fe108218fc465254d0ac62329207254d0aae232830f212a4a9a12dd0e1211a074a12cc2f30c9908fe16884670d221d6409e923b0e5d08e623d9210841f17b42fb92a4841b121c1808656832f11a41f8849a8327162488c418588fa04140a2417fa20219320b7c48f060e195a0b6c467027d04de18285890ca904d62f791b082130c1c24791190cae16148d840fb860e356206ec3b707861162065c25b052a0962059c05706950296025834481330e6c24f4095820a041c498409389de) (ReplayFast.packedGroup 6 0x185428d46cd899638343668df89e6b18ec31b823b1e69105e28e84170f51415633a9175224e1ce48a885210812184c3054fbd89e618ec31b867522ea449c39c91510a42147430985e3099638d47bfc23b1efd3c26356850b1c32070c02b84fb1b4137de31d86390c0e1824204824d1bed177e2ef8e3c9bef45fc8a84df38c7a18ec1948df29bcb18f422a82b90896110c6f28dd1065216c23a2c027005232ca394ce011bd20da4655471581aa3852356c63d0c76058419384e9098d1a9e6b786ad1b650e5e27884f31aed009627f819b072e1a9c01246fb85ae191a35ac2851b6119f6279851e8c3b18e43a2439d85b611ac934438d85b2422c51a8592866301a48f34195832a0cc474f438b872e4b8c34086b486eb0dd41b9838520d90dd6752836b1d3d0496092906d06ee4172198c37f20b906561b283731d3104961a3836b237102668d886210a06065409283610a6e0dd41a083311d1a0264825836b07ea4142198c36106610dd600480411d1a0e141b9905121b2412a198c373209647c41ce4125832a18848d881251d1a0104974414b849a165c8c941258c420e740ca8621024a412c1c691f0824b18848669005032a18840a586750b2e449c8a8840909fe188481181a1072e464c1c581251e11052e02c83310e0e052c8288fbd1d9a408c01387148297454420492231e1201bc0a5812d22c63d8a198c4ff0d760cc4784872920450cc603786bb02960cc40d09022866304b48c98f63049a431a0cac6212046411430e9057032a3a341ba86fb0cfa00b48d787a9066240123d4c0570e2b0684040439d82563e92198c12b219a3e920cad1af0c42187482b904509a2140c1ce905101a23b341d983310de21bd48938715239a0654825806d23ad065601983b31bee41548a89005219a01ac0ca810b1f4a07547848063079a1ea28a8c4ff22a14736204919f209610347d290cd200a488c0668f08873b46c4281839d238f168429b51af8c4241142818361235d46ee1bb836b20b946e6831836520d946d686781f6a36346c4297852b17a546ce3488d14a363188426d852f208a140c8d7c36506fe3a3490a904aa357111c24d417f88ee05fa8d0c06b0329467616991230635466668a919b0289465e1e0919b0309463e173918d892a179c396518b860a19528bec50506ad45e615f830e80e301c495f4ce585023392381c05f0e0528ce1618a3298fb0bc463e4055806a0152202c2c9253908861108404869b01dc1a646b180ca1ac205ac617016942ae03290aaa2ef10c45bf4d2f858634ba8b7c1a90336403a86dd0db0d3945b62fc841ca2bf10ac2188bce951b0b9c17182e11519456e21889c4a2b310cc47b515585be0aea8a6c29d04ed28ce1668a3293ff0b144ff5149863e285a697cd2f027d451e73e819d1fed451623b847908e625fa8a1d0a1076944ee1728184a2530b9489451398e4e125289bc07706b908ce1198494a26b144c2634be9886610c45f45125a19a10720bfc17f0929448e153829d0485443623b82e72219039607280f49a47066c0d38e70845b348c1168da1191606946b5512185ce115a847d08f1b2128ce1688a328b2304c42c842ab859a0aaa847cc8f035a36fa261c32d098612e4304841c9a37346c8475115858604fa887c45d1545353e1628d4ea207138c2b6510181fe108a26cc4d909ba090a188d083062143fe2158b949d130b9c47f4e6d8856310a158c2cd04120ac268dcd1b1d12068c7364e899a363a2225ec4af097943d60508022a1d7138c8e450e989564b92873c2af0542364a355c2d90d55436e348813e97132e2418f8a30a17f1a4418f50b789c20cf2858c2a7053a092210cc2190491233e01e8248918f231c46746a1858a0c3a119c6a1028908b6119822c908318e410b8840a1270abc1508248a11f3fd473c81a5203d2f56219843117a92e2e22f845d1715423684091128e9b426c3a682ba99e712dc25585d091cf05840b388e692e310cc4b848ff858a424a473c4c5096633ca467c8cf11fe080c4735089892a1a840a348c988662e6a463d089119208144635089840e0824471507f885631062198c40a0f739e40968f489ff310ac2198ba48d07004c34141e185de07827f3c31f212a0c427f0c2e720f649027efc4c30962175a32fc3070cbd3f7614e86569f93080c0da81e89f8f427484c4fc381ee3cca6c2c21301e236e46c2819d1db936e610982c901e232c46dc82269b0b0bcc0818d849f0311941e04d859ae232c20f0d0810daa1b6c0a181e104a51fa66c287e8997f0bac65f4f7f89ce174a7bdcc4b0b762c2a79ac4e70bb13be60b3801f002e047413e465f826218e484d865e84af0bac12b4ef589be17626f5c1031bd53bc60d28ffa9ac70bb46b14dcf85fa373a76ec2ed0906040c097c12f02893b1e2fc811c9d8b0b5c707c2f51c1d3b0e0f38ffa9d8316dc7604645858a1912760c5dd0c4939fe2f58e7e9d7317ac2fa92629cff17d495241d783ae094a2d8c50f0b6139de65885e1197f1a7c36c8cbe9cd70bac1798b72997f084c65f4e69896e45f24d1c2f31346490235fc6bf0781398e16e90b09c6f0b7415d4e3389c61592717d19b078138ae078822a9c4f42bc1e04dbd859203c46de83c09c47371437241ef85ee07ba6c7c2f31b1d35d61738d74880b10142da4e1f84264a7a70dc4bb0982))) (q (q (ReplayFast.packedGroup 6 0x6b44e04001800a00cc00040fd800a00ce86c8e00800300140008c95000a37c40028dd1099a00b41ed84fb00ce1f6c0ad8ccb1b32070c01983b30ea61bd437986810e6a4b8c67c80fd021637d427685191b6e3cd437e851c81fb35dc1cb80fc800311540008043065200b431e863b02c21f6c271908b098e13ac2858cd51b4a360c07ec1a301f9010e194863d0c76058419a8ddc800300b41ed84fb000a019c0b0800109c6056c8458de51b2a070c6b98db303460774757400189da00b403384cd07ca146439a86f30ea61bbc000860b1fda15d2000c06709da00b426683e50a321cd4379875302c244c400087db09c6422c660804319790f96194802d07b613ec31d81610c26134430d86191c6a00dc1f2815a88ab0ca401683db09f618f415b863b055a05846ec87db09c6334484584c71b420ecc6bf850b1c3207e4983402d805a38521d8c1d503ba1f44644402d800a3804033863d0c76058419490d9005a37643ed84e319a2422c2638da1006635fc275850b1c3207741c980d519350e4e0d080571dce1ea2016c3290c7a18ec0b0802d066b142c27184c6816744c485686cc805b058401680b309c6422a059c0b31ad6069406a8c8a8167068c0d680d5191100b6059802d0c7a18dc6b283f502b502ce0028067056e0ab40b08ddd1b2a138c8458de51ae607e46d981dd0e96267c02b8393192500b619480670c7a115415c844b0886058401691f909c6422c2d886a71c5a3cd40498e28805b36bc39a86f300ce00b43ed8cd500661bbc8988700805b1cd437984cd00ce02cc4e5839309c600dc4cc83b1005a0cd21f2c50f24c502ce399859701660ca431d816106b7144c93140b3856e0ab40fc80671b1a0774059899f072632aa0adc63d0c6e440a002c7b706b613ec002815b09ba18f431b859b0ac9056e6f486b702b505f631e82b7055a18e42c785950a1a07da0adc00500ce056c3ed8cd102fa32bc363810b07ca12746b581ad018e322224ec6c7034a068c0638c8a87cb33040d18cbc82fb0f3441f87ba82b737a4033815b1c4a13c4776415b86b613ec27180050d8e05f46c6815b034a15f20adcd8d0d8e36bc0d18c9b0c261b1c03381a31b7e198c0248e1d0e2234940ad8e2080bf017c1e6849c82fb18ec085930110b20f3468440059c620f2c0028c16806f18f431b8e32800b0d6c27d8de90f7e0f2c31e863b0c6e0584271856d000a21cc93140059bd20f2c3ed835b09f618f431b84e30ada070c00286c700ce00dc1d98cc1035a068c6628c81197a0124331803f0a2216e466c817d19ba088c33440379bd20f2c3ed835b09f618f431b84e30ada070c00284cd00ce00dc19a86f307c900160028cd0806f138c3ed8037006632cc389c04919890f961e580670e260f923dfc3cb09ba019c31e863b02c21efc35bc3b30d6d1efe5f78bbf10b2149c263475584ce1d523ddc05f079a4892363c6c71bd11ca63df87bb0e5227ea3dfc5310a4e1efc26347b786b63852363c35b1c2a0d6c1a380670d8e145c1cf89c48d8f0d6c27d806713a227143db863d0c7618dc0b087db09c6334426385270ac91ade3ed8ce08c171f6c66c45b9876615d63ed8cb289cf14c435b435b86b61b1c1a38067138a03541d2435b8d8e0d6c71244d189ce339a1adc0d5195606b46d7418b881636220adcdd909a233c46bf806509fe056c19086370c720d6c3788597224e33b48a891530a12102470c860b049a062c2bb857518ae16e462c4cf18c7618e428882690c1133b631d86390c0e1824204826922a235fa2bec1a11b410126024857c8e23389430a8e388d8f1b1c26e83ef0e21339e31d86370ba11c067148fed1a511b1e06780d309ba1c0415682b703fa019c3638cc119aa32bc0ef83d515351b1e673802709ba1c0415682b703fa019c31e84550896110c31b84510b421c448e38d65243e0ec427581c30d8e36946c190e303420e2a363cced1ad633c404481e70d8d33b66828ced034233f60ee899e99cf035465547298a52131a388c63d0c6e16842b247018a0243da033c067226a0d847ed872889f7115422187db078d019e89a80d51baa03547bf913506c20ce435690e103860ab415b806700d607dc03486390aba165427d8ded19f235dc6cc8df507a21c4227dc2ad056e07dc31c859509f61c046988d351a82339c1e6871183b62aca380c44b055a0adc0fb86390b2a053c15984510e0236846788d6b1b4a140c13e84270e211c0631c85950e0235ec6768d83079a077c5594701889618e42ca82ad029e1c0467e8d0303ba0f2c55947018c72165422582ad056611440ed8d9d1c32382428183cd04fa109c3804d9d83b60f5455944fb86da367467e8d7b09f638227bfc36117bd37566ea837706ca37b26eacdd106d63752784d0d902c213a48458d7f067236840d08f089bc3422c6b54db38c2618546d98f7f1bc144d689a83611fb637a227dc1a300ba13ea89ac37d21b20dfc64d8361223b01b45ef50d982c213746f9508b8c7a18ec1949134933318f431b8d650aca07441d88c810066266282bc63b0c7214443034fc5809a04ac0968d311f8a344a7bfc63b0c6e3dfa366c61b22390e1e27483270c7a115415c844b0886058428d84cb0d9a37e41c385b10a42186471a451d9bf218546fe451b8a360e1c28e451b8c7a115415c844b088637b470685b11c22) (ReplayFast.packedGroup 6 0x42ec453878511120bcc430880d08ca465a130c019078611ac1308455889a31fc24d442581fa12e42588534872711ac31b832b065a0e4a130c63704c10fc623583e5890e126a1e1c1f3117903f6194832700424bf41d24021868e008407e82610c6e0f9207ec01918fd00861a38329004200641f883c309361214244884d0efa04740828fad01fa3ec220bc48508390fc61a384870786126a1f2c1f310a50f0e235808110a50e4e0988392877b121420f43b185ee44ca1a3c34706520c9c092439988d60e5e242849a8727122422c434781aa0d1a1c7c37307120dfc82d438786ca0dc4749435b85a634da1a3c32706520652130c32b065a0d1a119c47905d608ca07ec48910aa210c3be83cd079635b2040c0fd04c20204194838706b60d946ff438781020ca41b28e0086b70ca41958327065a04941a3c499092e1162040c329064e46ec040433586ee0d9474d426184c2223a0bec17d1a290ae68a1831e84c310c407e425d85a61ad207ec0fd111e07ce1688dc50dca05540a9882f0fa61e1207ec0fd0317371439340fd81fa119c24a8475031610cc43e418b88e20ca4196847308ea11dc43b8399110502060c584990101062e193906281fb211c1ed81f301fa09740c5886084bb0f6c1948327074241740668f11079a21ca0f9c1f3111d03f623480fc845b10cc44d420b85a21d6465641f387b60c9c194839f0866226c298889483170ecc520417da14248f20adc5b701d626b20a5c639090e424207ec32b064e0f1c049c091148102061938de71bd2125c848406b84c20972033c54100b315140fe4057895612d42b4404980d6479a019c0392405001623586fa800300140198dbb0092000434383391fca157431b8c4f050a0a046288b9916c20b447118ca48093001401980010d5a1a1c6dd823b1c1a186c30b8e110a063812019c001077a3f92014c2d1212e48f2013c38f24690016225800109d2001421284510d5a009c288841d06723f9431e83270c76452c2ae8029187e112c228841d00660f2c1e88db71bfa33e420787551a7900ce6fa840b1c5900a60008fe50672157460b402780023f942748005084a0ce4014855d13ce009c6cc80331b49009e0008339004e3f94014855d09d2001421281a31aee360c019c3cb182d00a6225800109d2001421284510d5a142420e8fe5004e1a1c111833900ce00cc33180291b2100ce01980291b4d00ce265861b006600a62ae8028806736646b58dab005b01942d3918722ae1702014c9e7187e068c0c58d76804f001400086ad09d20ce4193802700660e6c7f2855d005200b4066817c805b35fc6d082b7055a07e470c81dd157d00a66f8863d0c76112c228914b0a223864710841d0796102c609402780020e3c88e4005800213a401380590092024c0028f0900021ab427580671be2347c2808507005236646fa83351aed0016049800109d2016402486870476009c1ed86ad09d60ce40e1832700ce18f431d8161005a37e468f84cb005236640d680050a3635dc39b914b0d9637d410592c3024e075467c8d3d04ce49e2016c161000213a4845809300b23f1400086ad0d0e024c0b084e92116145c01680590476009c1ed84eb00ce015c116808122ea1ce41c3409380021a1c02c823b004e0ce40e186ad09d2019c0b08c9519464364845850b1916326c6448c9f0c36068c1d88eae80b3323c01380010d5a01642898db680b3009c3ed8db700021ab427580670a1603f46c88dc3066a35ba013ccab00021ab4013863d064e18ec274914b0a0e024c8478dc30296000403380591d923fb40f28744829738643ed87a119a1024e655863d00020c9c31d84e9004e452c35685070d0e08ec6d78e25035a38c402cc0590f420f0c265860a804f000435680670126052c0138da11b2215fc0968d16804f019c00086ad0126052c27583390c72009c2808d7f0fb603f41c981d50b2a15747f24027804e35fc6b7857f025a344a013c0010d5a13a419c80670c7a18ec0b081a103e638643ed8503057238b401390ab0e5243842ae89ca82970adc1568c8b1912326c28081f9193e0f2c0ee8a9b0a4e2aca049c0670126052c6458c89193e068c0f9414b8a2e0d1c00086ad0a2a1a1c033863900b200b40ad814b0102009c3ed82b8829719d40a59054857333040f98cd482b7360c3ed87a11979024e28b80010d5a1a1c2848093005a056c6c487db01fa0fc20adc0010d0e145c016822d1b5e019c0ad87a8845b1f6c07e415b80021ab428480670cea45d42cb91270e72464c8a885210bc63ef46e440fd800213a401387130e89024e00086ad0a121a1c11180671916322465381a3191e08ec65185a70c2a024c26587350e8e1702021c3390146438201bcd3918f900ce7ed8000805b01f415b82b9055a423c0d6822c800b06942798416800303f401990d90652000401683db09f6019c31d81610fb6138c01b815b24c6422c28580050766334466a8cc1197a13342ce400582c200cc271908b21b2000400280671bb2010c6f28d951ae636cc02b874a866b07741c940fd800201f401990d9005a0f6c1d4802d07b613ec03389c101fa00cc86c800102c236840d284e31bc103f601990d90652000401683db09f618ec0b081ad034235fc01b835b02b500ce000807d005a0f6c27d800500ce374407e8df107461f6c6658d990766)) (q (ReplayFast.packedGroup 6 0x36442584c70a0e36340ce8cab008209ec0948d4c80c7018c06cc02b1c020dcc3778caa80df18ec31c85030c0d018e02a8e25005638046e6863900c61024059806f1b1a415c4e785df139902ce310840b1c7901be00380551c4a02cc718850100c610240158e010002359c31e863b0c721eac4e784c70992136c6f4806f0d66464c12685e50c2238f2059c57103020adc1568daf03f233f2031c0551c4a00ac7008dcd138e02cc71884f700c61c1c35d80c71b1a01947dc8dae818f112c2289191083d018e8a8834f1b1a018c8c88d4c8167001c4e380551c4a00ac7008dcd0002359c31e863b0896114428087ab098e132426d8de900de1bfc8a88d8d2322109c8d88cf080df1bcc019405580563804225845106e2015471e841d081602cc4e340559b9a00046b38055033e06ac6c686fd1955015606c8e31005638046e6805519e236340158e0101b238c41b880011ace133c063405586e213c40008d67099e184c30f851f1c721cd439990dd224e015405c91db1a56353468480e304d601bc35881211b1a102437e8265195503660158e0106e213c46e680011ace18ec225863908a203646c6850d02e21d6c13486fd0c3e18446558e39081206ac132917b0e6105c60158e0106e2112c2288e3d083a102c5e740d986e200046b384cf033e019406c8e3d25ee45ec8c340d980ca00046b3819f06e213c426785091bee184c33e81890e66093489386cc818f351c6d740b38002359c0d48dae805700046b3802b016638940cf8700816700ac0248d2b0e2238f46e680011ace0a94159850522e638e41248225101237cc30b8b0f0a562c32015c7111c7a112c15682b308a200ac6f480b31a9a108420783371b1a09f41288b3f06fa0dfc712919f195502ce01587111c7a02cc7db8e24816700046b38de90072373431d863709de18641be80b3227a38e4695823d1de900ae06385051c4a00ac1c483830e2a32aa015c711018e144c28280d90002359c71284cf005638f206cce3d1c4a18646c6844b055a0acc2288d4d084209f4207825116d604a437a8624818f1c4471e80011ace112c22882a31c4a133c06c92f70e66165c0638d4d084245a419b8d8c818f1c4471e82a31c4a00046b384cf01b200ae97b87330b2e1cd486e80c7195600046b38e3d1c4a133c97b873521ba00ac0b88223025a320c69540c79b9a00046b385db1b1a36bc1a5873f1a12031c67040d9854638941c483831956036470a42a38c7a18ec26d82a321ad1c462878711242a32aa388d1f102563532380d0cf1b191bd67dd8d2a8ddf0dac1b28e1501b237a2366c5090c7618e484f861108120d3c1b880991c4901266d780011ace069c0cd8cab0092363232dc2fb0cb51b2e15782a104810cce0d481c706651b1e003809d21e91ade07889ae8d6b43fc5cb46ad800e138c98046a7801a45aa344c0c302ad1a1e63e907d22211a0637187d28ceb19cc01044e7a21618521a3c0c30606430a116c4131c79001e44a8347000e223c44a84e7045919a6181920c8cc70b04187461b890e194a30ac2c31c15182e18086588b570bd42d544cd85f613322f1cf011d8640e22dcc3fb0ad116c60818232868f0fec1a388468b5709fc7be459d85e6061228ecfd10a3a06a40cd90008afb14c4316457585f619522b4c5310b4515967f48d23228d14d60d3819b035239ca290cfb51f820684732451d9fea067c80f44e7868e139c423451b818634fa28ccead07663c8a28ac689227506c616981b089f73f2c7f781a31f7d13ce176845689d73a642758e9e89db02a46b644eb86ce3a9a274d28f20cd1346949831e899b0b5c18d44cb8e5a19cc261c2c3194912fe15f8ca489731a74258c6910809127694983c089330b4c195432f85060cba12bc30504ad11561ef8494884b0c1c0ff43c385a60a1469b4393854234da1adcff32076066c80c432f9bde383a196c2ef232d0cae142831a865305ac1098dbc864f09fc1ad431d836a0986058873c84af16240fe4215a10e1f4a0f9c305214d06c613f8d5a82b3172c16d82448297085c1808d4881fb084c2f1825681c33f1c12c4081a12a04f2010c2c519490076161912a80330bd4139401186023392003c00702aa20ba003c02102960fdc00383f103e62282003c14b04c20cac003846b01022282003c14b00420b9c07e853106520cb404082c3000e2204460847f061e1b8c3b192612482177420b88b2800f0b0c0a5802107ee0b9c1948327074203f42988517097212c400c8011003a156c1c9817b093611c42428559014e477406680ab03f6060437c824d05fa07f40d982a10c8e3f7c68e830f01c21b8c00387630f2249043c540e18f3a0aac3d740078446056416182e70c6a01f418e83271d660c3c37186e921021d8c36d86bd028a051c93080e10b5606c402d82150412001c05687d486571f1c04088c50ab60e4c3f2879904120b947f3855910d90986010814b07ee03f429884bf09720984235839309361664238848505860cac45b87f30f310cae00c801d018a0cac43e87910ffe15dc0588f1a86570b9c3b692410c9e1fe42bb887684c3052c07e80210a620ca419680810586231446087c310060b9c103830f1fc21b8c4598485083e0cbc26181170f29052e1a3801906560c9c19683c30c6e11ac1c98425073a11540a58459090a0984423929501a2) (ReplayFast.packedGroup 6 0x1f4c3fb86e321021e9a3adc2c311521fcc3c644fb89f61d6c4d6477782ce05848f146b1915e0b0c3f981530f250cae0b181650656386c0fc460788ce3a246a785158b6e1b94358824682b7059c0b0815a84e7181c33e84bb02c6005c00f84c502ce145430882810e7e0a74139815302391a5e17382c308ce1ef228ac6070cfa007c00b86970242058c0b0851505b21ddc41388af11861f042f281071f063e3c0cd8f9a8eef19f40a987768e770b9c39d47778f161cec45145158c0e19f434b82c30f0e054c3c587770fc61f1428a87968eef0c3c371876304721fcc3bb4515841214523dfc7e10f820ac4434473b8586059c0b084670f521cec04047878c0e19f434b82c3104222d46c781530f0d1ef63d48d8701011db610487c48d2f058c14086968c0f1ef445182e70c0e00a445f46978eda09e2303c8a305ce181c34b88ae8c0f228c17384c50976181c161816302ce058423386ef0f5202042db85bb01d6203c124829d02a63be23dec7bd116a20a426186e3210214cc0a987968f7b0b9c30a86e30ec61ef49208821244e21d23dec8ad047220923ddc487032d1ee637190810ec61e923dbc2c50fa5085622f82c5042a1c6a3d7c47922251ea66a1830e8f4f444443a47a5947a360493b47a18f9a1dc436487e28e7b0bfc0b18167022e2692318c58903f118263e986e321022074889848110dd174e0f381df1fed159e0b1816506060f32195c7fd0fba0814419401980320a7418b8746854b15c42f181df03ba3bf20e2c69d1961006600c832b038a12cc26286370ba6148471c41c580320714304879a838b0064195867d054a0a0c30486310c6e18e40b087a50f821f143dc87a70596117c10982ed1ace36bc0e286db1aad0a9600c82a506350cae00c82a506560064152863711ce00642b380190c13058c0b08daf1b1a066c6b3456784fe159a0adc24302b609022b3c7bd0f4e131431c84bb0c121f142f08e3c803305940b3801905ae000c15d435b82c605841ad4521913a13ee3d088088033000c00c909a879b030c0fb431982c6058427d401985a6058c007801702c2006418c851d0ace148406a80cd01a2021c1b0839b072a007c00780f302c60f340b5873d1eaa3b647a48f3f004a3d5a1e6c16302c23fa47758fc11f9e3ed475e8fcd079a076c02e8ef28a430b4c00c83190ace0c64169816302c21ea42908e79033a3fd23d4c16302c2148400f800f01e6058c0b5819b034e1cf4724456782c2058c3e5815510221ea4693816102c614740078017010e159c3d5c4331029159e26084b30a62159a3d4c16102c614740b282030fce204c2cd81f88f4316ec44b479d88ce368c321476f88ce368c91e40198f82119c16987a5063205440aa876f0f720f0423c868f0d3242043b0911321321e9c00c87bc8edb058c00b801f02ce04746a981208e6b130425d86570eda194a00cc163002e007c0b382f50e6a00623c8c79109351e660cd8f3e8f2b0fdc2b4401982c6059c00c47918976005c1fb90d68f170b9417387968f0b0b843a2477d82c6059c17f81170bf209f23b6c3050b2519f633e875b81e220223a6c3fd093519f60aa874d101220ac16481530eb61e4c33e8d150f2e1a4426a86e5194a1dda3adc89d05ca19823aac7550eb63dac1bd8f648eb70da41b78f668eab393c72683631ca11d36404874b02aa20ac3a682c908d6126c24287f311091d361fe88908e97054c3c047478e7e2024078801f001e1cfc0798f628e8b0b24709473f801e007c0b3816101ea090239ec0f10f951ce624392888e6f11e42418481185d1cd676382748e670cdc87947318bfe1aaa1c3c1fd055a07da19ac38f066a0e1c7474729816a147c280839e8e470bdc169831a8e2b215c0a2471385c608147f3463d8c7a1a3a388c57108ad1c1e84191108e0315c468546ff840a44b237ac5430cad1bce2ff85fb01691bbe1738697a4821a5c30a46cd858a495a356c1b70d591aee0db90c30d5b07dc35681d281030b0c04086148d6303ac8d946ab8916194a33ec2e70cc30afc32ec4671c2518f684091108c3b46442ed839e8bbf099c33c45cf8a0616cc05a4595890e1652222c647087a111432b909b0269165e73185610aa202d22a1c5090a82031a26ac5f3041900ce26a80328a4701cc1ac451f8a82142c05a44f18a621892277c60d1082181a045c54301160eba003c0070d55133e0038a808993001c3a6410f800e043a263c0071cfd129e0038eb8816f001c05b449f800e148a228c0070cc1103e003861c876f001c3914109800e042219bc0070cb90ace0039264826b001c09a420f800e083a156c00726010a8e003926284df001c24f4265800e129a116c00725190626003929882e3001c95240e3800e173a06cc00724bd031e0039106816b001c2634023800e008a059c48b0be2194a037d0dd0e7d018e020833e80ab1d7c18a84048093141c6674039807202d2015c0011ace37340158e0100aa389403180491a5603646f484d506ca0edc3789127018e36340329151230e1024059806f1c79031e6e6802b1c0201547128063009234ac0008d6701b237a426a8365076e1bc489380e31956464406386fd1a9a08b45e740e38002359c0ce826f1b1a38f404c8cf081b3001c0158e0100aa38940318dcd09b6492471e80491a5600046b3863d0c76112c228841d0816))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59405c8daf237902e6019800f003e02e414080f2817300cc032c287005b08f411186130f6a058c00b81611f963fec18c8d2701320d6c26991e7072a40f41b0802d205d00d60948f9080671ed40b1800f002e05847a98fcb0632408c69380350066184c311862106b640f411284d30b4e17043a490df010e0d841cd9131205500ce3da816302c2349c81183191ff63f2c25d84b3002e007c29c91ad06c20e54815902f0066019427f86f1224e02e41a791871f3a10248df903c8e0f121486046f78be219b237ac3f907e11b5e0b2816123a60062274c707209d0e0683384e920e60e04752419da00a3f540ce8e8c8d7712140cb46b18ae2491a33ec30302b519968ea91248cbb493c93f86528b9f15042d14089890a1d3202dc05b011219922b3c23b1d69148600680090241145623b8d7489db0bf40db81f7031a18dc16e84ed01b204cc6eb44ed85ba18dc17e81b7000643bc35d44dd8fa6127e16186e30dca42043489077084304a409e43b185020ec2000c0010ded059e0b385ce87770b546d8414b8502052a18bc2a9062d022e1dd808a876f13746e943b185fa127a1d5c2bf1c3d0cae1758e76862f0adc1db429189161bcc32b427989160b5c17d82738dea442209dc2fb03fd024e3e8827880a713b40b281670656014c001809302b60c5c09d4215854a3c6c0ed901682770b543a3409382ca058416a81d30122024c09d8a41100104ee16a816502c2074c0488a4102ca058416a81d30122028c4348465075604fc09d8291052603ac139827f0f820ec436b870904290ec6413818304a6040c0a887928127024c40b82c902ca058416a81d30122028c4348465027e0eae34a870b042b05940b082d503a6028c4348091042a055445c4215875621fa049c16502c20b5404981d280a70cac276816502c20ec410a829d05be074c048842100a6158c33e442182ca05840e980910aba18c42104215800605940b3815b0a2a014a0adc6371c6d014e02982bd05b208540ad82e30cba22ea0adc15b10021fec02ac055247914560b281610ab6056c29088010ff6290491e80910ebe074c18a82d90a2914862ad82070f2e1f0228ac405042910863f782070f590ec627683b10122108452088368843156c41943b189da05940b081d305ba0b6441b876f10090cae21084ed02c605940b0832b05aa1ac41d8432b8ace1de428a832b106d14563bc816502ce18dc16e800305760bf418288191072055c364851510690cae0b18dc50ece1a743d28839065620ca210c4ed02c60b0c39d82e50a421f4c37186e521021a446e2873d084241dc09490788e7b05940b381610c6e0b742b181d30122000c31882bb060a21aa39dc56702ca059c0b0873b0c6e0b742b181d30efe0244232800322aa34ba39dc2c30ace1e4c6e286e5061e1e2c195878c8e6b0c1415d46b18192074a34bc2e7005113b600c87cf0f36081c3ee87c90ace13b2290c7b90fa513b600c87cf06561e2c3f1877102c6059429087df0f420bf40fc81f70ae213b2290c6970fb2120c0b181670586363c38a87cd01fe17e4290469785861fca260ca3d03be49da029c4c1096605940b0805303a519f6432863188ca34ba18cc163063218c47fd819f206d18c60cd81a92029182623b92928657058c0b2832a8c0f058c0b080d11a4d101e20391fa8a430bf413e4515873a19f227dc45f0d9910a61618465027910860ad88b8842b0854402432b860a18c2139c16702c20b64120421582b609cc10a87ab10210856139815b1116148444b82c3113a08543d4878105ce0b84451881d08521cf4442427384e62024230874505ca0b843c0881d08561df444242739116056e1398421113a181c195816302ce058434b815b09f60a7413a8603114513ee0b0869709f61f3441482b910361eec41144fb85860b8465285150f510cae44e832b09f5181e44e832b09f6227421086b086571084139867d0e7e0b6419587e10f7a181c7f38869090a065c45d46078fc208243e0432b8cfa108439f82d9053a09cc0b081ff06561a5c3f1432b84e6108433e873f053a0b6415c83090cfa12140b081ff0c12181c104832b032e1eb2304c75b0ba311a41f9849a8843174439a85dd04e6227433e82810eee08dc39d8421114517463b987350bba182413984850966003c00f84c502ce058407a85d11fba0922304c1530f16228c39a81530bba0b0c18786e3210212cc0b1800f003e13140b3816101ea17443c082491b2e0a7465a86088e6b1d2c139889d0f0e1db2210c485002e007c212811b0842108c21f87910e691e1e33e82c30eee16dc11b87a91c7638f416f909a8eef1e1c33e476d913a1db417382e50e961e040b788a28edb0b0c18787a90dca16dc3488d1501d613ec3bb889105860c3c37187630eda1eec43788a308fe49823dec2e505ce0b843c988c30e7a209a3d3d27b09351d2e139874b0cfa0a0430f8787104e0b8445d8273090a003c00f81970f7e03d43bb4787890a003c00f8891032e03d43bb876d90ba0ae43eb475b90d60ae43f1474b8eb61dcc3a582370eda1cec451476d91861854371876324c211fc43f474b8ee6003c00f80f50eee1db43718763114609643a5477389f622723b6c61506261db452e475b84e60c24301828c8d630b640ad427384e61ac40a9875b0e721e1c3b9879785c600a23c3c2c30fe6) (ReplayFast.packedGroup 6 0x1eae2188bd88f533ec40958ea489d74114746836920950e3e1c784ea8f4b433c87c90a68b6b10042da47a18036100c8fd479f8ac2175a3cdc43318ad1e5e2198c188f2708740ad4791858a44323c7c45d17fd1e360c182528cb7493c93f865a8f1716243cf41f9880a2c62035c06b0c7602e40fc4789826a04da07cc015001203e2071c0e30b0a15d2093c1271ec51e1e83f8c3c81cf039c0fb47838ac2038a3c0c0e323151dfe2b091190ef605ba3bec561041e398c0b085ef23151dee2f481608ef315842a8802c84db09b42d98d788ed3337c3b446df85c61b7a3bac4790ee91dde22f8495216a0ed23bac47512bd1dce74f83711d4d1dc623f8d748e330b9c1708b6c8c7718ec87744a98e3212a2044c13502dd016e044805a8cd7022433544a9811212a21f2c3f707c91dbe3a5897a8edb4204276475b820646623a6cac9222230823a5cacb2222308a3a4c2d51c1d1d1e0788b088e7f11a41f583e48e7b0e7c287867a8c831d642db86408dbf0b84542412193861b7c090473b8866308a399c57109e51cc62028b168e5f085c11f472987822b82385c481183d1c260818b6a8de717bc30d41d78d3a1a7c14d86d903ad1bb60c186cf840e3fd2333ccbf2225039e07386668d8f15dc6ba466780ea0482303c50923490c461728205062244422e0c23f0875165e2e5919c8ad315f429891b70b46142406344ff836e0bf466d86b9031e031a276c757247910ee34e876704b2365c2ee80ff0b55022604485c10d8d0c8e28786ec8113022419188a4864b1d5c65640898112109419240898112055c19186c70b2e1702192c6070d8d0c8e36385c10d8e118421d8699078213b419182f305da1e0c303880b103e045c2fc85aa8647224c384832506461b1c333876708ee19342ee84610c6a10c4367875f0de616dc397856909fd1c2636384310e1221142b4c32506461b1c333876708ee193c2b884610e4e12541ed85688e131b1c23b8461064a0c8c3338727092a0f7c43c46f38d8e1184218843b0d320f0427686290c4a0a14298880689db20b436383250646199c27646f18c5218b42e1852500c110ee3638461064a0c8c31a847708751bb6860835f00e603ea10fc21f1919194e31b87ed05b6172c21f843d0aa6152422280e3054e16d4329858500c117ae2fa85eb00591b5e13f87228d8f022444646ab891a01940a746a5837606e48fd46818a6205c431646078856221a2c9c22f04be1aac182850b0b25170621988988b2f10ac452813b110d150e2c287308a7b16140594539891e09ba27fc84f1076156442844c58306032a044c155011220b2190d27707a228f20a3c1291c99022627f814707ca02220a3c1470a7102264528153028e0c8429c84c50ef610b43c480890f1d14e6234885e898b13fc1cb8147064214e426285430ab214f44274543916210b442844c58906119c262453d885a22aa29cc83b085a218a27fc14707e60ff443344d3808e1bb20a3c89302a6134c243928909fe14e43fa8871028e1e0a29cc3211089051e1ee81468a3f11943a244c5858a0c8c19286350989134e0a988a50c6a0b9c3c18483064a0c8c23286dd09a61a3c094842889ff0b8c172877489df0b0c90383c0828f02c40a343218642054c3c144ed8dca18521ebc21719850c8627686f509dd051e190832309020f5c0a344ef914a13bc42f84ed0ab2224a277c4ed07f211ac24d848502aa13bc2418635064a0c8c418861508ca4a12277c48305e618d4082846509a513b61fc889f09da13bc443863308fa04144528467085e134c44c82eb09aa207a277c4ed09de041444344ef913e18cc24182f308ce134a276c4850936116c44f84ed0c660c9419186dd08761a3c3529113103e445c4528d150252365a276c48110e1134e192832308761a940a244c789061942262c6dd0d0112ee2198b92896742043b184c0894f04dc2f785e9018d11461e08ce921090ec603990d086b73dec624434f80da0e548f343378b4214f218cc57708ad09be17d82d708da09ba159c52104f50a8e0de808e8523030c0fd427981e22bba139c5a70c2e3bba007c00f09d909be007827284cb003c13c425f801e0a42126c00f0e6508d6007851e845f003c379422d801e1ca2112c00f0a85083e00785968313003c363410f801e043a0b8c00f098d059600784a6816f003c05b4163801e0ec20b0c00f08a104260078108826b003c19b40f3801e0aca071c00f02690366007820e818f003c15140b9801e09ba05ac00f04c90196007822c80c3003c0c44053801e05c2026c00f01c500e600780d88067003c063402d801e02d2011c00f0045007e0309194803301342b3401783523d12007c00f0032070c36b87b500a6181a007c82b001e1ed41048052801f1ed425d84b302c605940b08033002e408c007828f051a08d46d68daf0632349c12f822f0a720e541318422801f408c019800f003e00b407c4017817200cc3da84bb0966058c0b28017003e13140b090c120460194147828d023a08f411a824d1b5a3f2c7fd83191a4e40bc1ad8f9d09de13fc29c91ad207a0d8481584130071019681184bb002e43043da831900661ed425d84b302c60584311862101e614dc7e58ffb1a4e0194817835b207a0d8427f839b049a102c01c902a81e700cc3da8163002e058429891e71a4d02e681181310066)) (q (ReplayFast.packedGroup 6 0x108e22e8479092a1c943b190811b2e096407f85dd0f52108a3fec47908661ff23d4c7250ec642046cb80ff24ee15c41fd85a3072a1ea20d7c45d08f21254392908107f60bbc88887bf01521e5c09d85310fc206bc28685b882ff05fc41f478f82a21d2447142a585ea0a0c707829f15d905fe00e8bd508ba04ec0bf82a502a210c44a642a5827605fc17884570aee0544218894482ff0bbc3df80b102fe10c45e6417f88ee0bc40bf84950f7e177439280a921020a946cb90cf2201174e0a88910876f20cc2e98eff03ba3bea14dc50d1329068600e82d7053621043c7880507c6383c8ad8ca90342068e16b85cb0ab6126414282a70d19068613c80f71e8e3d4c0cd81a303423cec7b883b71ca9208e2188946900b1174418829b003a1e3c3d58477092a1c9c3488725210220fc17884570aee210416b81511c1e156c4218cb1169d1e3e14d878f07c6208a3c7c29b10622fa4402845d05e2115c2bb84310f1d210e18f88ec90830a6c41d483f88622a7241dc43117a51f3e18f8a268333066420e47118a4e168a038c2f10e2201c21ecc43312190a6e41883d905361f3c1ef8c1685370a6c1ec4839886630e2416c3df10310f66418801d07b220b43e788391d8a117423b84950e4a420441d890519622a0a41dc477092a1c943b18c7d182d1f3e29883fb0b72154c734822d046a1f3c1a2483988ba30745628475092a1c94840911112e901c683a807120690f66418801d08ba054441c83fb206a10cc33884950e4a42041ec8ac10ec631f4259896487b32b6c1ec899080e307740ef85a3202601c478c483982a220de219845d0ce212543929081131230c48888ad6906b11d422a4833a06640440ed8f169063007424582fb0cae17ec884850900c220be24582fb0cae181c884482d82a20072415c4311781127e230849e88ab117422a47d985921f62071c4b501c5165e1428596866f135c19b47c585ca1f1210fc5ed043d08b62a0822c8e2b0b9438a48298866255a413c2e305ca242a27dc2e116c1007600e882717d90076413801d09f60f845e04827803a0f8c27d83df1789208e1ef878f88662f22363d10f0d0e1e3a322c5490c8913761ef845d086630dc16284dc89f713ec77446458dd2013421f855300c208bc3d944fb8c8a13ec4118bed084a0b0c55184750d8e2ffa412c2c31ae9208e32287fe904310cc60346458c8a007427d83df10420b8c556482185860f7c1878c1b103b082c372479f8586082c1718fe28c8b207400e84fb07be10943cf845d182e14c4322874515f9207600e829b87be1e5a0f1c2ef1962040c109869d0d3e342c14d86d903c5204e07891988f230f7c25d46e985b6013432346bd87be2e32322c5cb1a1e18942fa80608bcf0f7c5c844fb803a2e341ef8b8487b3444461c43199c5e444a010c2e3004106ee0dc81bb075d007600e8ee884bf29cc15c8c0e835f3c6480981db2069067e17082aa803b0074551801d04be0c640cf847517d9067e23082e3092a1cb433983130d422752010c20509f5007618c825f07b2117400e882108ba11d422a872d0ce61c9c3ac86450c2a2b7200ec01d05c6117416187450f22204c2f3849508ee10c45838bcd07ae2d6c01086e50dd21a4435e8c3520f2278465483fb0a6204b4103819f035d204e61d847723191e462198c39186e1e4410389dc8f870ae455b470d949a0ae461b43d987b210943cb43d988ba11d422a87250e1a0f643968673003a204a12fc25f063220744118aa108ea118424a872d0ce61f0a411c2e308c2208c2308475092a1c943b18c7d17fd207622e825f063220743cf8823904611dc60e482385864632410cab9103f11dc2738494903b117412f831908ea11543968673103a007622e847508aa1cb4339801c903b1854562481b88662ad240cc4331861179e39682c30bcd205e2198aa8902b17ec2ff877884bf0c1c40a85490aa6097a40ac4250c95204e2618a828c9710cc6274319971a204c18c847517162a3c3258a96863323244098b851716109418c84750c97062c22a431986322ef204dc307013e026c06486aa87b312343258d3f0ae20f62409cb851732156c5c683ff14510c6617883188dff0b0437f43d981520f620f1c1e304a51e4622f8790902310cc5f8480fa246203668785cd0059202e2b4857d07b617740bf41ab83563f2a404c19f1fd1201e0208344900706b40d09014834f06b40d38fee8bc716044014127824e3e9210ac2150bc520162188433153d0f6623a83d8833f45bc0cf480385f6097a400c50b0fc11ffe2198bfa833f3fdc0cf90308ffb444c54547fb886630323fcc43313d11fde245864a8feb15c47bb441f8372023a0ccc199083d1fbe3f2862e8fcf3fec81b819f1f951f961cf83a7008213923f1c4ab17051f862d185cf0b310a9615284568fbf17ac31647dd89c6074a3ecc21301e208a23ebc43317751f262e587c902b11f561cf87cf80820e9a3e6c48b25111f2e29280c68f93367c88d47c78866303a3e2c2e705c224ca3e1c61515551e7e17382e31571100616e843f08021e7c323467d836e19f23e0c3750082049239ac639036e1cd23dfc4792111042e08586048f7b2e6c8b28ae48f730c1c2a6855704bd0c4e103831287af0a041eb47b5887e32e2302c21704f90906124861f0481001e10b8605000d1eb6312823d0c59) (ReplayFast.packedGroup 6 0xc7c8ac442388aa108a338c3c1063e23920bfc55b02fd16f600c87cd0316117423c86710b7a1ccc392872721021a44889870f0f9d1cce22a88388e1f06c432745bd8032062c3e6867108f21c3c84085bd22261ccc22a843316ad1cce3938691063e286a387c4790d1e1c9418f84550e0310cc52645bd80321f3433884791b9e09fc2de845d0e4e1a441e0831f08662842338c47905ee11740db85bd0e4a19bc393869107821c9484091130ce2156c5be46718ab61b5c59645bd88aa1e5a0c5c5bd03160064338813b0e0211dc4c647019b8a1c9c338845512c519c616882b902760bdc3388a6f064a19bc12782af14421b1e1418aec864b0b44192467188f204ec6e281ef0e4e115461a464f87820c7c50a464182060bac40945bd831616f400c45f58e0216e22dec25d02760ae421085bd11f6239423b84050d221c9c22a88ec8b7b0ae412e813b08ba11e42b984550862082c34e91131432007451b45738e4a1c9c840869122260f0450a82a5141110863a48dc50ece1a74393842109eb0f6422a843112d224a44a282ed24ce16e2210c47903de444c22a8b5a83171084219845d0ce2301c0c58494884300643e684330c7e006427a825f0e1a11dc22e83df08aa1ddc392872711ee420434882d10842365a27ac6710316115461c81ef12c912a617481831f91124e0ed8e7488af122c17d88150cad0cbe3f6843d087e0a1468785cb05ae1de424c85f5054e189c3e48505084d0c6623c8b6706322c4a0e5c31f012e072a132c8d312320ca4493409381fe040c5a5807185ea17e4197401d8bf201c200cc019003a115c25484570126006400e849308b6117c60482651815124e22b809300320074249813b1815124e00e80190126124c0a8882889270bbc5f680b110421efa22bc0930032115c55341a18506383c2fc8629057a265a049c019003a024c55084a902a22404324843315521b1c0d04093803a006422b809302762ffa049c01d0032024c22b87c7091644242f185530ff5115e00e80190925024e00c801d012612a422f88170342054448041a18342115c53f41a1854a06c434783c114e9024e0d082cf003a00640498573027613d40a8895a89eb04ec27a8bf28ae700740a881a1059e0064408882909eb117c6a8911084e7253c27a8b43020610c46858273177d13d615281b10d1e101457941a180322a8c0d0801d0032124c27a813b1822156c52244f5803a00640d084930f8e122c88485850bc612bc2a980c71485124e0a88bed0d0e25420d0c019003a0684500849309532aac09d88168927205c3a4815114fe240422bc1030862342c54c82738ae216e20d0c01d0032024c0d0813b17e6291423a874902a22d344ad876d2225068600e81510126007400c81a112b623ac24591090aae178a0d0c01910221db48884093803a054417884770c92117c00c8093034214c42dc83fb0fc215c42fa864f0c4a19043b341a185e206844a789430aee0f8422b41a18d0e10c45df409390521a1c4084071850615f200cc0190342024c03883df057230ca049c01900e20f7c0d087c30126007400c81c300e20f7c1f183db034209cc09d8573179909ce15c84a88127192400e8019038601c41ef83e307b6068404982b90ae62f2a049c3df04e612a200cc07107be0064559801900e2007404983df157204ec40d4093803a006403883df07c6068455b8a030126054427a890281270f7c40d401980e20f7c00e8019092604ec61a8493003201c41ef81a1003a30cc0a883df12c6082c17884770d3a32c40a28b5501fe024a249c019105a01c200cc07107be068400e8493027605442de8c3b07be0f8c1ed8633027625a45e68a5108f20bbc29885b90ad21d243f08165050a2d6c948850d0c4a2c1c4f091130206006410982cb03ae1f9a2dec01d034201c41f183df092605442de8bcb149e259c2dc87490ae233345ac45bd85e200740d08071092611dc00e813b00e20f7c1f183db034216f427a894504161fd42dc45bd946e15ce29890e90fc113d609d83db0e9213d429885b90fc215c40b283512202342a27acb3b038b082c0e2449387be124c254c433186d124e13981510866124c1ef820b0d3a30e44b29113222e2d5a139c15108660f7c21182f108ee0f7c10587670d3a19343278d9722262d5c43d85dd09ea15cc07f81290b5626b458185bd0b4e12a4139417f8866263a0a0c43314b101c60bf814100e200740a8890a8ba71c3c22a41af88662b020bfc01d02fe04ec0a0807102a206ba1ecc47508ee25a20d7c45d131a0bc422b857712c505fe0a08071003a05442198988828305040bf845d08f212543938725210201c40d79113151106be00e813b0d220bd414181af080a29f20d7c21715da2b620a0c071028220da0bfc45d08f21254392908100e200741779111028a03fc0bf911316aa024e2fc8283012647420bfc45d08f21254392908122221e5a038c17f034200740d780710e660f6409d85d287b306bc0a883d88e6706bc1fd845d08ee1254393875902a2243c1ec83b50a621e3c2d1873311f901c600e81a102fe06bc1fd845d0f5204ec038815112e91ea600e81a102fe06bc0a88970884710cc4b241af88ba11e424a87250e4e1d8c3ac81af084604ec2dc857124ee48f456e4423835e117423c84950e4a420421187a9222e1ff23d4c43315b5))) (q (q (ReplayFast.packedGroup 6 0xae453041c5878224720cfc3b514c649f450540938032024c0cf90ff02a20a942158c45228a087476281c4843b451412e845d043a08cc24a83e304ca0f843b384f484671c9c1198318843b451412e8e0f049e0a8422a821d05722922152c25d036e156c210842b043b31a410e897c82ff1ae405c4093833e0064215809302a22e52049d145012605fc105c42b188905fe215817f038b25ac22e81c5092a2d741f181030bea2f3a0e2c7250e4e42043488cb1063e156c50e417f89223b140ab4093a28a0714049842b228a2db4634817f12fd024e2158ba90e92024a0e2c42b054a082c49d8ba7038a2cca105c431041625f4496890712920c9417486b10b71082e17983e10d22082c1ed831f14c90f863b3869d24ee444c2b885b9167d0f6e22e869104160f0458d8be1050a202a152c45d0922055c17a8e0f05061d2424c829f04ca1d9c13985dd04b21934178890684e718b413b82750a4a2652132c6910416062a127c7250e4e1a4418f824f1b8a2e9a127c749054a23c20cfc01920fd05fe88990810649024e63482b914cd007617286a88033024c00c84cb0f1605fc00e819f17fe11845c282c305ce11dc18180c309ce12541ed8d751a5e15c4048929b01ae1aac042882a834313ec187419f9dd2007600e809382fe2fe200ec15100321f340bf80930996118412e8afb07821a3c84083ff12b611e48898b4d003a2f0c1f08bf28127054400c84cb0126118412e82f702fe068424e826508c205fc00c8a3f059a067c6cd8b44834325441688b45049e13b2049c4cb08c2006412e83ff02fe3b14049827307c2068400e894283430a943ab81a0899705fc3ff426584ca23aa049c95901262be425c8d96893b09742ad874912b227545a58d8515f10ffe1ff801902fe118412e87cd02a2132c4ad8afb08f21272265c477092a1c9439390810d22132c1529113080a2b7a265c3c112310ffe230801902fe05443e687c708ee1254392908107fe20a48898b4487ff05fc00c87cd0f8e11dc24a87270d2206c40cfc3c115e905fe0cf817f084a13cc0bf801909a215cc265843307fe30c2265c0c31a7e10cc5268a2308ea132c22a457382fe067c00c80c301f6045469f85bc89e713cc0bf8425033d13ce0bf84d102a210cc5d944d1833e05fc0c98018833f05fc00c80c31a7e067c27984d109f60aac52b425f8a1a097a279c19f02fe05442f3817f033e05445db801902fe067c268845d08ee12543938691063e054451744d18606030c6a581151a7e15ca12fd0a50ef1067e0bf80190606030c6a581151a7e1c3c12f819f07be134433a8a5089a30b9c1558a46833f097c00c817f018634fc1818d4b022a1c3c2688a5d033e2d9a268c0ff08ba11dc1739121092a15c4392872d05221b54339818109a2198c50d44d185ce094c1498e0a84bf05fc0a886bd003205fc0618d3f02a20c0c6a5811504be1c3c5cf8151018634fc22e8477092a1c9c348914909e615c42dc917689771c9c41a425f82fe00640618d3f04be156c25d84d107be1c043048675833e2d6a304c2e70555134622e84d10c1210cc5bd809705c234ba304c2c108ba11dc8c744d1903e1c4225dc17f04be156c0a8845d0f2210cc3eb86091711097e0bf80190606030c6a581151a7e12ec12f83df0e1e10cc386425f88ba1c3c33a84d10866097c63d44d188ba11dc26846758cea1c462198a728ceb11dc24a84330e5a29c433a8a228e1f030c2dec3030ae706dc6ae44bb82fe00640a884bb05722e7225dc0c302a234fc3c884bb086628c225dc0c30606117486184bb0ae211d422a85730e4e13cc2de46d785fa453a363c3fb0ce3161c388464f83f6033c2d1417f82fe3ba224fc2c3093e1f4a2decdc5177916c6182848b2502195c2fd858d0ef115ce2198b3689bb11e422e8455092a137425d442391ba05ac47b43d988663152119c7250e4e4204348911307820c7c504418b87820c7c509417f82fe062c00c83d9046625ba18cc6910ce108ce09d823305ee117463c8ec509320c62119c47902760bdc22e84231d8a12642b990810cde444c0db823308aa2d522b9c45d0d1e0f04586442388f20bdc21190810cde444c15786c716ed108e22e868f0782097459443d982fe04ec0c5801908460f6412e813b08ba15cc2ad8ec50ce21a3c34887630e4e13d22b9c921080a1a44393845512cd108e0bf818b0032108c23c825d027611742b9855b1d8a193c347908122262d9a2b9c47902762cb4202868f2102444c5be8431003a2faa211c17f0032062c23c825d02761174211855b1d8a08cc22a8afd13ae36145a7442388f2097409d845d043a0a840db8e0f046611545ac8b051b0a277a119c727217e15ca10ec47905ee1174337868f0e4a0f0422a8b0482ff25c40bf818b0032108c10e8233086616f418f81408467445c2198c76843b006410e85b1086608ca33bc9c30ac2000c33b86b9007203041c3423388ba1b5c0818c0704651b5e22b8b7a8b7b11e4347908122262dd22d8c019043a11742198c070b622de210ec1b705aa0bdc22e86d70b56445c00780c10006056c108821d0072074c0b48dbd165516ae2198c74884711e417b845d08461c9439390810ec619bc34891131b2e09640db83c1063e03fc2ee8a0f0b562882211c47908aa20620bfc0190f9a062c2de897508ee05fc21187270d22) (ReplayFast.packedGroup 6 0x32c20f9c0a9018624f47178a3c813702342ad8bad15d202340db81f3166a026c16081568137084c04681b705ba0c141e08dbd085e1a3c0b48ba11bd6074c04d893c846702342ad819f0466055c04681b7058319a4061825f8606097c0fb4233833e07cc1198b0b033e0c1404681b702ae030c07d81f701fe06041d54233811a06dc16e8ae31692119428f82950e4236f409880c30cfa05a410e809b03a507ce0468689001d07360f98786833f067c0d1c55b0119067e5cb8c01157a2c2c171851e811b311c2ac8a55039a311c04681a317ee08cc046819f05da2e5c15889e4833f07340cf8b5e8467311c04681cd0ca63132091c7372225023609181cd011a06c40a882cd17ee2d7c4b68465012e436c65841f3885e3122091c1cd188e048c0f98c4c8247313462381cd011a06c40a88233157a132c5af82e90d1e420461e818512d902365cb808d05ce0b04268830e811b07340ab8c470246313416d911903e616140464123839a311c0918c4c89831d9c34e84c0858f0f8c86b41cb840606d416681ca844f466c6cb41cd988e295458589e502d60b1c2ac80f109961a5434986c10da6089c14c81cd012e2fda268c4d10dc907b617881ec89e726cc10989b8821b0bcc08685e522ba358a273cab10306276226ed0af24e9134634884ca899b2a1c53d832b15a1132e18f8bf684fb09f45b4869d0da21f62262c2db0cbd130e2178b14897705ac46c44b5890637ea253c47d0e1502de182855f094e02dc14f84b50a9e00b225ac5c32209129e25a858d0f0112760c2827c8873242436b891e861310bc62d427d96d220f460f424da38609f20f9c5430c89048e12681230c020c220afc981159e1a1c61440c9860a1df421e92810cae162c3c1407b836e0c1416e800f0192030403d87dd0c761de40b0818f03e5051621c814482bb05740af86da892b162409b85ef0e3d123e71187b68317062c299430d85b213fa106c2e3040e0c32079c0f3041904d609a820c884310841ab44758b0a1bca22ec7c50561072604b81c9063d115631e831e881f44640b781310ac2103c303444588ca0202210c52307c50ffe0db82fd0f250f8e28590cf03f50f861d4850507410f7e00480c48727406c80e83b31d950e362f8861a864b081c37384c4811b05bc046860c846713342a482d72512162409b843d0df600cc8b3823284e717cc14185d505f61624707829f04e50c660838105124d09362a486e909560932184c5fd00c10c060d88156849b161412640118be619b4008850d042e04c418086390719082e2c4820a84db06f401141f985021cba049c42b0032024c5fa414b8baa004414d814a811b44642c0819302de0c1c09886390b66156c04682ba83830b440da81ca811b070404681f884af0b5469b42338a06193a105c2570ea20e4a0cfc2db0b960a0410b868c83171a8c3b58d62824323d410488da812704840c580930032082c0cf8cc908560b0c119831f0d221b943938ca5106a2d42119ca49093a11d48858454833f127c215819e8417048400c842b04160c7c34887270995082e2198a62833f067c4af87750ba5048600c809303160484215820a843b0c1c07380fa8417156c22e820b043a08cc1838cc90efe111436f874514f108760ea82332232181c0b7420b8ab610cc63041218316024c00c842b024107161719178824318e40e2820b046604c4183821d036e030c07d81f700ea04841368727106a3082136c6910e610876610847508aa1cb433983ff13dd082e253820b0aae0422105c20b106a127c4af41c5987e071422e826d043a0f7c612879f155d09b62c48346843b087423a873a843b1254393872d0ce60874350843318cd08761718dc515990716184821d038a08ce24f8978843b20d426e895e838b117439386910416123c24f81c484171cb4339872704160c4c1f0420b893e241a0fcc68301f5062e1368019031610ac51584bb063d062e18c818a833f0c7c478418b8032062c0a8820a831712440ab826d012600640c5842b043a1dd42108c2108aa1c9c3488ec503f1062e215877503160f8c22e8232831711740c58ec50a92132c39384c30d220c942a9878883170bec0c582831c1e17cc14f813704e5062e22e84cb0e4e1a443ac819f0315132e41a873a89871c9439390810d22130a264c2e90f1909b613683190995111616c86390b9615842a88444891f18e418289c3036e0b6412b924d017a000c01c92f109910c66215809305f6006424884990f0d09b600c820b091e0c642158093003209b40a887750843117421087250e4e4204348872922260712136c1b705aa0bec31c858903e6268432a84a704da1cd218cc48f003210ac0a8845d0eea0f8c392872721021a4418c84c3898644440e2448f891e132e00c90fe891f06c4247420b8856117410584bb8d2212ec5c7448f81260064265848f02a21c747fc44cb8856132c3ba84550e761d245c744cb88ba1c9c348820b05aa383c0fcc43303f1130e1e08afe84170f0457340938126006410542a5842e0bfc098815b03720b6451a82a4893b130c50e442188aa30821ffc3131591024e0498019085611dc30a86eb0dc20f8e22a8c1287c337144f843db88662c62192c31f14090c665429113120d0a9614085cb02ea367c05a810f1ef9024e0498019049d09962158ba2849f10ac61f421d98c6)) (q (ReplayFast.packedGroup 6 0xabc073401982a2024c111814100320fd462080c30606352c69f81150222062406f80d70d5600fc01e828d0d96357200cc04d00323102051c0c3060604c40db82d9068e028c35c86ac83c301dc8fa83c90521019e0338d7c8033088c0a080c3060600646a58d3f022a04440c480df0d56078c0f5828d03c247545ea87f906a2020c7558d1a83c307845ea41eb87de2f520f1c1b705b24bc20f0c33b010634641d1404d98820b6c111814101860c0c00c8d4b08da045408881890c8e153c02680df0d562f541f7808506760f8206fc1bd01bd073e25784ab0c21050621581a3002205040e781e112d606bc16981e318820a1424c82a71cda08fc34e9111184e130481141e3878631020f0c1cf187d076666b8ffa839f068c0a081cf003207641fa81eb0032156416981e1050a343c707868103a21eac2b8868724ee342c3b3810303c62d620f5c01903d3122c88485550bc507660ec81a283c710c40fc8103167907660ec8c170d0e314a0f0c7970d0e1e6a0ecc13b0c95075e101831c839f050400881cf12de00641428681104507462d1852500a5073e0088970833342f40cc41b98d8a12a2059cc1b0d0e3162016cd0f0be214f40598581101a00b42958624835f156404941a394ee00440d78141120a024c0af8ac303622a0c0cfc76d0f5d0506774801182a205040088a90828305440a0801115c9056628e84a11a3505060a0801102b205440cf842504c9067e0848092832315dc5c84141802206440a0801108c205445cf8c7d0ece1d644ce8b9c8323024c23687ed02b305444644141802205445c6402185f21262008c021002229da010c43301260084008814102b205a62158b1682b304245874141802200842128b0e8043004457e8b13058605a2008c43301260044010842b157500860088021084a06ba010c01100420f5c0d74021802200845468419158500860af8ac0802310cc0108093098a004208bc46f0ec900460a08117189e314412786f70ae2004410389e680230044171904f0dc62d8436186d513ce060c0f581e901520a6407d80ff0991050608b8141049e056437b4117822e15740494117812604240a0410b860e34fc3fb8603022e042a0a0c4610282081417186cd18a904262aa8108804300840c8809302be315a0c8c2c3032205a43cb419182be024a010c093032200842ae8c528323024c010855d0586305c0b4c5770a29008616180930042297428a8577148d008601082e3040a11843668c5880431bfc371876318fa008461b8c1b02bf11b43f6414985de05220adc5890b4505668d284ab2151051634e86911b8d039614a8dbc81933a841b88e9a818310b461e404b80960d0204dc72b09c9023647984bb123d022600583de81070214041802280f73d740968e8a800f02342b1808d05ba01ec0648131000e06dc33480c306061ae40fb850d0ef1001e064815101120234064807b000e156c1528b5f01822af44f28183198e3fec9368cfa8113023403d80c9000e0a948c1819101d6156c04d8b5f01822af433f80888137156c2074089937e274c22289f8800f02342ad80c9000e0a340ac81cd200a123485e927f032219e403a842700123a340728126800f030403d808d0ac203240988637042e0bfc04485c7039a001c69f8117019a09dc11e8cfe81130324046807b0ac2085c09882dd05fe28d404486370b2206e40608647039e10fc21e845b20460924075809b028a099c13487d11f3a40f481784270826316a0a2c2ff0fce349c252803d0289026e04d89be82b32af45af818313c905160878604819301ec04682dd0c6e055c06481b70e460bdc33b40c9811a055c064807b028a156c2cb832f050a12640b98fe503a2047c3f482a702b203d400a81911f3e3adc7c88f8718020ecc7d180cf01aa3b8c72c81db19e905160648157028a2d7c4b68c490e6e444c351876b0d3e1b640818e6b189a1784065865109ce15dc55e4145811a115c0e640fd8a1200b2064c30100f503065d58acf040e27ca04dc081189901ee046855b163e051404d808d02a201ec76280c9189a2d7c4b68d8513c901ee046814500f603045718b21123e1b2459285b109850306060807b0136051417b808d036e156c62680fd0426056c601898308ca37ac6e0415b8656260207ecb49125e11943378dc0818301ec0a2808d0b6207cc0608c0316e2067c62e40c1894e030407e86670c2e09f2060c42f16d101ee04d814505ee02340db81d505ba18dc03d80030c761de40c780c10872336c59240c1811a026c0a2807b05ee06dc00780c10006056c10882dd07fe00e40e98169034618ec3bc818f19b6057c4aa41a3980a057e2328dbc828b023404d814502a2156c07b8b1f1d8a2dbc0af8c6f157a0b244c0863503c5057e0788ec502760bec08f87e919ae343478f8f1d05922dbc109815f154a2424563819f88ca0bac8cb415f8fd207640c181d7093a23620a2c1a3163e057c04d814502a207840cf8c6a83c31334484419f96de0b2412a832b0d1e3e044aa414582be067c04d8ad5180a2dcc69d846502a2084c16489870782040c3479081028a07820cfc09b105e067a0afc08d0ab6026c0a8815f18de023488b855b033d07ce4c1842f12ed067e1848c6a813702340cf81b704662ba45c384650136156c0648bb103e6003c59a82c104be19a2160c93d1c5e) (ReplayFast.packedGroup 6 0x4dc0498559173100de04980b70592101434880370dca15640d040b7812600442b18461085600dc24f86bf0ab2048428d814080b71d8c840863505e628f46cb927704b2057402d4037807e2e7a008c145016e00440718037026f385c25886e4806f00dc54840e381c600de05b8151026e02dc00882f108c21d1401b8b8c828b054405b4141807e319209bc0b702a200fc05b8011080a1a4437281c5173d02de05b8137120900de01b8404826f04dc05b8141028a246c6e3868f0ec631f44ae4145816e024c4b7855912e504de05b803f12e9042606c83c0816f042405b81a308f2118420280d91559042605b80e3807e2b1205bc0b70d0e050407b8afd080a03c434784b31ea502de0a080b7017612e488840bb807e2c4a05bcc1d007f006405d80b7007e064c00840bb803202dc586403f816e00fc24f891a807f02dc01f8ae4816f02ec04980b70212038a05bc4050d321d8491e813708c21d1417184050d221b9425f849f0856024c05d8145016e318c4c5851b16ed05164858425159104de21580bb007e038c2128ba28177024c21980bb0ab2313a073c2e502b502ee073845f026e051405d91170f0a2d8a05dc0e7026e051422f842b093e1d1411882e31596064c05d4145807e2e6a09bcdcb01cf039c219846108561d1463382e1222e2de2073c03f08662ee2071cee9007f038c049826f0916039c05b803f0175038e071813b007e093a071c0e300320512073c03f026e039c049814104de122c0b440e782a2039c09b80930856101429c826f0d1e122c84084330edd04de0a08137028b00fc0a2813b02d1051601f8433164d04de0a880e301cf04ec202868f210210ac01f874d12f1038e071803f1b96313a071c42b007e038c09d8c6281c716ac01fc1af02a204dc09d80e300320bec01f8093085609cc073855d08c2014c93585e919ae15d42b88145034605845058aff03ae26c20a2c223043a28141948a84826f00640d78151028a1f3409b842b07b504de9448471026e17743e68093085615542a587890462199c2198b6a828b05140af41618126157421582fb11ca247488b816082bf024c21581e907b5051621581450462024c2ae91170cb60744219815e846325f46e5897a828b024c21581e90866319c0a2874a81570334055421d844608745328a1d0c8223c2111c9f111ae19044db421d836a05ac1018fb3030624b41308b5083930824158816b052e0722108c29f2299078e0788ae4815f0d64056c53b071d016e02d83d3015e02b436e866b082216a41c8403d8bca00f20ecc2fd250d072616681c8839b41fc0e640c1886203020e8c55d24d506fe5ea8cba813f027c0f141ab88f212d2071c4ab01c5067e0d18a7a8283088c0a0406b85fa01aa0bdc1330f41058646589130346060c10181d882bf108c46e890d1262060c7df415b85c6243a073c3f50b1204dc2f481d081b31a3c348913921021d8c19040bd840a13a2051c58902b6135c3c0409d9f2a1034816408f875e212201ec76904710066049808f013a088c0a0825d003200f4193827f042e0b4c2e0879a807b006404e8223028209740cf803c8033088c0a0825d003225c204ec09d0ab2088c0a0825d07b1027600c849102ae088c0a0825d0c95023e00c8ee8809306f405e83ad013a023a01fc4730ee900f62198b628033024c02483f504460504061855d00320c0c07380a3007a0a040af8cd3055e0a841188087230643ac124403d807a021c8c190e71a5900f601f803d048e1b2c2aa85c5070d028e073801900920fd411181410186157412e81930606124404280df01460a040af8cd3055e0a84875824901d60872051c2230282039c00c80490a62030c2ae830300ce028c66980d90c4d039e02483f504460504061801901ae028406f80e708420dd42158bce82bf17342e286230172168a073c3f50186035c29883c50751028e15782a10d19019e2e281f8809301240b782230282030c07d830300321e8c88c816119921094290911b014646c42e6832301ce357c150824900ce457a024c01900920f5c127406787de0ce487583a28093019c00c817b02be088c0a082850356084406181bf0092118424880d701221ad421587191a5d06fe0618303052207dc28081bf0b1d084606183ef214619a40fd82af0542141c90f86f9230609220d5c0c30606352c6af9191037e4b34148417b82be088c0a0801900ce028c31281ab039e1a14061866903f60abc15091a70012460c0bd41ab8c4a030c1818d4b01be357c15782a10462084441d41a78356069c68341aba06e06ac7414231807e233a100cd0110063bc481b415f8446050400c80670146057c1818131046e08c46b08d7c81bf030c1818d4b022a0444355818901bd049e0938e8c80cf088c0a080a30032088c0a083030186019c1198d4b04ca095410082af0542097a132c01900ce18ba119c62f0466148488d82648467030c18181150222062406f86ab1aba0abc1508d9e80cf088c0a0801902be030c18180668403080411986f90012460c132cbc7048d097e26c87b084ab1a1431442338a52428c283820082f705ec124421d88561ad46228461010108461818d4b022a044420d81eb06760e920bfc303026206dc2ab82d902fe0d1a00cc019081241fa0fcc3ed0ce2014a0f9c03f219507ae1368d5c81cf0abc10b821c809b)))) (q (q (q (ReplayFast.packedGroup 6 0x5440fa8479023a17740b4838703420384215416988f2119c0a881f50352068c38d816903de0d4a0d4cda908f1068e23183b50e360b8204cc1f50132054423c81a303de0d4204cc26d036207e4141811d0132408c82981ad03523a342508fd483f306c4003822283eb047430185f30399070e0e1926a823b055408e847883b311ac00340e581ca465a08ec63f023a0a0c0d880f70ade05541ad832101e23dca01fc03f13d104760d8811d161a04740aa800701e205f421841bf832206366e58168823b05540038151037e07640c7818d05fa06c41dd8655063649ac14f82bd04ee03fc1058053023a16dc0fa831306ce0c24233869b1b2d07d600381f901e207d40c8827d09ba371a0facdb5052607d4152420b83f207c46da8293054a09f40fac0f10e6e0bcc8cc41f186ce0c8c1848227063d06fe0d882fd077605440aa831b05ae0a7c13b80ff04ea07d40f881bf0ad616240fc926b1b6a12920fcc2ff05f60c9c0af90c505e6204a0f8c0ff05260b341528dc70d1e42046cb827d041609b20dfc15505fa0c6c14f8277036207c425383bb07d2054416b81bf0b3618b20dfc56f023a07e40df411d8b6a088408e43e986360a7c13b827502aa054493580ff01ee0fa488b91f5161a36d41eb80f11ec2102c7ab43e98ae212a46da83e889530bec685815e894f0bf492241f183e2486a252c313064e0ae419143e986ce342c184424d85fa09321d9c3b30ea648c41f4449f8a8243a42cc4035806a3d2224ec0f116190bc61788f6506fa3db2178c37106ca3da211bc77306e60e2483741d7893a08dc17881d6893b0b9c1718160828b05140ad85e108251246348911488f3001c1ed405b8906016a23bcfa302563a1a214c42913b5086e16c821b0b8a090a214d1d911b51046305865c819303241c2838306d63a72064c0c907120dcc83543a1904e0b0c18586e3210225bc55f9111182d0d7e4d589db0aee27f200cc019176d09ee353827a814b3f9412484e101490cbe18c810312a50c1e2148bfc856b0ad43524269800e0bfa132ce59025a3c820a7c481211902c61ba80b1084504e619782b905d902fe0b7911902a210941468581045e16243f58307091a02fc0a7835f02a2109413480d509c204e41cf826484d3160411785890fd60c1c24680bf029e0d7c0a8842504d2034c27083a104cb099421a847684d316041178307091a02fc0a7835f09c216243f580d707f6167c1c78d1b04d102fe0a88425060e123405f80c3019a10443a08ceb02de468c88c8581045e14b426d8477049613aa208c307091a030c05f8741019a10940a8828d1a3609ba132c329082208cc3768264844710c45868dcb044511de1958a9d04d21bb42094037806e44440b0401180221fc2239c01109e5001e008800686b700441ad446f80221fa2236c0111cd511860088e0688bf0044699445780221c0a222c01116d110f60088a0688730044484443380222b4a218c01118d910ae0088c0287d300441f443e780220f9a213c0111879108e0088a8688370044571441980222d22209c011168110460088b70881f00445b9440d80222f42202c01117ed0ffe008896c87df00445af43ed80222e5a1f0c01115790f7e0088c4887b7004462543d9802231321ebc01114bd0f4e0088c1e878300445ed43ad802225da1d5c01118bd0e46008894a870f00444aa4375802224ba1b3c011123d0d4e008898286a300444c0433b80222eba197c011170d0cae0088b80865300445d6432780222832191c01115ed0c860088b0a863b004458a431780222ba2189c01116450c260088b248603004450f42ff802229aa17dc01111e50be60088a4a85db004451642e1802229a216dc01113d90b3600889b2858300444d442a58022236214cc01113710a5e00889be852700444fb427d802227e2137c01113c909b600889f284d300444e44265802227d2130c011185909560088b52849f00444ec423980222b1a11bc011152508ce0088ad0846300446234223802231aa10ec01112c1083e0088b0083fb004461541e9802226120ebc011176106be00889868347004463741a1802230120c8c01118e505a60088c7082c3004456a415f802229b20aec01117c5056e0088be6828b00445f2414180222bc209bc48305ca040c6c79113052635c2090c67b06a60e7a084cf671ede0d9c7b540ed9f5645f47d740e38bfe321206cc0b9062e07f2050c4d7227d00760a986f509aa14bc050853102aa03644858ac3152200742408ab2803b2a0c162801c81b314c437a815501b225bc60b911121021b8c0718b99058a081c6f140e386262ed206cc53113cd028605080b6817711ac10740b7860a4502050c77b2505024e0088c14811b004452a40558022023201fc9eb0b7626ba01bc011185d00660c88a94802300640508151002200fc23b805505a2118401b81d512362bf406c813d02da03bc076805b09d9015604980550ab200dc58840a1812601541fa8011006e3ba406180b701be028406b808508622bba05bc42b006e2c2202ac037161900fe05d803780aa118401b84050d221b9401f8c5908ee385c60d8b9d01b205444b94037802200dc17b82d70126158c23680b71d8a0c6c323926b01ee188c2db840501e21a4c79d8f531ee21b4c0d487d9136902de01b8461007e1e6c23b815112e204243cb4037806e) (ReplayFast.packedGroup 6 0x406183031a96044408a81531a7e11e411880bf02a200e403380bd058e0132033c3fb01ae02140f5404d82a6054406180011a7e08c405f84790606001c0268067218606dc2c38ccf03ed019e23381a102721184950404d82a6054406180011a7e08c405f84790606352c08a81110072013406b403988ce001c048803902721184697404d82a608c400080c31a7e0c0c6a58115046e167c87881fa8003054c118819302a6000406a815101860c0c11883f507f6108405e800708f2013403f80670b3e430c7548e431d063a7c09c83d504120be2033c04d07ea0fec2108059817a0e3c87081a6809b057414b4049886a02f2022c0c1017900060a981510d6a030c0a9800101f611e434b83d8808701fc05e403d874e032405e4001800202f48e581250f824962000c153046200f430985310086000406881e1074d0006290911b02a2054c00380c3060607546af8001036e026c14381771e923ccc7ad83331d61010e0a98231007a14c4021818f0e56054c118803d0a62010c13382710c56063c087804900b1010e0a9823106060a441e68587037a1cac087403d82a60732000c303018608c41ef8043007a0a843348d5f03ee160c1408163048e07cc1388113026200043154043842e013201ec3df01860c0c0988d610086357c15b803c80870a040b1925c807b04c418182bb037a05346b0823102fe030c2908d6900ce08c406183031abe0adc1508521009a1a0c0bf91cb0566010c1fa803d04620fd405e8131029a045c12490e1178e0e3a021c0bd01ae010c12486230191010e02180450289019e1fd8067014e035c67180e9011d019e1fd81a501ae43ac0338248834b14c41fd86c7078a19ea0aec69704f905161d18335017905061c780bd817a2dfc0aa840c817b05045ec80bd081a0fc420683fd17a502f60ae8bd7028a103451c8a9d02a6251c05e8bc482bb2f4c16181450aba2f044e28bd7153a20741064145881a051439c8bd282b71a443729128828b2f640a0cbd30282156c1738a39055615645e041418d2e2f5a09bc43f235504ce24287a680eb01d41c4837f1ed101d6729837d1c9901861ac8013002a101a002c0610c7e11e41ce8155050e0ff4235839902a6047c2ad80050b461e54378926b0aa615642a48525067a00cc07b829d054200d438f88c724fe032c03a810901ba034413240dd8d6e037408488cd020e235a084c105020626da03ac109020a040c03a8b32819703847c88f791e42032c7c341099ef2066c7c340dd8a323c9a065c19b0d6d0196032810880c3001c1fe846b000a126c223821f00c214942d1409f82a6001a002c005000d026e078832080b3026c33d400580b2166c2a985590266170c00282350fc900162cd846b0aa6016400280cd0ab2055424d84890732156c1ce9221067a03dc13d809f01ba09e204fc2f1013e2f040658105179d04ce02c8005019a166c1f8846b0c8e1894317829d0542142437e81f70fc100162ac80590a92154c2cd846b093612241cc839d0c7e184c0029221067a03dc06482790266189428480b500c2047c49285a51e563c8c2df8e4482670e7402c80050b360e6491080c904f203dc2a9855b0b860ab49358133138a14d47978f39034a391a099cf4f1e963cc41df8e4a800b154c2cd805908d6126c223839d074e08d42e191b7043e001414340dd885a1d1a065c8d1122e24d40e488e880cb01947b683631ed101961b68064813f3c9c7948f2508ae3b5203acb4514361c4c541406586f23d9202cc3fd000d00f61d7854700b100ee01d80dd007a464413380750302362c28985110a1a0324032848d083a10fc24d85a302b9019607f811b01d2107423884850722056c209846d22261a7c36c80cb04a605141098141050a04dc195403b807a464413380750dfa177c7f8803b0cca112c2268485091a33bc86490c700ca055c00384ab05ee0b4c14289c305764724679909280cb0a2c00384ab096e1764312403b84ce01d42ed803d0dfa47147f885df087e03a408d806500760544143406584ce01d4074811b007a3fc425585df0bb646443ea861d00ca01241a2403b810e00ec020809f02a60f1c00390e881bb00f413380dd091601d43f5819901d2046a06ec03d0916099c03a80e30df100f68fa803d04ce01d46ac90cd231649b201ed19101ba0e9c0fa8267030203fc01e826723ed00f61e08413007a056a06ed19104ce01d46718ccf0bbe047c6ac82b3026603a41a38153073e001c33482b721d2053406e41f5a322099c1b082b3019107c6825904506c641420f7c1530462180c05f41c3a22209520d9c21d087231f40d741ad849e083c0b582f8835301cc1e441a382521c5209cc1390675068616282cf05d9063616482c3062d05a671387d8823b0bac36d81b31bd503961f1921481c30cbc18c8b468133055408e81b103ea02640a880e10bda17dc2fc874901ca0d9c18e8327020a014c0f840e581c204742fc85f71c1e0a8425390c105061d240a881f508f206c407282fb00aa03c40e18fc281cb119c2fc81ab02d209f40af83ab02d603920b4c5f90bba0bcc2338dc7232e1a3c16d83d707a642043b181c302d628f432883d51f9d038607081b1064103860a8809908f206c416580e10aba05a41a980550b7642643ae86d31c5505a60fa8479031a04742ee82590ece1a446e3847881c3)) (q (ReplayFast.packedGroup 6 0x5140608168815f3a94057906c82d33a7c053906e82bb080c0ae4163853a47020aec16b1f950536242916c807703dc01d41499d3202b474f41459d4e02fc74f403f833600fa09dcf1501b23c3209ccecf01b23b4a09ac1350b02182a033c23300ce067a098c131018a018473d41319cfa02f4813412580121f8a08bc1370779045604c81138002055a00fc01f04a21d3a088c1830086395a087c627039e1ec207dc0fb021e077c0ed8f8c821f3b7c0ee8ee481f73e147cc81e71dc1039e1fb839881a706d40a486c503d9008601080f309320a1415381750a9a034c29883fb01cd034e142849905aa0aa42ae874902aa11e416f82a704ae008412d810f081e120c08880fb01a603ac0e991991fda11bc0b286288223055424c855d0e92106412e84230a9a0a14153817501aa033433c80e70b360edc0658254821f0a1424c82d505521d242a6815508f20a9c0ba82df04ae0084087807d01aa0444073c62f0c5a039c2d141118206149406385c50e6e0914075812e821f1574081825b01f603ac06981d31fda18a40b281ab2331034e3ed80d304361f2c03240b18162095207ec5b705a2190c3ab908101e6048c1f740fb848a049c2e2811f02ca344406340f58f2a35142a080e70af903ce4b780e987fe03cc4ba80e911de03d408740e981e625d41ff8155127203f4074820911a903ce1ff80f311de03ec087c155127103ce1ff8739120a055449c88d5040e043c0799022821f0ffc0aa89390e72241446a820705c6156c4b9846709de246a079c3ff02aa24e439c890511aa081c24380f309aa00744cd892b0cba25ac0c181071f0903ce1ff815501e60a3207ec0fb12ea0b9c2ac82ab12a103ee1ff8739120a0b8c10280fb1fce15644a840fb87fe1ce4482897305c6081423386cc81eb002434b897281d325cc23382e70d99024e1f08c7d0125039e2d680fc81cb0aa46ef40e390120284030900b2052066c7ec40df86c20f9a06ec361069102f61bf80bc81b30df405e40cb87ba02f2064c37b017903161c280bc818710b405e40c186e602f205fc371017902ee1b780bc81730dac05e40af86d202f2056c365017902ae1b180bc814f0e2405e40a1870602f2047c3790765022e9408410810f035405540818b36028203dc48b01c501e6174832480eb0c1424a404b8906119c0d18080805b136c02540238d4e458200ec02d0916008c00e849a8047008c016928b071a0fcc1fe84ad227d008e01681ff053a0e341f892530b9200241f991a8803b00b41c6848b0be210fc3da841d00ee460401685f1003a18b426a802302760a1a030c3770179013e1b3866103d100b6016878b046100b6003802d02760cec0118313084a039c2198261000e0cec15f885b03d100b621283ff07c2109401682c50022216c049402d82760fb200dc089003603d2011c425004604ec0ab40238be2008c3d6801d071a1404016928b23dd008e24585d103fe0a74153802d071a0e7401182490b9a44fa011c1ff053a0a9c016838d0be2008c6aa862d003a482a011c23b0c4a007428090fa8027081c1d0400b8a2601e43834009801203540038009092e076416e864703b2001c00483f907e642dc011800b017a156c31b855102a6000c009812701ee460c1ce80ae80271d941d7801321d9008e005800700120fe405e83f3216e15442b08023017617ac31685050329008e0ec82dd0012001c2a880030c8e0fe41f990b7090a02f42ad802300260ebc88f877906aa02b2011c00700120fcc0ec84850c6e0b742a8817b0ac2034c0018647019e0fe485b800b017a156c02784590802008c0b9853b071e433c28e843513f5013e0dd81d30d5e013c86790b32302164c86b83e31a360d7c03d404f817a471419b838e8017076416e8647000e002424b81d9000e002416e83f3009e18dc15a800308b2154404583af03a6002c2b3404f809e002400383f307f202f42ad839d216e188c07b849d00e9013e003800903b216bc3bc85610aa218dc1f9844701a6033c2d7845307f202f486a85d7047a08ec027806100460d540ca4061817a01840ca4015801a00540434009800e156c004815507e2076424d8485011d003e0078129025a397a01ac1d9072e001a00dc01b002a0312007cf2702563942004c00705ba158492a856302a6003c27281e5100e0024690400f800e00d492a8623001e01961c083a90179003e00383990ab60e7492a856301ee076401a862302aa01948fa828702a6126c6ed80cd0156003c2ca80a7017202fc00bc19b002d02fe2148eda81733d3479e8ed722e23d42053c007073a156c24e40658fca02f424e82f0806b001c1ce80f70ac60b741cc92550ac202ec2ad80a700ca14145ee85290a0e054c05e80b91bb6034405581d32436047c065803501ba12743cc40b9893a1d52032c065014f13940f288071a42054c004c00b0012496c06b406580ca143c316406581ee01943f780bc80cb1274032408f973230fc62986ef189d008e2278403083e008a03fc2ef1025019e6e58432807715bc35b803f1ebd00e66e5820e80030c0c0618153046205440008d3f1a960454088803907ea15740c480df01ae019c0728331008202f42aa803b239e07c201dc2311abe0a8415780d700fe343c6c980d9017200ec0fd407f850e026c7ac8eb11eae3d5402f8ed8809b05a476084508073) (ReplayFast.packedGroup 6 0x2091c5d10001044e0898000822f045c000411d826a0002073c0e7000103d607a800082330534000400b8016000208ac6bb0001044609b8000821f04cc00040b7816e0002086c4750001041e1f2800081fb1cfc00040fb8c36000207cd1410001034e39c800081631eec00040a387e2000204dc1970001026685d800081271214000407f890e000203ac489000101c61fc800080cf0fcc000405787d6000202ac49b0001014e2348000808b018481f4039824a015a01bc155000100be20b80008047054c0004021804233dc7304021825a04ac79640119ed204a47d44007874a0502000c2310146004401780590002008c2d1800700420a14169849903620a9c23c846701fa097a003c02f04de001c3a4809a800f00dc03a800700a600e42198161033e0bcc2418812807300bc02c80230b4614ac0bc826f00a600dc01c802f00b2008c2d1852b02f20684029803702be0c9c241807e8073080c0ae8fcb0612034c0d6403780b200bc01185a300ea011407f8071240209bc000803706ea10e40c180390135014e000836700ea10e4137802f00b2008c2d1852b02f205740a8403980ea000421c802f00420a1401c8150806f00bc02280ff00e211e413780590046168c29280750206108c01b8d0f0042014c1808157083100de017804500e2106c23c80751b8e1a3c8408036808b00bc01185b9018600bc02c85a30a5616e403a800105b608e4022846f023e48042228111019a03ea022c07504720b6c0178749036205e41eb815d0639008e0178075000215c4033802308f211bc022828500aa041c22f809901260eb418e8d850889024e000847b01260dd4409841a8127060c0494099800206bc18481ab1025024e6488d6280ab0004152829904fa11cc08682da808b00bc033802300aa00841698499054e024c2988044812700bc058810e80ab01d4011924f08f204542cd811c804700bc033807500020bd43a482830362024c51d80ff0d4e008c91f809901f214c413d805481f301d4000800702b20a4c15282db05820b34233832c813301d400382ff02a210f419381ab00fd015683d8001000e02640788f3300aa05d40b582f303564664149409980ea05bc0cf409385ea383c14180930bee06c489791a104e203e40934093853e084414d827480cf01d4017806705ea383c14185f9053e084413a8119225d019e2b8802f0b36019c0b88093050a02c431340678a8200bc003806700420a1424c856d21d2138c40740678ae202649358066823b14746ed8d1a813300bc0b2859b0c4a11e416884670131024e0e8855d00cf11e403a811500ce05440af83011b0a0c9a033c093033e106c0dc8066812700040ae816b012610e208ac001054a0a6413e817b0599026e00083ef01e60f646c2832080eb04541f78115005e016403a80a304ba026c23c8d150d1e420403382d105ee18cc0008213023a03ca06dcef70fbd02c623c8467000203f204cc5b70c861d5c3af9081062a371c033c0010612106c65883668073080c7fa4037800205a41ba402f802200dc000802f035e103c01c869d024500e66e28478805f00dc23c802f00020dd410e8353244e37143b3402f806e11e416884671b8a1a7401c8d9703aa05f4520923d01b600bc02d875680731a7451e8cb1000202c201bc001000e004405180990322028c01c827f05a6004410b8099000208fc3b38037087606ca01bc0a30072085c169827f002208fc34e8099000200dc0d740398072001c00881bf0072004400080070146026403381e906a6063c84c4067800e06540514039800e028c04c8067002200041b3803906110686003831305260574134419183d20644219868704c1065604c806700731a1c01c4193858a0b9c1878d750dca10dc4ff418fa13a06ca0c6c00306190626270880682ff3fa405080611fb1052606280611cce066c73740af829203140308e94814f02bc70180a7192d02be06280a1193102ae05580ae82f7120c320417787d611a41cd849b01a2112485d40338a9200ca0b7c2030599055e10181c082a3054417d405981aa0fec1fe83f50b42016413741078582108c0cf816102a2361421c40a38002055a04fc1b70f4a07da02cc059219e0802049c1611b72108a046c0cf042901e603c806101b240c203cd027014240a2000c2310022054400081d7011a0b4403c83ec811b027c1ed4079861e1b8c3b1809307b1004603c81cd00220f0c046407580ea151405140118022055c03c81cd04e601e407b809b002211bc08f8f2c80f301e4046c01102ad01e624591090bc615542ab848b25120f84202808d039609ba008c15107da0544008800102de07bc23c82d10bba109c1f083ef020e01e4137417582be09f40b5830882e7410405e8e86829305cc83040c18292030405e905c803f13f400f40af815e3a44060905882e702f4751414b9276040c599413f817201847478e4d1f6e04a472d40c9827e296c04b8bfc817742c430240ab819202ac05d8e9881933a7c064905c822712148ea86650779042e0f180f70f7a3d7a071c0f11621012e161804a809f01945ef80e28023044c23c814b02160fb4008863f031a19841f0804f10b6083a0a5ccc90216052c18b8dcb0651052e664814b1b8e372c34882330dca07120a5c3210217055c0a5810b039905a60e18422807307f401c8260828b))) (q (q (ReplayFast.packedGroup 6 0xbc307402789221d9a00ac011000a008c2dc8571002a11c4013802b18b21f140b6868f210200c45b6911312fd00c60c280f2804f16e42b88023006e00145ce8b9f0062008200ac0230136009c00a402b832600e45b240118022008c013c0050b7215c4013802f0056316401cc0f30316310a015c02f004e16e42b880370056064c018c0f303162e52015c03708ce2e7c3e2802f004e00ac079402f87f615a429885cf0b7200dc088816509e200bc285880d050d00ae62285310aba040c02682c507f616e489d869d0eb2190c2db84f1190e2c4c2d982d9014a1cf2013c5b90ae200dc0028b6516ce00860c98b30802302441fd81110a620014010807d0022008c01b80cd010a00542dc85cf022649cc009860f093e036c0b1844108b6137c1518287010608640758027005600e40188b9d137611745124039812e289a018c0970d2e285a015cb2f169a1a5c5a54027804e00ac01689370d2e256a016c1030d1500ae4ac8edd1821009e0be8b9d0586032404b868f11f2053c5274015800a16e487484bd0c1e184426f84f08023045401080910136112404c802700ea047c1fd8531000a00dc06685b90672021c2b88075002a071c519801101e6286c0c58a5c802b15c403a84710056027400a8f931f2e115c770402b972a0b0c38c830b104a1b8c613897f029e2db2010c0910a620fec01e80d70b72008403981150791008629883fb007a019400285b909c212f411a40198a620fec40085b8802b0414079401381260152007cfcd2036410c01f8ffc801b0034007804124b100465248a2b0ee2299a006c00f000e003406b8011008e00dc02883b91fb6134c1a18f75095600f405390d7219e0d5c8c18077005610540938013003a0a3c05d828c8027001c006800f01ae011c7ba803d068612ac0288357022a004a006c007001a148c0078051022a0034291824b0046003c2558343011201ec009400d801e001c01e84db004600dc00a800d0686022400c855901a6030c00fcb95188a1a5c6214019818630fa006c03d09b60d04016800d0d4e03a406280b91c9e04a472e4015800e00f4049800f024643f2009c023006e001c01a80188023014c7f5400f802600540088505003e092c007401f802615ec008c0150022001c05580cd1e2602b47864015802600440038061018a00540558f371c7d00660798c5118a6012c5cc4015817201840098011019a15ec78540138022001c032801300c202840668f0e8027001c0328011019a04ea008c0190152001c008806501ae003c03080c5027e004c061800700ca14ec30981812312396c095857f0c42188c0968e97015e169c00f400f8026001c03280ab0a0a14ec06b800f231211dc310810f23060d72007c00700ca02ac7db800e8023004400a80210062001c7b381291f4e008c01c40218af60082018c0ad002200540108031004604a4003857b1f5600e6024827a8063001c2bd8f6a804300540088007017e01e4010806d02522f7c7f4803901b200c48f88fae80730064003905f06960344359806f027100c60038011017e01b45ef8fe900320604027807903b6017406c907109fa03440c381390d66437475d40118022005600a8cb68023028403080190302001c01c80bf00f2004403691f120ca03440278bdf09fa3b440bf81c700623afc065838a8073004c00c81810152001c01c85050a0204940fd81db157d00e600990fb0a7602e403080c30032001c2bd81251fae01140cd862113c6044401740198026001c00c803900b2018405080b92016401c036853b069e3d040948ffd00863e2202cc013000e00e480480d9015a403c806806d0a7601641a78f4280b3001c0948fff1f16010e0118015193a127201cc039201202f4738403980c203147374019800e006486780be80433d9c06c8f6e8033004c28383ce8027006401080d10072004a00cc0190a2e008c00380ab002a010c03080ad009204c40768129196e3daa021c0070156034409980230086012604980ab002a044408b841d00d2046c1358044808702ac00a813101862fd46098cb701963d9c0948fa68073031403080d1000e02ac01c80772306051c72d4039a1660062009c019000e02ac282801321a244dc8c1800e8043001c00c802101ae004c8cf40218032001c06680ab00260ec200cc00700ca02fc03680072302168a009c0070026008431080188043001c01040138026001c01b9117003a0a34010c57b0255004e0038035002500667db810e8027012403140078026019c02c8071007246948698305016e00648ee856b1942076411282a1000e43e48da401980e2019c02c80130072469486983050012020489f84e10032001e06a80068033433c04f4013802601c400c90cf01aa051200cc08d019e07ec02c8abe802700dc02c80710042140c28380d50046033c07d81fb157e279c0fd8043002639042498e808027004c00c402180b201c429b84db01aa03048598fb72306008209ac51d007503a68c2800e80c7008c01b80e91736315c0258c5480a343f419e8063067e12ac028803c8267014c1e3844900a904c6011827a817f04c405080be826304c405c806120b504c682f80ad20d502fe05f80d920b104b609881490ac904ae0b98061018a3a12022c12b01720112095d041015a411a092c125017201848124125a05a02b4813400182ee) (ReplayFast.packedGroup 5 0x54935819d001e0e54066801b0032007482383d11e0500761e583d51e09006e8108f072092400c7e982090049006600c87430e0a1c5c06f904709ee037200cc579094613e43674011853a01fc08e811f0022049c06880e4802f0764019400587f6168c2c2807f0046002c01b80d3000602c40518055022200540028065222e06646ed82890269004603f811d097a43a4307860d01f5002e03f83fb00aa004400591190f7216142cd8004801701fc0088557023a0b642a683fb00aa02c4051803701a6000c00a8017217208bc39e811f0a4e059c1468243048a1f6c8c1801b2182002c070839300320074079842f0212052c1038a84803b040c0794019812a1c244bd4017806e01fc1fd805501a602c400a80110aae047422d81110146000c07d80f90b3608b416f80650f6603442db828d002e2e6c62a8ac113d2081c47f4017a09a3b34829808f0c3241a2008c3fb014600dc01180b1002100560c490e503ca022406b401181e6034c0088a29091e296a008c011170a2a4422a8b8c8023004455182b915850046389831117d9002e7cf8eb71f463e8402f8ee280070fec0018107021a007429880058e56439433d4003802a000c2dc8023002200841fd81110a62001414080270b6e137c30f800b022a0464009810f0c1e110c22d80f7003203fc1318267036e01ac0fb82bd015200ac01680e3027a1a3c34990810da600c4114822b052a13bc0a1801711bd00c64908d97165900b634b879d0c862c1c491875709020b94914402b973a078c4d3400b804e16dc008828100420014015800b173a2bac168879c801700ac013861f0b6e004414080230586002c4918b1d005a44ec233869a80170b0c011800500621e744c9847d05ca002a018c79d18d100ae01385b700220a042dc857100460084002802b0d2e00c44be8483104900c600880230502009c00280210b6e00ac34b802d05ce187c23d800b005f008c079400b81e216e4008853107f604148cb812f08b601f402a803d001600640d4834d049900b60028b1080572e7423382d10c861d5c3af9081062a371c573859d1229009e00883fb0a62173c27885f9016a138439e4021850600566a284df01e900461fd80150026116c2208115002214c40028037004616e42e7857101b600ac25584e109be138c2ab8065024213c424f807d019a021437e80d10bba058c14382a3099e09040758027173a00b40108edd01e500b64a08b3905d600b43ad40278f8a009c018802d025e040c5138b4d056226f2016c02d005d00c647088fb0562256a016c481005a2d6a017c993090230ea013c193004e1944263847f12cd00ae2dc8115000a)) (q (ReplayFast.packedGroup 4 0xbc1728011000a00343f980010012039c00782ab17e90006002802f000644a43719081000e365c08082e50586003400880010dca1a5c348830717fa03bc23286310166016a003c02f00060b0c3f982e5001a00440008007188a00d40148c58800700340088001006e004c001800b085e2ea2005c003002600540174003802600340088003000200bc002803700462eec5d2859d00161a740048759247a2e72009c00d0022000c01b8b9b006e00440068001173e00140178037000e004401a8b9d1b961b245c68b8515ca2cc434382b9152206345144011802600145fc8017063e00443728a5700123714628401782b600ba008d129005d001601b8023002224e40088037173200140088037001a00040018017175210bc5dd4017801a000c0088037173600140088015806e268c5ca4013806e2e62008c0070022156401a8023002630fa008c00d01fa0014161803700460044079401385861fcc0794005800a0032008c7f3003d003e3f98a52801724fc0828b891776089c49f400580ae014c0094001801600dc03f8003000a149c2cd828f01f61964045829d002e003c2ae926b0002067401d400f800601fc0058037000a14b414785270b3603ec32c829d002e15bc085808b01ee008c069864907f600ec0838011081217ec11780c70a7e) (ReplayFast.packedGroup 0 0x30586))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29059 : (runProg 6 (evenMask 217) (s29059,get4 s29059 0) p29059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h42 h44 h56 h64 h72 h76 h80 h84 h88 h103 h106 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29059 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4414,(R Z7582 u28 28),(R u1 Z3 1)⟩,⟨Z1200,Z5422,Z1200,Z1200⟩,⟨(R u109 Z2121 109),(R Z5807 u56 56),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3043,(R (R Z6600 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R Z164 u8 8),(R Z4644 u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1443,(R Z5524 u103 103),Z1443,Z1443⟩,⟨(R u45 Z2397 45),Z5956,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3375,(R Z6825 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z513 12),Z5226,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1592 93),(R Z5627 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2602 113),Z6154,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3645,(R (R (R Z7117 u64 64) u88 88) u128 128),Z3645,Z3645⟩⟩,⟨⟨Z936,(R Z5303 u56 56),Z936,Z936⟩,⟨Z1834,Z5712,Z1834,Z1834⟩,⟨Z2815,Z6434,Z2815,Z2815⟩,⟨(R (R Z4226 u42 42) u106 106),Z7316,(R (R Z4226 u42 42) u106 106),(R (R Z4226 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4490,(R (R Z7639 u28 28) u88 88),(R u65 Z32 65)⟩,⟨(R u93 Z1299 93),(R Z5450 u56 56),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2238 u108 108),(R (R Z5824 u56 56) u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3087,Z6668,Z3087,Z3087⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4668 u42 42) u106 106),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1486 93),(R Z5551 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2492 49),Z6018,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3464,Z6857,Z3464,Z3464⟩⟩,⟨⟨(R Z562 u76 76),Z5245,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5644,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2653 u56 56),Z6202,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3741,(R Z7177 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z995,(R Z5331 u84 84),Z995,Z995⟩,⟨(R Z1866 u108 108),Z5738,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u118 Z2878 118),(R Z6472 u88 88),(R u118 Z2878 118),(R u118 Z2878 118)⟩,⟨(R Z4258 u84 84),(R Z7344 u28 28),(R Z4258 u84 84),(R Z4258 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4559 u103 103),(R Z7689 u28 28),(R u65 Z65 65)⟩,⟨Z1354,Z5475,Z1354,Z1354⟩,⟨(R u109 Z2315 109),(R (R Z5840 u42 42) u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3179 u54 54) u64 64),Z6744,(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩,⟨⟨(R u72 Z332 72),Z4724,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1502 29),(R (R Z5569 u42 42) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2517 113),(R Z6056 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3531,Z6950,Z3531,Z3531⟩⟩,⟨⟨Z724,Z5267,Z724,Z724⟩,⟨Z1761,Z5667,Z1761,Z1761⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6264,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3823,Z7217,Z3823,Z3823⟩⟩,⟨⟨Z1091,(R Z5373 u84 84),Z1091,Z1091⟩,⟨(R u118 Z1966 118),(R (R Z5754 u42 42) u106 106),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R Z2970 u42 42),(R Z6518 u28 28),(R Z2970 u42 42),(R Z2970 u42 42)⟩,⟨(R Z4306 u84 84),(R (R Z7501 u28 28) u88 88),(R Z4306 u84 84),(R Z4306 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4596 u42 42) u106 106),Z7745,(R u1 Z102 1)⟩,⟨Z1391,(R Z5495 u56 56),Z1391,Z1391⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5857 u56 56),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3319,(R (R Z6778 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z420 1),(R Z5207 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1554 29),Z5592,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z6100 u64 64) u128 128),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3613,(R Z7056 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5287 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,(R (R (R Z5689 u42 42) u56 56) u106 106),Z1818,Z1818⟩,⟨(R u118 Z2778 118),Z6390,(R u118 Z2778 118),(R u118 Z2778 118)⟩,⟨Z3879,(R Z7246 u28 28),Z3879,Z3879⟩⟩,⟨⟨Z1160,(R (R Z5396 u84 84) u103 103),Z1160,Z1160⟩,⟨Z2035,Z5777,Z2035,Z2035⟩,⟨Z3006,Z6560,Z3006,Z3006⟩,⟨Z4362,Z7535,Z4362,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4442 u42 42) u106 106),Z7589,(R u65 Z19 65)⟩,⟨Z1212,Z5431,Z1212,Z1212⟩,⟨Z2189,(R Z5812 u56 56),Z2189,Z2189⟩,⟨Z3047,Z6616,Z3047,Z3047⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4652 u42 42) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1462 u76 76),(R Z5528 u56 56),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2412 109),Z5980,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3386,(R Z6833 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z524,Z5230,Z524,Z524⟩,⟨Z1606,(R (R Z5632 u42 42) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2612 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3672,(R (R (R Z7127 u28 28) u64 64) u128 128),Z3672,Z3672⟩⟩,⟨⟨Z960,(R Z5307 u56 56),Z960,Z960⟩,⟨(R u44 Z1838 44),Z5722,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2822,Z6444,Z2822,Z2822⟩,⟨Z4231,Z7322,Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4510,(R Z7646 u88 88),(R u1 Z37 1)⟩,⟨(R Z1330 u28 28),(R (R Z5457 u42 42) u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u44 Z2248 44),(R (R Z5828 u56 56) u103 103),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6692,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z300,(R Z4678 u56 56),Z300,Z300⟩,⟨(R u93 Z1490 93),Z5556,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),(R (R Z6026 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3489,(R (R Z6880 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z5250 u103 103),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5648 u56 56),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2662,Z6220,Z2662,Z2662⟩,⟨Z3762,Z7182,Z3762,Z3762⟩⟩,⟨⟨Z1002,(R Z5335 u84 84),Z1002,Z1002⟩,⟨(R Z1870 u108 108),Z5742,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2907 49),(R Z6486 u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨(R Z4273 u84 84),Z7356,(R Z4273 u84 84),(R Z4273 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4565,(R Z7701 u28 28),(R u65 Z69 65)⟩,⟨Z1358,(R Z5482 u103 103),Z1358,Z1358⟩,⟨(R u109 Z2319 109),(R (R Z5844 u42 42) u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,Z6751,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5194 u84 84),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5573 u56 56),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2522,Z6066,Z2522,Z2522⟩,⟨Z3546,Z6957,Z3546,Z3546⟩⟩,⟨⟨(R Z750 u13 13),Z5271,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1786,Z5675,Z1786,Z1786⟩,⟨(R u118 Z2762 118),Z6286,(R u118 Z2762 118),(R u118 Z2762 118)⟩,⟨Z3848,(R (R Z7227 u28 28) u88 88),Z3848,Z3848⟩⟩,⟨⟨Z1116,(R Z5377 u84 84),Z1116,Z1116⟩,⟨Z1981,(R Z5765 u103 103),Z1981,Z1981⟩,⟨Z2983,(R Z6528 u28 28),Z2983,Z2983⟩,⟨Z4314,(R Z7510 u88 88),Z4314,Z4314⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4614,(R (R Z7768 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1395,Z5500,Z1395,Z1395⟩,⟨(R u109 Z2357 109),Z5862,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3326,(R (R Z6805 u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z447 65),Z5212,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1564 29),Z5603,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2558 113),Z6114,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3617,(R Z7083 u88 88),Z3617,Z3617⟩⟩,⟨⟨Z883,(R Z5291 u103 103),Z883,Z883⟩,⟨Z1822,Z5693,Z1822,Z1822⟩,⟨(R u118 Z2783 118),(R Z6402 u88 88),(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3883,Z7251,Z3883,Z3883⟩⟩,⟨⟨Z1170,(R (R (R Z5400 u42 42) u84 84) u106 106),Z1170,Z1170⟩,⟨(R (R Z2056 u8 8) u56 56),Z5787,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3026,(R (R Z6568 u64 64) u128 128),Z3026,Z3026⟩,⟨Z4381,(R (R Z7545 u64 64) u128 128),Z4381,Z4381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4450,Z7608,(R u65 Z23 65)⟩,⟨Z1254,Z5440,Z1254,Z1254⟩,⟨Z2205,Z5816,Z2205,Z2205⟩,⟨Z3051,Z6624,Z3051,Z3051⟩⟩,⟨⟨Z247,(R (R (R Z4658 u42 42) u56 56) u106 106),Z247,Z247⟩,⟨(R u29 Z1468 29),(R (R Z5535 u42 42) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2435,Z5990,Z2435,Z2435⟩,⟨Z3452,Z6840,Z3452,Z3452⟩⟩,⟨⟨Z551,Z5234,Z551,Z551⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5636 u42 42) u106 106),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2616 113),Z6182,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3689,(R (R Z7136 u64 64) u128 128),Z3689,Z3689⟩⟩,⟨⟨(R Z983 u84 84),Z5311,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1850,(R (R Z5728 u56 56) u103 103),Z1850,Z1850⟩,⟨Z2835,(R (R Z6452 u28 28) u88 88),Z2835,Z2835⟩,⟨Z4244,(R (R Z7332 u28 28) u88 88),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4531,(R Z7661 u88 88),(R u1 Z41 1)⟩,⟨Z1337,Z5461,Z1337,Z1337⟩,⟨(R u44 (R u12 Z2260 12) 44),(R (R Z5832 u56 56) u103 103),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3105,(R (R Z6700 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z320,Z4687,Z320,Z320⟩,⟨(R u93 Z1494 93),(R Z5561 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2509 113),Z6034,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3498,(R Z6906 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5255,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1733 u42 42),(R (R Z5656 u42 42) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2671,Z6244,Z2671,Z2671⟩,⟨Z3771,(R Z7203 u88 88),Z3771,Z3771⟩⟩,⟨⟨(R Z1014 u28 28),(R Z5346 u84 84),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1924,Z5746,Z1924,Z1924⟩,⟨(R u113 Z2933 113),(R Z6494 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R (R Z4282 u84 84) u103 103),(R (R Z7376 u64 64) u128 128),(R (R Z4282 u84 84) u103 103),(R (R Z4282 u84 84) u103 103)⟩⟩⟩,⟨⟨⟨Z88,Z4583,(R (R (R Z7711 u28 28) u64 64) u128 128),Z88⟩,⟨Z1380,(R Z5487 u103 103),Z1380,Z1380⟩,⟨(R u109 Z2323 109),(R (R (R Z5848 u42 42) u56 56) u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3237,Z6756,Z3237,Z3237⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5198 u84 84),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5578,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2530 49),Z6080,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3564,Z6995,Z3564,Z3564⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5278 u42 42) u106 106),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1799,(R Z5681 u103 103),Z1799,Z1799⟩,⟨(R u118 Z2769 118),(R Z6354 u88 88),(R u118 Z2769 118),(R u118 Z2769 118)⟩,⟨Z3861,(R Z7234 u88 88),Z3861,Z3861⟩⟩,⟨⟨(R u118 Z1140 118),(R (R (R Z5383 u42 42) u84 84) u106 106),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1987,(R (R Z5769 u42 42) u106 106),Z1987,Z1987⟩,⟨(R Z2993 u106 106),Z6536,(R Z2993 u106 106),(R Z2993 u106 106)⟩,⟨Z4334,(R Z7516 u28 28),Z4334,Z4334⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4623 u42 42) u103 103) u106 106),Z7806,(R u65 Z126 65)⟩,⟨Z1406,Z5506,Z1406,Z1406⟩,⟨Z2382,Z5867,Z2382,Z2382⟩,⟨Z3337,Z6810,Z3337,Z3337⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z5216,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1568 29),Z5612,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2578 49),(R Z6124 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3632,Z7089,Z3632,Z3632⟩⟩,⟨⟨Z907,(R (R Z5295 u42 42) u106 106),Z907,Z907⟩,⟨(R u44 Z1826 44),Z5699,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2787,Z6410,Z2787,Z2787⟩,⟨Z4194,(R (R Z7282 u64 64) u128 128),Z4194,Z4194⟩⟩,⟨⟨Z1187,(R Z5406 u84 84),Z1187,Z1187⟩,⟨Z2070,(R Z5793 u103 103),Z2070,Z2070⟩,⟨Z3031,Z6580,Z3031,Z3031⟩,⟨Z4388,Z7562,Z4388,Z4388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4470,(R (R Z7631 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u93 Z1286 93),(R Z5446 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2233,(R (R (R Z5820 u42 42) u103 103) u106 106),Z2233,Z2233⟩,⟨(R u44 Z3060 44),Z6660,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4663 u42 42) u106 106),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1477 29),Z5542,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2476 80),Z6006,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3458,(R (R Z6847 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z558,Z5238,Z558,Z558⟩,⟨(R u80 Z1644 80),Z5640,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2649 u56 56),(R Z6190 u28 28),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3706,(R (R Z7151 u64 64) u128 128),Z3706,Z3706⟩⟩,⟨⟨Z988,(R Z5318 u84 84),Z988,Z988⟩,⟨Z1857,(R (R (R Z5734 u42 42) u56 56) u106 106),Z1857,Z1857⟩,⟨(R Z2839 u103 103),(R Z6460 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z4252,(R Z7339 u88 88),Z4252,Z4252⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4550,(R (R (R Z7684 u64 64) u88 88) u128 128),(R u1 Z45 1)⟩,⟨Z1347,(R (R Z5466 u42 42) u106 106),Z1347,Z1347⟩,⟨(R u45 Z2304 45),(R Z5836 u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6708 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z324 u8 8),Z4702,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u93 Z1498 93),(R Z5565 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2513 113),Z6048,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,Z6946,Z3505,Z3505⟩⟩,⟨⟨(R u14 Z689 14),(R (R Z5261 u42 42) u106 106),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R Z1737 u42 42),Z5662,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2678 u84 84),Z6254,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3799,Z7209,Z3799,Z3799⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5358 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1957,Z5750,Z1957,Z1957⟩,⟨Z2947,(R Z6502 u28 28),Z2947,Z2947⟩,⟨(R Z4294 u84 84),Z7492,(R Z4294 u84 84),(R Z4294 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4592 u103 103),Z7733,(R u1 Z92 1)⟩,⟨(R Z1384 u28 28),(R (R Z5491 u42 42) u106 106),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2328 109),(R (R Z5852 u42 42) u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3261 u128 128),(R Z6768 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z406,(R Z5203 u84 84),Z406,Z406⟩,⟨(R u93 Z1531 93),(R Z5583 u56 56),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),Z6092,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3575,(R Z7042 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5283,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1813 u103 103),(R Z5685 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u118 Z2774 118),Z6367,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3874,(R Z7240 u28 28),Z3874,Z3874⟩⟩,⟨⟨Z1153,(R (R Z5392 u84 84) u103 103),Z1153,Z1153⟩,⟨Z2001,(R (R Z5773 u42 42) u106 106),Z2001,Z2001⟩,⟨(R Z2997 u106 106),Z6548,(R Z2997 u106 106),(R Z2997 u106 106)⟩,⟨Z4346,Z7525,Z4346,Z4346⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4635 u56 56) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1410,Z5515,Z1410,Z1410⟩,⟨(R u45 Z2386 45),(R Z5871 u56 56),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3353,(R (R Z6818 u28 28) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5220,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1582 93),Z5623,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2588 49),Z6136,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3639,(R (R Z7094 u64 64) u128 128),Z3639,Z3639⟩⟩,⟨⟨(R Z931 u84 84),(R Z5299 u56 56),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1830,Z5705,Z1830,Z1830⟩,⟨(R Z2808 u56 56),Z6418,(R Z2808 u56 56),(R Z2808 u56 56)⟩,⟨Z4210,(R Z7309 u28 28),Z4210,Z4210⟩⟩,⟨⟨(R Z1196 u88 88),(R Z5411 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u72 Z2074 72),(R (R (R Z5798 u42 42) u56 56) u106 106),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3035,Z6592,Z3035,Z3035⟩,⟨Z4400,(R Z7572 u88 88),Z4400,Z4400⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4416,(R Z7584 u28 28),(R u1 Z4 1)⟩,⟨Z1202,(R Z5423 u103 103),Z1202,Z1202⟩,⟨(R u109 Z2122 109),Z5808,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3044,Z6606,Z3044,Z3044⟩⟩,⟨⟨(R u72 Z174 72),(R Z4648 u103 103),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1446,(R (R Z5525 u42 42) u106 106),Z1446,Z1446⟩,⟨(R u45 Z2398 45),Z5962,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3382,(R (R (R Z6828 u64 64) u88 88) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z518 12),(R Z5227 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1593 93),(R Z5629 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2603 113),Z6156,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3647,(R Z7119 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z941,Z5304,Z941,Z941⟩,⟨(R u44 Z1835 44),(R Z5713 u56 56),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2817,Z6436,Z2817,Z2817⟩,⟨(R (R Z4227 u42 42) u106 106),Z7318,(R (R Z4227 u42 42) u106 106),(R (R Z4227 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4498 u56 56),(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),(R u65 Z34 65)⟩,⟨Z1307,Z5451,Z1307,Z1307⟩,⟨(R Z2239 u108 108),(R Z5825 u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3093,(R (R Z6670 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4670 u42 42) u106 106),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1487 93),(R (R Z5552 u42 42) u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2495 49),Z6020,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3465,Z6860,Z3465,Z3465⟩⟩,⟨⟨(R Z563 u76 76),Z5246,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5645,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2654 u56 56),Z6210,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3756,Z7178,Z3756,Z3756⟩⟩,⟨⟨Z996,(R (R Z5332 u84 84) u103 103),Z996,Z996⟩,⟨Z1867,(R Z5739 u56 56),Z1867,Z1867⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z6478 u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩,⟨(R Z4259 u84 84),(R Z7345 u28 28),(R Z4259 u84 84),(R Z4259 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4560 u103 103),(R Z7694 u28 28),(R u65 Z66 65)⟩,⟨Z1355,Z5479,Z1355,Z1355⟩,⟨(R u109 Z2316 109),(R (R Z5841 u42 42) u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3181 u64 64),(R (R Z6747 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u72 Z334 72),Z4730,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5570 u42 42) u106 106),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2518 113),(R Z6058 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3536,Z6953,Z3536,Z3536⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5268,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1762 u106 106),(R Z5672 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6270,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3824,Z7219,Z3824,Z3824⟩⟩,⟨⟨Z1095,(R (R Z5374 u84 84) u103 103),Z1095,Z1095⟩,⟨(R u118 Z1967 118),Z5760,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2973,(R Z6520 u28 28),Z2973,Z2973⟩,⟨(R Z4308 u84 84),(R Z7502 u88 88),(R Z4308 u84 84),(R Z4308 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4599,(R (R Z7747 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1392,Z5496,Z1392,Z1392⟩,⟨(R u45 Z2337 45),(R Z5858 u56 56),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3320,(R Z6794 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z434 65),Z5208,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1555 29),Z5593,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6102,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3614,(R Z7057 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5288 u56 56) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1819,(R (R Z5690 u42 42) u106 106),Z1819,Z1819⟩,⟨(R u118 Z2780 118),Z6394,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3880,(R (R (R Z7247 u28 28) u64 64) u128 128),Z3880,Z3880⟩⟩,⟨⟨Z1161,(R (R (R Z5397 u42 42) u84 84) u106 106),Z1161,Z1161⟩,⟨Z2041,(R Z5779 u56 56),Z2041,Z2041⟩,⟨Z3009,Z6562,Z3009,Z3009⟩,⟨Z4366,Z7536,Z4366,Z4366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4443 u42 42) u106 106),Z7591,(R u65 Z20 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5437,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u44 Z2197 44),(R Z5813 u56 56),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3048,Z6618,Z3048,Z3048⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4654 u42 42) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5529,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2420 109),(R Z5984 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3433,(R Z6835 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z525,(R Z5231 u56 56),Z525,Z525⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5633 u42 42) u106 106),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2613 113),Z6170,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3675,Z7128,Z3675,Z3675⟩⟩,⟨⟨Z962,(R Z5308 u56 56),Z962,Z962⟩,⟨Z1845,Z5723,Z1845,Z1845⟩,⟨Z2828,(R (R Z6446 u64 64) u128 128),Z2828,Z2828⟩,⟨Z4232,Z7324,Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4526 u42 42) u106 106),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u1 Z38 1)⟩,⟨(R Z1333 u28 28),Z5458,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z5829 u103 103),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R Z3102 u108 108),Z6694,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z314,(R Z4679 u56 56),Z314,Z314⟩,⟨(R u93 Z1491 93),Z5558,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2506 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3491,Z6887,Z3491,Z3491⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z5251 u42 42) u106 106),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5649 u56 56),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2665,(R (R Z6232 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3763,Z7185,Z3763,Z3763⟩⟩,⟨⟨Z1005,(R (R Z5336 u56 56) u84 84),Z1005,Z1005⟩,⟨(R u45 Z1873 45),(R Z5743 u56 56),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2908 49),(R Z6488 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨(R Z4274 u84 84),Z7362,(R Z4274 u84 84),(R Z4274 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4566,(R (R (R Z7704 u28 28) u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1359,(R Z5483 u103 103),Z1359,Z1359⟩,⟨(R u109 Z2320 109),(R (R Z5845 u42 42) u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3233 u64 64),(R Z6752 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u72 Z383 72),(R Z5195 u84 84),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1507 29),Z5574,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2524 49),Z6068,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3547,(R (R Z6971 u28 28) u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u80 Z755 80),Z5272,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1787,Z5678,Z1787,Z1787⟩,⟨(R u118 Z2763 118),(R (R Z6290 u64 64) u128 128),(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z3854,(R Z7229 u88 88),Z3854,Z3854⟩⟩,⟨⟨(R Z1119 u54 54),(R (R Z5378 u56 56) u84 84),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1983,(R Z5766 u103 103),Z1983,Z1983⟩,⟨Z2985,(R (R (R Z6530 u28 28) u64 64) u128 128),Z2985,Z2985⟩,⟨Z4318,(R (R (R Z7511 u64 64) u88 88) u128 128),Z4318,Z4318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4618,Z7770,(R u65 Z117 65)⟩,⟨Z1396,Z5501,Z1396,Z1396⟩,⟨(R u109 Z2358 109),(R Z5863 u56 56),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3327,(R Z6806 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z459,Z5213,Z459,Z459⟩,⟨(R u29 Z1565 29),Z5607,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2575,Z6118,Z2575,Z2575⟩,⟨Z3618,(R Z7084 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z894,(R (R Z5292 u42 42) u106 106),Z894,Z894⟩,⟨(R u44 Z1823 44),Z5695,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u118 Z2784 118),(R Z6404 u88 88),(R u118 Z2784 118),(R u118 Z2784 118)⟩,⟨Z3885,Z7257,Z3885,Z3885⟩⟩,⟨⟨Z1171,(R (R (R Z5401 u42 42) u84 84) u106 106),Z1171,Z1171⟩,⟨Z2067,Z5788,Z2067,Z2067⟩,⟨Z3028,Z6570,Z3028,Z3028⟩,⟨Z4382,Z7553,Z4382,Z4382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4454 u56 56),(R (R Z7611 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u29 Z1255 29),Z5441,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,(R (R (R Z5817 u42 42) u103 103) u106 106),Z2209,Z2209⟩,⟨Z3052,(R (R Z6626 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u14 Z255 14),(R (R (R Z4659 u42 42) u56 56) u106 106),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1469 29),Z5537,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 Z2440 44),Z5992,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3454,Z6842,Z3454,Z3454⟩⟩,⟨⟨Z555,Z5235,Z555,Z555⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5637 u42 42) u106 106),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2617 113),Z6184,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3690,Z7137,Z3690,Z3690⟩⟩,⟨⟨(R Z984 u84 84),Z5312,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1851,(R Z5729 u103 103),Z1851,Z1851⟩,⟨(R Z2836 u103 103),(R Z6454 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z4246,(R Z7334 u88 88),Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4538 u56 56),(R Z7663 u88 88),(R u1 Z42 1)⟩,⟨Z1344,Z5462,Z1344,Z1344⟩,⟨(R u44 (R u12 Z2261 12) 44),(R (R Z5833 u56 56) u103 103),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6702,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z321 u8 8),Z4688,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1495 93),(R (R Z5562 u56 56) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),Z6036,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3500,Z6907,Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5257,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1734 u42 42),Z5657,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2675,(R Z6246 u88 88),Z2675,Z2675⟩,⟨Z3793,(R Z7204 u28 28),Z3793,Z3793⟩⟩,⟨⟨Z1042,(R Z5347 u84 84),Z1042,Z1042⟩,⟨Z1937,(R Z5747 u56 56),Z1937,Z1937⟩,⟨(R u113 Z2934 113),(R Z6496 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨(R (R Z4284 u84 84) u103 103),(R Z7489 u88 88),(R (R Z4284 u84 84) u103 103),(R (R Z4284 u84 84) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4584,(R (R (R Z7722 u28 28) u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R Z1381 u28 28),(R (R Z5488 u42 42) u106 106),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2324 109),(R (R (R Z5849 u42 42) u56 56) u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3258 u128 128),Z6758,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z5199 u84 84),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1527 93),Z5579,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2531 49),Z6086,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3566,Z7010,Z3566,Z3566⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5279,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1800,(R Z5682 u103 103),Z1800,Z1800⟩,⟨(R u118 Z2771 118),(R Z6358 u28 28),(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3866,(R (R (R Z7237 u64 64) u88 88) u128 128),Z3866,Z3866⟩⟩,⟨⟨(R Z1142 u88 88),(R Z5385 u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1993,(R (R (R Z5770 u42 42) u56 56) u106 106),Z1993,Z1993⟩,⟨Z2994,Z6538,Z2994,Z2994⟩,⟨Z4336,(R Z7518 u28 28),Z4336,Z4336⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4624 u42 42) u103 103) u106 106),(R (R Z7807 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1407,Z5507,Z1407,Z1407⟩,⟨(R u45 Z2383 45),Z5868,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,Z6812,Z3339,Z3339⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5217,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1569 29),(R Z5617 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2579 49),(R Z6126 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3633,Z7091,Z3633,Z3633⟩⟩,⟨⟨Z926,(R (R Z5296 u42 42) u106 106),Z926,Z926⟩,⟨(R u44 Z1827 44),Z5701,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2802,Z6412,Z2802,Z2802⟩,⟨Z4198,(R (R Z7291 u64 64) u128 128),Z4198,Z4198⟩⟩,⟨⟨Z1192,(R (R Z5408 u56 56) u84 84),Z1192,Z1192⟩,⟨(R u72 Z2071 72),(R Z5795 u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3032,Z6586,Z3032,Z3032⟩,⟨(R Z4392 u103 103),(R (R Z7565 u64 64) u128 128),(R Z4392 u103 103),(R Z4392 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4478,(R (R Z7633 u28 28) u88 88),(R u65 Z28 65)⟩,⟨(R u93 Z1287 93),(R (R Z5447 u42 42) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2235,(R (R (R Z5821 u42 42) u103 103) u106 106),Z2235,Z2235⟩,⟨(R u44 Z3066 44),Z6662,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4664 u42 42) u106 106),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5543 u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6008,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3460,Z6848,Z3460,Z3460⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5240 u42 42) u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5641,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2650 u56 56),Z6194,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3733,(R (R Z7169 u64 64) u128 128),Z3733,Z3733⟩⟩,⟨⟨Z990,(R (R Z5319 u84 84) u103 103),Z990,Z990⟩,⟨Z1860,(R (R Z5735 u42 42) u106 106),Z1860,Z1860⟩,⟨(R u118 Z2867 118),(R Z6462 u88 88),(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨(R Z4254 u84 84),(R Z7341 u88 88),(R Z4254 u84 84),(R Z4254 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4555,(R (R (R Z7686 u64 64) u88 88) u128 128),(R u65 Z62 65)⟩,⟨Z1348,Z5467,Z1348,Z1348⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5837 u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6710 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4714 u56 56),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1499 93),(R (R Z5566 u42 42) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2514 113),Z6050,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,(R Z6947 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5262,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1751,(R Z5664 u103 103),Z1751,Z1751⟩,⟨(R Z2679 u84 84),Z6258,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3800,(R (R Z7214 u64 64) u128 128),Z3800,Z3800⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5361 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u118 Z1960 118),Z5751,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2959,(R Z6504 u28 28),Z2959,Z2959⟩,⟨(R (R Z4300 u56 56) u84 84),Z7495,(R (R Z4300 u56 56) u84 84),(R (R Z4300 u56 56) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4593 u42 42) u106 106),Z7735,(R u1 Z99 1)⟩,⟨(R Z1385 u28 28),(R (R Z5492 u42 42) u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2329,(R Z5853 u56 56),Z2329,Z2329⟩,⟨Z3263,Z6769,Z3263,Z3263⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5204 u56 56) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1533 93),Z5585,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2551 113),Z6094,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3589,(R (R Z7052 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5284,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1814 u103 103),(R Z5686 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u118 Z2775 118),Z6368,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3875,(R Z7242 u28 28),Z3875,Z3875⟩⟩,⟨⟨Z1154,(R (R (R Z5393 u56 56) u84 84) u103 103),Z1154,Z1154⟩,⟨Z2030,Z5774,Z2030,Z2030⟩,⟨(R Z2998 u106 106),Z6554,(R Z2998 u106 106),(R Z2998 u106 106)⟩,⟨Z4348,Z7527,Z4348,Z4348⟩⟩⟩,⟨⟨⟨Z139,(R Z4637 u103 103),Z139,Z139⟩,⟨Z1411,Z5516,Z1411,Z1411⟩,⟨(R u45 Z2394 45),Z5872,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3357,(R Z6819 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z5221,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1583 93),Z5624,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2589 49),Z6138,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3641,Z7099,Z3641,Z3641⟩⟩,⟨⟨(R Z932 u84 84),Z5300,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1831,Z5706,Z1831,Z1831⟩,⟨(R Z2810 u56 56),Z6420,(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z4215,Z7310,Z4215,Z4215⟩⟩,⟨⟨(R Z1197 u88 88),(R (R Z5412 u56 56) u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u72 Z2075 72),(R (R Z5799 u42 42) u106 106),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z3037,Z6594,Z3037,Z3037⟩,⟨Z4402,(R (R (R Z7577 u64 64) u88 88) u128 128),Z4402,Z4402⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4426,(R (R (R Z7587 u28 28) u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1203,Z5425,Z1203,Z1203⟩,⟨(R u109 Z2128 109),Z5810,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3045,Z6608,Z3045,Z3045⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4650 u42 42) u106 106),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1452,Z5526,Z1452,Z1452⟩,⟨(R u109 Z2409 109),Z5974,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3384,(R Z6829 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z5228 u42 42) u106 106),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1594 93),(R Z5630 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2604 113),Z6158,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3649,(R Z7120 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z957,Z5305,Z957,Z957⟩,⟨(R u44 Z1836 44),(R (R Z5718 u42 42) u106 106),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2818,Z6438,Z2818,Z2818⟩,⟨(R (R Z4228 u42 42) u106 106),(R Z7320 u88 88),(R (R Z4228 u42 42) u106 106),(R (R Z4228 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨Z35,Z4502,(R Z7643 u88 88),Z35⟩,⟨Z1327,Z5452,Z1327,Z1327⟩,⟨(R Z2240 u108 108),(R Z5826 u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z6672 u64 64) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z292,(R (R Z4671 u42 42) u106 106),Z292,Z292⟩,⟨(R u93 Z1488 93),Z5554,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2497 49),Z6022,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3467,(R (R Z6862 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z564,Z5248,Z564,Z564⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5646,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2659,Z6212,Z2659,Z2659⟩,⟨Z3758,Z7179,Z3758,Z3758⟩⟩,⟨⟨Z999,(R (R (R Z5333 u42 42) u84 84) u106 106),Z999,Z999⟩,⟨(R Z1868 u108 108),Z5740,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2893,(R Z6480 u88 88),Z2893,Z2893⟩,⟨(R Z4262 u84 84),(R (R (R Z7352 u28 28) u64 64) u128 128),(R Z4262 u84 84),(R Z4262 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4563 u42 42) u106 106),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1356,Z5480,Z1356,Z1356⟩,⟨(R u109 Z2317 109),(R (R Z5842 u42 42) u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3182 u54 54) u64 64),Z6748,(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩,⟨⟨(R Z352 u103 103),Z4732,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1504 29),(R (R Z5571 u42 42) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2519 113),(R Z6060 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3542,Z6955,Z3542,Z3542⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5269 u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1763 u106 106),(R (R Z5673 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6278,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,⟨Z3830,Z7221,Z3830,Z3830⟩⟩,⟨⟨Z1096,(R (R (R Z5375 u42 42) u84 84) u106 106),Z1096,Z1096⟩,⟨(R u118 Z1969 118),(R (R (R Z5761 u42 42) u103 103) u106 106),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2976,(R Z6522 u28 28),Z2976,Z2976⟩,⟨(R Z4310 u84 84),(R Z7503 u88 88),(R Z4310 u84 84),(R Z4310 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4606 u56 56),Z7757,(R u1 Z104 1)⟩,⟨Z1393,Z5497,Z1393,Z1393⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5859 u56 56),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3321,(R Z6795 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z441 65),Z5209,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1556 29),(R (R Z5601 u42 42) u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2556 113),Z6106,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3615,Z7064,Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5289 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u44 Z1820 44),(R (R Z5691 u42 42) u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u118 Z2781 118),(R (R Z6398 u64 64) u128 128),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3881,Z7248,Z3881,Z3881⟩⟩,⟨⟨Z1165,(R (R (R Z5398 u42 42) u84 84) u106 106),Z1165,Z1165⟩,⟨(R (R Z2053 u8 8) u56 56),Z5780,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3018,Z6564,Z3018,Z3018⟩,⟨Z4368,Z7537,Z4368,Z4368⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4444 u42 42) u106 106),Z7597,(R u65 Z21 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5438,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 Z2198 44),Z5814,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3049,Z6620,Z3049,Z3049⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4655 u42 42) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5531,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2421 109),(R Z5986 u28 28),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3434,(R (R (R Z6838 u28 28) u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z531,Z5232,Z531,Z531⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5634 u42 42) u56 56) u106 106),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2614 113),Z6171,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3680,Z7129,Z3680,Z3680⟩⟩,⟨⟨Z979,(R Z5309 u56 56),Z979,Z979⟩,⟨Z1847,(R (R (R Z5725 u42 42) u103 103) u106 106),Z1847,Z1847⟩,⟨Z2831,(R (R Z6448 u64 64) u128 128),Z2831,Z2831⟩,⟨(R Z4238 u56 56),Z7328,(R Z4238 u56 56),(R Z4238 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4527 u42 42) u106 106),(R Z7652 u88 88),(R u1 Z39 1)⟩,⟨Z1335,Z5459,Z1335,Z1335⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z5830 u103 103),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6696,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z315,Z4682,Z315,Z315⟩,⟨(R u93 Z1492 93),(R (R (R Z5559 u42 42) u103 103) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),Z6030,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3495,Z6901,Z3495,Z3495⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z5252,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5652,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2666,Z6238,Z2666,Z2666⟩,⟨Z3764,(R (R Z7187 u64 64) u128 128),Z3764,Z3764⟩⟩,⟨⟨Z1008,(R Z5343 u84 84),Z1008,Z1008⟩,⟨(R u109 Z1906 109),Z5744,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2921 113),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨(R Z4278 u84 84),(R (R Z7369 u64 64) u128 128),(R Z4278 u84 84),(R Z4278 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4568,(R Z7706 u28 28),(R u65 Z71 65)⟩,⟨Z1360,(R Z5485 u103 103),Z1360,Z1360⟩,⟨(R u109 Z2321 109),(R (R Z5846 u42 42) u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3234 u64 64),Z6754,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5196 u84 84),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5575,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2525 49),Z6070,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3550,(R (R (R Z6991 u28 28) u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u80 Z757 80),Z5276,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1788,Z5679,Z1788,Z1788⟩,⟨(R u118 Z2764 118),(R (R Z6292 u64 64) u128 128),(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z3855,(R Z7230 u88 88),Z3855,Z3855⟩⟩,⟨⟨(R Z1120 u54 54),(R Z5379 u84 84),(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨Z1984,(R Z5767 u103 103),Z1984,Z1984⟩,⟨Z2987,(R (R (R Z6532 u28 28) u64 64) u128 128),Z2987,Z2987⟩,⟨Z4322,(R Z7512 u28 28),Z4322,Z4322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4620,(R (R Z7775 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1401,Z5502,Z1401,Z1401⟩,⟨(R u109 Z2363 109),(R Z5864 u56 56),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3328,(R Z6807 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z5214 u103 103),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1566 29),Z5608,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2576 49),Z6120,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3619,Z7085,Z3619,Z3619⟩⟩,⟨⟨Z904,(R (R Z5293 u42 42) u106 106),Z904,Z904⟩,⟨Z1824,Z5697,Z1824,Z1824⟩,⟨(R u118 Z2785 118),(R Z6406 u28 28),(R u118 Z2785 118),(R u118 Z2785 118)⟩,⟨Z3886,Z7259,Z3886,Z3886⟩⟩,⟨⟨Z1172,(R Z5403 u84 84),Z1172,Z1172⟩,⟨Z2068,(R (R (R Z5789 u42 42) u103 103) u106 106),Z2068,Z2068⟩,⟨Z3029,Z6572,Z3029,Z3029⟩,⟨Z4383,Z7555,Z4383,Z4383⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4458,(R (R Z7622 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1278,Z5442,Z1278,Z1278⟩,⟨Z2229,(R (R (R Z5818 u42 42) u103 103) u106 106),Z2229,Z2229⟩,⟨Z3054,(R (R Z6628 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R u14 Z256 14),(R (R (R Z4660 u42 42) u56 56) u106 106),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 Z1473 29),(R Z5538 u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5996,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3455,Z6845,Z3455,Z3455⟩⟩,⟨⟨Z556,Z5236,Z556,Z556⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5638,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2626,(R Z6186 u88 88),Z2626,Z2626⟩,⟨Z3691,Z7146,Z3691,Z3691⟩⟩,⟨⟨(R Z985 u84 84),(R Z5313 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1854,(R (R Z5732 u42 42) u106 106),Z1854,Z1854⟩,⟨(R Z2837 u103 103),(R Z6456 u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z4248,(R Z7335 u88 88),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4542,(R (R (R Z7666 u64 64) u88 88) u128 128),(R u1 Z43 1)⟩,⟨Z1345,Z5464,Z1345,Z1345⟩,⟨(R u44 (R u12 Z2262 12) 44),(R (R Z5834 u56 56) u103 103),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6704,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z322 u8 8),Z4690,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1496 93),(R Z5563 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),Z6038,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3501,Z6918,Z3501,Z3501⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5258,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1735,Z5658,Z1735,Z1735⟩,⟨(R Z2676 u84 84),(R Z6248 u88 88),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3794,Z7205,Z3794,Z3794⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5356 u42 42) u84 84) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1948 u54 54),(R Z5748 u56 56),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2942,(R Z6498 u28 28),Z2942,Z2942⟩,⟨(R (R (R Z4286 u42 42) u84 84) u106 106),(R Z7490 u28 28),(R (R (R Z4286 u42 42) u84 84) u106 106),(R (R (R Z4286 u42 42) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4588,(R (R (R Z7729 u28 28) u64 64) u128 128),(R u1 Z90 1)⟩,⟨(R Z1382 u28 28),(R (R Z5489 u42 42) u106 106),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2325 109),(R (R Z5850 u42 42) u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3259 u128 128),(R (R Z6763 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R (R Z5201 u42 42) u84 84) u106 106),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1528 93),Z5580,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2532 49),Z6088,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3572,Z7037,Z3572,Z3572⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5280,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1811,(R (R Z5683 u56 56) u103 103),Z1811,Z1811⟩,⟨(R u118 Z2772 118),Z6362,(R u118 Z2772 118),(R u118 Z2772 118)⟩,⟨Z3868,(R Z7238 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z1148,(R Z5388 u84 84),Z1148,Z1148⟩,⟨Z1996,(R (R Z5771 u42 42) u106 106),Z1996,Z1996⟩,⟨(R Z2995 u106 106),Z6540,(R Z2995 u106 106),(R Z2995 u106 106)⟩,⟨(R Z4340 u103 103),(R (R (R Z7521 u28 28) u64 64) u128 128),(R Z4340 u103 103),(R Z4340 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4626 u103 103),(R (R Z7814 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1408,Z5512,Z1408,Z1408⟩,⟨(R u45 Z2384 45),(R Z5869 u56 56),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3351,Z6814,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z5218 u56 56),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1580 93),(R (R Z5618 u42 42) u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2586 49),Z6130,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3635,Z7092,Z3635,Z3635⟩⟩,⟨⟨Z927,(R (R Z5297 u42 42) u106 106),Z927,Z927⟩,⟨Z1828,(R Z5702 u56 56),Z1828,Z1828⟩,⟨Z2803,Z6414,Z2803,Z2803⟩,⟨Z4199,Z7307,Z4199,Z4199⟩⟩,⟨⟨Z1193,(R Z5409 u84 84),Z1193,Z1193⟩,⟨(R u72 Z2072 72),(R (R Z5796 u42 42) u106 106),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z3033,Z6588,Z3033,Z3033⟩,⟨(R (R Z4395 u42 42) u106 106),(R (R Z7567 u28 28) u88 88),(R (R Z4395 u42 42) u106 106),(R (R Z4395 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4486 u42 42) u106 106),(R (R Z7635 u28 28) u88 88),(R u65 Z30 65)⟩,⟨(R u93 Z1292 93),Z5448,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2236 u108 108),(R (R (R Z5822 u42 42) u103 103) u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3080,Z6664,Z3080,Z3080⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4666 u42 42) u106 106),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1484 93),(R (R Z5544 u42 42) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2490 49),Z6014,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3462,Z6850,Z3462,Z3462⟩⟩,⟨⟨(R Z560 u76 76),Z5241,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1659,Z5642,Z1659,Z1659⟩,⟨(R Z2651 u56 56),Z6198,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3735,Z7175,Z3735,Z3735⟩⟩,⟨⟨Z992,(R (R (R Z5320 u42 42) u84 84) u106 106),Z992,Z992⟩,⟨Z1863,(R (R Z5736 u42 42) u106 106),Z1863,Z1863⟩,⟨(R u118 Z2869 118),(R Z6464 u88 88),(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨(R Z4256 u84 84),(R (R (R Z7342 u64 64) u88 88) u128 128),(R Z4256 u84 84),(R Z4256 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4556,(R (R (R Z7687 u64 64) u88 88) u128 128),(R u65 Z63 65)⟩,⟨Z1349,(R Z5473 u103 103),Z1349,Z1349⟩,⟨(R u109 Z2313 109),(R (R Z5838 u42 42) u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6712 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4716 u56 56),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1500,(R (R Z5567 u42 42) u106 106),Z1500,Z1500⟩,⟨(R u113 Z2515 113),Z6052,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3512,(R Z6948 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5263,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R Z1759 u106 106),(R (R Z5665 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2680 u84 84),Z6260,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3818,(R Z7215 u88 88),Z3818,Z3818⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5362 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u118 Z1962 118),Z5752,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2964,(R Z6510 u28 28),Z2964,Z2964⟩,⟨(R Z4302 u84 84),Z7497,(R Z4302 u84 84),(R Z4302 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4594 u42 42) u106 106),(R (R Z7740 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1388,(R (R Z5493 u42 42) u106 106),Z1388,Z1388⟩,⟨(R u45 Z2331 45),Z5854,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3317,Z6770,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z414 1),(R Z5205 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1535 93),Z5586,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2552 113),Z6096,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3591,Z7054,Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5285 u42 42) u103 103) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1815,(R (R Z5687 u42 42) u106 106),Z1815,Z1815⟩,⟨(R u118 Z2776 118),Z6378,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3876,(R Z7244 u28 28),Z3876,Z3876⟩⟩,⟨⟨Z1155,(R (R Z5394 u84 84) u103 103),Z1155,Z1155⟩,⟨Z2031,(R Z5775 u56 56),Z2031,Z2031⟩,⟨Z2999,Z6556,Z2999,Z2999⟩,⟨(R Z4354 u56 56),Z7529,(R Z4354 u56 56),(R Z4354 u56 56)⟩⟩⟩,⟨⟨⟨Z141,(R Z4640 u103 103),Z141,Z141⟩,⟨Z1412,(R Z5517 u56 56),Z1412,Z1412⟩,⟨(R u45 Z2395 45),Z5915,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3359,(R Z6821 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z5223,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1590 93),(R (R (R Z5625 u42 42) u103 103) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2590 49),Z6140,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3642,(R (R Z7106 u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨(R Z933 u84 84),Z5301,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u44 Z1832 44),Z5707,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2811 u56 56),Z6426,(R Z2811 u56 56),(R Z2811 u56 56)⟩,⟨Z4216,Z7311,Z4216,Z4216⟩⟩,⟨⟨(R Z1198 u88 88),(R (R Z5414 u56 56) u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u72 Z2076 72),(R (R Z5800 u42 42) u106 106),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z3038,Z6596,Z3038,Z3038⟩,⟨(R Z4406 u56 56),(R Z7578 u28 28),(R Z4406 u56 56),(R Z4406 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4431,Z7588,(R u1 Z18 1)⟩,⟨Z1206,Z5426,Z1206,Z1206⟩,⟨(R Z2133 u106 106),(R Z5811 u56 56),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3046,Z6614,Z3046,Z3046⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4651 u42 42) u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5527,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2411 109),Z5978,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3385,(R Z6831 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z522 12),Z5229,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1595 93),(R Z5631 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2605 113),Z6162,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3651,(R Z7124 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z959,Z5306,Z959,Z959⟩,⟨Z1837,Z5720,Z1837,Z1837⟩,⟨Z2820,Z6442,Z2820,Z2820⟩,⟨Z4230,(R Z7321 u28 28),Z4230,Z4230⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4506,(R Z7644 u88 88),(R u1 Z36 1)⟩,⟨(R Z1328 u28 28),Z5453,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2241,(R Z5827 u103 103),Z2241,Z2241⟩,⟨(R Z3100 u128 128),Z6690,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4672 u42 42) u106 106),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1489 93),(R Z5555 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2498 49),Z6024,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3488,(R (R Z6873 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u12 Z567 12),Z5249,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5647 u56 56),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2660,Z6218,Z2660,Z2660⟩,⟨Z3759,Z7180,Z3759,Z3759⟩⟩,⟨⟨Z1001,(R Z5334 u84 84),Z1001,Z1001⟩,⟨(R Z1869 u108 108),Z5741,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2895 49),(R Z6484 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨(R Z4266 u84 84),Z7354,(R Z4266 u84 84),(R Z4266 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4564 u42 42) u106 106),(R Z7697 u28 28),(R u65 Z68 65)⟩,⟨Z1357,(R (R (R Z5481 u42 42) u103 103) u106 106),Z1357,Z1357⟩,⟨(R u109 Z2318 109),(R (R (R Z5843 u42 42) u56 56) u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3207 u128 128),Z6750,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u72 Z380 72),(R Z5193 u84 84),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1505 29),Z5572,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2521 113),Z6062,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3545,Z6956,Z3545,Z3545⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5270 u42 42) u106 106),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1765,Z5674,Z1765,Z1765⟩,⟨(R u113 Z2719 113),Z6282,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3843,(R (R Z7226 u64 64) u128 128),Z3843,Z3843⟩⟩,⟨⟨Z1107,(R Z5376 u84 84),Z1107,Z1107⟩,⟨Z1972,(R Z5762 u103 103),Z1972,Z1972⟩,⟨Z2979,(R Z6526 u28 28),Z2979,Z2979⟩,⟨(R Z4312 u84 84),(R Z7506 u88 88),(R Z4312 u84 84),(R Z4312 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4607 u56 56),(R (R Z7758 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1394,Z5498,Z1394,Z1394⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5860,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3323,Z6796,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z446 65),Z5211,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1557 29),Z5602,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2557 113),Z6108,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3616,Z7082,Z3616,Z3616⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5290 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1821,(R (R Z5692 u42 42) u106 106),Z1821,Z1821⟩,⟨(R u118 Z2782 118),(R (R Z6400 u64 64) u128 128),(R u118 Z2782 118),(R u118 Z2782 118)⟩,⟨Z3882,Z7249,Z3882,Z3882⟩⟩,⟨⟨Z1167,(R (R (R (R Z5399 u42 42) u56 56) u84 84) u106 106),Z1167,Z1167⟩,⟨(R (R Z2055 u8 8) u56 56),Z5782,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3023,(R (R Z6566 u64 64) u128 128),Z3023,Z3023⟩,⟨Z4370,(R (R Z7538 u64 64) u128 128),Z4370,Z4370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4446,Z7606,(R u65 Z22 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5439 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u44 Z2199 44),Z5815,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3050,Z6622,Z3050,Z3050⟩⟩,⟨⟨Z244,(R (R Z4656 u42 42) u106 106),Z244,Z244⟩,⟨(R (R Z1465 u76 76) u84 84),Z5533,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2424 109),(R Z5988 u28 28),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3451,Z6839,Z3451,Z3451⟩⟩,⟨⟨Z550,Z5233,Z550,Z550⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5635 u42 42) u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2615 113),Z6178,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3684,Z7131,Z3684,Z3684⟩⟩,⟨⟨Z980,Z5310,Z980,Z980⟩,⟨Z1848,(R Z5726 u103 103),Z1848,Z1848⟩,⟨(R Z2834 u103 103),(R (R Z6450 u28 28) u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨(R Z4239 u56 56),Z7330,(R Z4239 u56 56),(R Z4239 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4528 u42 42) u106 106),(R (R (R Z7659 u64 64) u88 88) u128 128),(R u1 Z40 1)⟩,⟨Z1336,(R Z5460 u56 56),Z1336,Z1336⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z5831 u103 103),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z6698 u64 64) u128 128),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z318,Z4686,Z318,Z318⟩,⟨(R u93 Z1493 93),(R Z5560 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),Z6032,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3496,Z6903,Z3496,Z3496⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5253,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1712,Z5654,Z1712,Z1712⟩,⟨Z2668,Z6242,Z2668,Z2668⟩,⟨Z3765,Z7202,Z3765,Z3765⟩⟩,⟨⟨(R Z1010 u28 28),(R (R (R Z5345 u42 42) u84 84) u106 106),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R Z1920 u103 103),Z5745,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2927 113),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨(R Z4280 u84 84),Z7371,(R Z4280 u84 84),(R Z4280 u84 84)⟩⟩⟩,⟨⟨⟨Z87,(R Z4575 u56 56),(R Z7710 u28 28),Z87⟩,⟨Z1376,(R Z5486 u103 103),Z1376,Z1376⟩,⟨(R u109 Z2322 109),(R (R (R Z5847 u42 42) u56 56) u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3235 u64 64),Z6755,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5197 u84 84),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1509 29),(R Z5577 u56 56),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2526 49),Z6078,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3559,Z6993,Z3559,Z3559⟩⟩,⟨⟨Z776,(R Z5277 u103 103),Z776,Z776⟩,⟨Z1789,(R (R (R Z5680 u42 42) u103 103) u106 106),Z1789,Z1789⟩,⟨(R u118 Z2768 118),Z6350,(R u118 Z2768 118),(R u118 Z2768 118)⟩,⟨Z3857,(R Z7232 u88 88),Z3857,Z3857⟩⟩,⟨⟨(R u118 Z1128 118),(R Z5381 u84 84),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1986,(R (R Z5768 u42 42) u106 106),Z1986,Z1986⟩,⟨Z2990,Z6534,Z2990,Z2990⟩,⟨Z4326,(R Z7513 u28 28),Z4326,Z4326⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4622 u42 42) u103 103) u106 106),(R (R Z7786 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1404,(R Z5505 u56 56),Z1404,Z1404⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z5865 u56 56),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3335,Z6808,Z3335,Z3335⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R (R Z5215 u42 42) u106 106),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1567 29),(R (R Z5610 u42 42) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2577 49),(R Z6122 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3620,Z7086,Z3620,Z3620⟩⟩,⟨⟨Z906,(R (R (R Z5294 u42 42) u56 56) u106 106),Z906,Z906⟩,⟨Z1825,(R Z5698 u56 56),Z1825,Z1825⟩,⟨(R u118 Z2786 118),(R Z6408 u28 28),(R u118 Z2786 118),(R u118 Z2786 118)⟩,⟨(R Z4190 u84 84),Z7266,(R Z4190 u84 84),(R Z4190 u84 84)⟩⟩,⟨⟨Z1173,(R (R Z5404 u56 56) u84 84),Z1173,Z1173⟩,⟨(R u72 Z2069 72),(R (R Z5792 u56 56) u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3030,Z6578,Z3030,Z3030⟩,⟨Z4386,(R (R Z7556 u64 64) u128 128),Z4386,Z4386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4462,(R (R Z7629 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u93 Z1281 93),Z5443,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2232,(R (R (R (R Z5819 u42 42) u56 56) u103 103) u106 106),Z2232,Z2232⟩,⟨(R u44 Z3055 44),Z6658,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4662 u42 42) u106 106),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1474 29),Z5540,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u80 Z2470 80),Z5998,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3456,Z6846,Z3456,Z3456⟩⟩,⟨⟨Z557,Z5237,Z557,Z557⟩,⟨(R u80 Z1638 80),(R Z5639 u56 56),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2628,(R Z6188 u88 88),Z2628,Z2628⟩,⟨Z3694,Z7148,Z3694,Z3694⟩⟩,⟨⟨(R Z986 u84 84),(R Z5317 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1856,(R (R Z5733 u42 42) u106 106),Z1856,Z1856⟩,⟨(R Z2838 u103 103),(R Z6458 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z4250,(R Z7337 u88 88),Z4250,Z4250⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4546,(R (R (R Z7677 u64 64) u88 88) u128 128),(R u1 Z44 1)⟩,⟨Z1346,(R Z5465 u103 103),Z1346,Z1346⟩,⟨(R u45 Z2297 45),(R Z5835 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6706 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z323 u8 8),Z4692,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1497 93),(R Z5564 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),Z6046,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3503,(R Z6921 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u14 Z688 14),Z5259,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R Z1736 u42 42),Z5660,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2677 u84 84),(R Z6250 u28 28),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3795,Z7206,Z3795,Z3795⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5357 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u118 Z1956 118),(R Z5749 u56 56),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2946,(R Z6500 u28 28),Z2946,Z2946⟩,⟨(R (R (R Z4288 u42 42) u84 84) u106 106),Z7491,(R (R (R Z4288 u42 42) u84 84) u106 106),(R (R (R Z4288 u42 42) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4590 u103 103),(R (R (R Z7731 u28 28) u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R Z1383 u28 28),(R (R (R Z5490 u42 42) u56 56) u106 106),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2326 109),(R (R Z5851 u42 42) u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3260 u128 128),Z6766,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5202 u84 84),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1530 93),(R Z5581 u56 56),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6090,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3574,(R Z7041 u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z5282,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1812 u103 103),(R Z5684 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u118 Z2773 118),Z6366,(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z3873,(R Z7239 u28 28),Z3873,Z3873⟩⟩,⟨⟨Z1149,(R (R (R (R Z5390 u42 42) u84 84) u103 103) u106 106),Z1149,Z1149⟩,⟨Z1999,(R (R Z5772 u42 42) u106 106),Z1999,Z1999⟩,⟨(R Z2996 u106 106),Z6546,(R Z2996 u106 106),(R Z2996 u106 106)⟩,⟨(R (R Z4342 u42 42) u106 106),Z7522,(R (R Z4342 u42 42) u106 106),(R (R Z4342 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4628 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1409,(R (R Z5514 u42 42) u106 106),Z1409,Z1409⟩,⟨(R u45 Z2385 45),(R Z5870 u56 56),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3352,(R (R Z6817 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z5219,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1581 93),Z5620,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2587 49),Z6134,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3637,Z7093,Z3637,Z3637⟩⟩,⟨⟨(R Z930 u84 84),Z5298,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u44 Z1829 44),(R Z5703 u56 56),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2807,Z6416,Z2807,Z2807⟩,⟨Z4206,(R Z7308 u88 88),Z4206,Z4206⟩⟩,⟨⟨(R Z1195 u88 88),(R Z5410 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2073,(R (R Z5797 u42 42) u106 106),Z2073,Z2073⟩,⟨Z3034,Z6590,Z3034,Z3034⟩,⟨Z4398,(R Z7570 u88 88),Z4398,Z4398⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4487 u42 42) u106 106),(R (R Z7637 u28 28) u88 88),(R u65 Z31 65)⟩,⟨(R u93 Z1293 93),Z5449,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2237 u108 108),(R Z5823 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3082,Z6666,Z3082,Z3082⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4667 u42 42) u106 106),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1485 93),Z5548,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2491 49),Z6016,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3463,(R (R Z6855 u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨(R Z561 u76 76),Z5242,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5643 u56 56),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2652,Z6200,Z2652,Z2652⟩,⟨Z3739,(R Z7176 u88 88),Z3739,Z3739⟩⟩,⟨⟨Z993,(R Z5330 u84 84),Z993,Z993⟩,⟨(R Z1865 u108 108),(R (R Z5737 u42 42) u106 106),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2872,(R Z6470 u88 88),Z2872,Z2872⟩,⟨(R Z4257 u84 84),(R Z7343 u28 28),(R Z4257 u84 84),(R Z4257 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4557 u103 103),(R Z7688 u28 28),(R u65 Z64 65)⟩,⟨Z1353,(R (R Z5474 u42 42) u106 106),Z1353,Z1353⟩,⟨(R u109 Z2314 109),(R (R (R Z5839 u42 42) u56 56) u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,Z6738,Z3158,Z3158⟩⟩,⟨⟨(R u72 Z331 72),Z4722,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1501 29),(R (R (R Z5568 u42 42) u56 56) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2516 113),(R Z6054 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3527,Z6949,Z3527,Z3527⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5265,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R Z1760 u106 106),Z5666,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2681,Z6262,Z2681,Z2681⟩,⟨Z3821,(R Z7216 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5368 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1963,(R Z5753 u103 103),Z1963,Z1963⟩,⟨(R Z2967 u42 42),(R Z6512 u28 28),(R Z2967 u42 42),(R Z2967 u42 42)⟩,⟨(R Z4304 u84 84),(R (R Z7500 u64 64) u128 128),(R Z4304 u84 84),(R Z4304 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4595 u42 42) u106 106),Z7742,(R u1 Z101 1)⟩,⟨Z1390,Z5494,Z1390,Z1390⟩,⟨(R u45 Z2332 45),Z5856,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3318,Z6771,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z415 1),(R Z5206 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1553,Z5589,Z1553,Z1553⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z6098 u64 64) u128 128),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3595,Z7055,Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5286 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1817 u103 103),(R (R Z5688 u42 42) u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u118 Z2777 118),Z6386,(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3878,(R Z7245 u28 28),Z3878,Z3878⟩⟩,⟨⟨Z1158,(R (R Z5395 u84 84) u103 103),Z1158,Z1158⟩,⟨Z2032,Z5776,Z2032,Z2032⟩,⟨Z3005,Z6558,Z3005,Z3005⟩,⟨Z4358,Z7533,Z4358,Z4358⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4642 u103 103),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1440,Z5523,Z1440,Z1440⟩,⟨(R u45 Z2396 45),Z5954,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3373,(R Z6823 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z512,Z5224,Z512,Z512⟩,⟨(R u93 Z1591 93),(R Z5626 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2591 49),Z6146,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3644,(R Z7110 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z934,Z5302,Z934,Z934⟩,⟨(R u44 Z1833 44),(R (R Z5710 u42 42) u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2812 u56 56),Z6428,(R Z2812 u56 56),(R Z2812 u56 56)⟩,⟨Z4218,Z7314,Z4218,Z4218⟩⟩,⟨⟨(R Z1199 u88 88),Z5421,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2107 u42 42),(R (R Z5801 u42 42) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3042,(R (R Z6598 u64 64) u128 128),Z3042,Z3042⟩,⟨Z4412,(R Z7580 u28 28),Z4412,Z4412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29059 ok29059)
