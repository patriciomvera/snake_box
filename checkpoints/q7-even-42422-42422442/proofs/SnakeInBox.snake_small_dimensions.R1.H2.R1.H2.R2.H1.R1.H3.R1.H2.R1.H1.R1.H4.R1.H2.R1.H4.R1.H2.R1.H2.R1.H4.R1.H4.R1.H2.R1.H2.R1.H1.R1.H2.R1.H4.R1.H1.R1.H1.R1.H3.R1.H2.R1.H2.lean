import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s26647 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (node (lf 18144022421519) (lf 864774696171208728) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685058205) (lf 13690830920) (lf 12685058205) (lf 12685058205)) (node (lf 15906709733) (lf 972854491231944716) (lf 15906709733) (lf 15906709733))) (node (node (lf 11342520455) (lf 1008895936929988632) (lf 11342520455) (lf 11342520455)) (node (lf 101716168335525) (lf 116558702215196) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436448781) (lf 972862741059141644) (lf 5436448781) (lf 5436448781)) (node (lf 15973810384) (lf 1107967979624333334) (lf 15973810384) (lf 15973810384))) (node (node (lf 14161191059) (lf 878307491996762156) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176664260750) (lf 963875884648546368) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 999917878962176150) (lf 135250333057056) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 139104664527037) (lf 9076734923155465437220) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 18143619768341) (lf 1597518) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925142) (lf 819754093060210740) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305037) (lf 1108015261108060268) (lf 15101305037) (lf 15101305037)) (lf 3227941))) (node (node (node (lf 1597579) (lf 3473761) (lf 1597579) (lf 1597579)) (node (lf 53328528793629) (lf 8265105198911463276568) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819292319) (lf 123158993305676) (lf 12819292319) (lf 12819292319)) (node (lf 16577798375) (lf 7674584203072756809742) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217805837) (lf 864780749122306076) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154485291) (lf 9297942726354516951070) (lf 3154485291) (lf 3154485291)) (node (lf 7449862223) (lf 1044920335231418382) (lf 7449862223) (lf 7449862223)) (node (lf 139104664461525) (lf 936838887815544864) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99516339626131) (lf 95668451000366) (lf 99516339626131) (lf 99516339626131)) (node (lf 8929043885775664726162) (lf 15033761888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973385241) (lf 936839992360697894) (lf 5973385241) (lf 5973385241)) (node (lf 3482023) (lf 9076861025044543668262) (lf 3482023) (lf 3482023))) (node (node (lf 31338296188937) (lf 7084252369413516525592) (lf 31338296188937) (lf 31338296188937)) (node (lf 101717107974313) (lf 12080234548) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101321431) (lf 7969669054559328321544) (lf 15101321431) (lf 15101321431)) (lf 3309873))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 819747501627588636) (lf 1466531) (lf 1466531)) (node (lf 5704884297) (lf 129752774959212) (lf 5704884297) (lf 5704884297)) (node (lf 15906726059) (lf 936830091722489876) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603750411) (lf 878296495940796446) (lf 25840603750411) (lf 25840603750411)) (node (lf 59926672416781) (lf 963857187447832606) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704933395) (lf 1098963531162615828) (lf 5704933395) (lf 5704933395)) (node (lf 135805928128694) (lf 134148203610144) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 17044108140563) (lf 13087703092) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702859493557) (lf 8265060173910305767468) (lf 134702859493557) (lf 134702859493557)) (node (lf 1007709) (lf 129752774836272) (lf 1007709) (lf 1007709)) (node (lf 3244301) (lf 7969930289725995352120) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007061) (lf 783718704340123672) (lf 119309428007061) (lf 119309428007061)) (node (lf 1007659) (lf 1008906378532159542) (lf 1007659) (lf 1007659)) (node (lf 123709958062288) (lf 936823494652854280) (lf 123709958062288) (lf 123709958062288)) (lf 3440955))) (node (node (node (lf 319495) (lf 878288798956634136) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 100066027552796) (lf 1368103) (lf 1368103)) (node (lf 5436416009) (lf 1130531058946473992) (lf 5436416009) (lf 5436416009)) (node (lf 139104127393965) (lf 7969822183543728963604) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14026924173) (lf 100066833752118) (lf 14026924173) (lf 14026924173)) (node (lf 1433647) (lf 94569274916908) (lf 1433647) (lf 1433647)) (node (lf 121510599237781) (lf 90170355646496) (lf 121510599237781) (lf 121510599237781)) (node (lf 958521) (lf 1108015258624950304) (lf 958521) (lf 958521))) (node (node (lf 118208171548823) (lf 13087801408) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424767508503) (lf 7527136368864564609070) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056403) (lf 1044949473161969744) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 8707908156658962727000) (lf 3391773) (lf 3391773))) (node (node (lf 33537319477269) (lf 783709903281045528) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227824150015983770) (lf 918839882334961728) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990891) (lf 9076770936559321677832) (lf 1990891) (lf 1990891)) (lf 3260743)))) (node (node (node (node (lf 9518673074317735018500) (lf 3359063) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 86441664234464075638292494) (lf 8265006119719660945432) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 16980091037) (lf 1135023662652096584) (lf 16980091037) (lf 16980091037)) (node (lf 15906676901) (lf 8560262104693537964044) (lf 15906676901) (lf 15906676901))) (node (node (lf 92919001325701) (lf 13087473688) (lf 92919001325701) (lf 92919001325701)) (node (lf 128105521160359) (lf 783718704742776862) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306155323533) (lf 1062934733606715404) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662547) (lf 6789149499130388987926) (lf 16443662547) (lf 16443662547))) (node (node (lf 29138736029715) (lf 918841537910636588) (lf 29138736029715) (lf 29138736029715)) (node (lf 1369129474381430828) (lf 116559507521608) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1777753) (lf 90170355744804) (lf 1777753) (lf 1777753)) (node (lf 1139548160517701820) (lf 9003074047650059616292) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 18143619768329) (lf 14362894422) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515577) (lf 7822284277342989189172) (lf 1515577) (lf 1515577)) (node (lf 16980353237) (lf 1130538762373087342) (lf 16980353237) (lf 16980353237)) (lf 3211559))) (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (node (lf 35736342732825) (lf 756691609286066204) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737953509409) (lf 15033172046) (lf 35737953509409) (lf 35737953509409)) (node (lf 16577781927) (lf 7969822180245194080270) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537246859) (lf 918841536836894748) (lf 10537246859) (lf 10537246859)) (node (lf 15772000427) (lf 9297969747952281223198) (lf 15772000427) (lf 15772000427)) (node (lf 44535523156041) (lf 1130534357884059662) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135041812513980596) (lf 1107975676205760544) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99516071190661) (lf 819754099167117364) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987412517) (lf 7527082324569524437036) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973286937) (lf 1130531060959739942) (lf 5973286937) (lf 5973286937)) (node (lf 3178761) (lf 972891874627551280) (lf 3178761) (lf 3178761))) (node (node (lf 84628054252200188107210772) (lf 85772107743256) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101717107875993) (lf 116560312827956) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843297) (lf 74770012176392) (lf 1843297) (lf 1843297)) (lf 3473717))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 10773132750418740527108) (lf 11275567132) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1459221260487163908) (lf 698139315229851656) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 68726792233005) (lf 1071938082556870676) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43433863667727) (lf 107212987498526) (lf 43433863667727) (lf 43433863667727)) (node (lf 90673421238059478307651596) (lf 112160789856286) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295916691) (lf 1130494776001740822) (lf 14295916691) (lf 14295916691)) (node (lf 974965) (lf 1062950674377408544) (lf 974965) (lf 974965))) (node (node (lf 47832446984211) (lf 12215148598) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702859460757) (lf 116559775957036) (lf 134702859460757) (lf 134702859460757)) (node (lf 679963) (lf 135248185573424) (lf 679963) (lf 679963)) (node (lf 3244303) (lf 8560262128882793775160) (lf 3244303) (lf 3244303))) (node (node (lf 972878684850667656) (lf 92369177919512) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548459) (lf 12214452278) (lf 1548459) (lf 1548459)) (node (lf 843811) (lf 7674674271766769500168) (lf 843811) (lf 843811)) (lf 3350935))) (node (node (node (lf 10134610055) (lf 878296495538143256) (lf 10134610055) (lf 10134610055)) (node (lf 88859811120685952352403462) (lf 8265006121918684200988) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416009) (lf 1130537656016338952) (lf 5436416009) (lf 5436416009)) (node (lf 1648378493627318318) (lf 8560262109091584475156) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 114358739894408) (lf 13087604808) (lf 114358739894408) (lf 114358739894408)) (node (lf 26941189316623) (lf 95668786544686) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002018649834406036) (lf 101165472088096) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 860249) (lf 7969741127546529169444) (lf 860249) (lf 860249))) (node (node (lf 118208171532435) (lf 116561319460936) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633159703) (lf 1008901980485648430) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956932425629850) (lf 1130534362313244752) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522845) (lf 9076861052532334362712) (lf 3522845) (lf 3522845))) (node (node (lf 85835946946058649289785356) (lf 810731500642664472) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362575901) (lf 963875879145553984) (lf 4362575901) (lf 4362575901)) (node (lf 1990819) (lf 6124985642184786214924) (lf 1990819) (lf 1990819)) (lf 3440973)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 105014031999119) (lf 954846689523990552) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592287) (lf 14362001480) (lf 4362592287) (lf 4362592287)) (node (lf 860263) (lf 666610812324053006) (lf 860263) (lf 860263))) (node (node (lf 1006739467) (lf 107213659275292) (lf 1006739467) (lf 1006739467)) (node (lf 128104447385737) (lf 11275583518) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132620) (lf 85221680873486) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852679221) (lf 8560226081394077073430) (lf 7852679221) (lf 7852679221))) (node (node (lf 46731190542357) (lf 11544059948) (lf 46731190542357) (lf 46731190542357)) (node (lf 167130062790700) (lf 1376328) (lf 167130062790700) (lf 167130062790700)) (node (lf 48934106603545) (lf 936838890701586468) (lf 48934106603545) (lf 48934106603545)) (node (lf 794689) (lf 972868784883105830) (lf 794689) (lf 794689))) (node (node (lf 48929945346057) (lf 15033983072) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543159) (lf 918833285130944564) (lf 4362543159) (lf 4362543159)) (node (lf 16980353181) (lf 6789068426640514777096) (lf 16980353181) (lf 16980353181)) (lf 3326247))) (node (node (node (lf 73733) (lf 3178861) (lf 73733) (lf 73733)) (node (lf 10625612834976808796184) (lf 7526983236581629083676) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 96716463925156082222497824) (lf 9298167936022699835476) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15638241449) (lf 9076861011850404134926) (lf 15638241449) (lf 15638241449))) (node (node (lf 10537246853) (lf 1008895937198424092) (lf 10537246853) (lf 10537246853)) (node (lf 1417261) (lf 8264961087021922041886) (lf 1417261) (lf 1417261)) (node (lf 1513254010252525640) (lf 85222083657748) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2023543) (lf 1071947978161569824) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 107214463893556) (lf 117108525670533) (lf 117108525670533)) (node (lf 64324987297813) (lf 100067101294636) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622493337) (lf 1130537658029604902) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293449) (lf 1044953867785797680) (lf 3293449) (lf 3293449))) (node (node (lf 84122774184073) (lf 7084261376612771282968) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288604825) (lf 9298167918430513791028) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288929) (lf 1062924286098145288) (lf 6510288929) (lf 6510288929)) (lf 3408183))) (node (node (node (lf 1543577607) (lf 3441021) (lf 1543577607) (lf 1543577607)) (node (lf 99517413531813) (lf 95667980976156) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468229558850879494) (lf 85221278351368) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 16980484331) (lf 8707601874500905631764) (lf 16980484331) (lf 16980484331))) (node (node (lf 9961593105864873598982) (lf 10940039198) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 103915460010125) (lf 116558836432926) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 828744803063103510) (lf 1744981) (lf 1744981)) (node (lf 974953) (lf 1044949469739221024) (lf 974953) (lf 974953))) (node (node (lf 84023517438318590189256710) (lf 918839888039215168) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 7084360467899201519662) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 1130531062167699512) (lf 1810635) (lf 1810635)) (node (lf 3195157) (lf 8560262142076933308496) (lf 3195157) (lf 3195157))) (node (node (lf 221203) (lf 7084324427007554584600) (lf 221203) (lf 221203)) (node (lf 1564843) (lf 123157516910646) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 8707800026287440527368) (lf 1925349) (lf 1925349)) (lf 3178821))) (node (node (node (lf 1122313) (lf 819744752580083736) (lf 1122313) (lf 1122313)) (node (lf 100616656707719) (lf 1008892084880998428) (lf 100616656707719) (lf 100616656707719)) (node (lf 7181279307) (lf 85221546655756) (lf 7181279307) (lf 7181279307)) (node (lf 16040911023) (lf 9076861015148939018260) (lf 16040911023) (lf 16040911023))) (node (node (lf 13959790728) (lf 138549740724348) (lf 13959790728) (lf 13959790728)) (node (lf 61026049777679) (lf 1135006073419169844) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 114357464334368) (lf 1761367) (lf 1761367)) (node (lf 1024123) (lf 1098968476816900132) (lf 1024123) (lf 1024123))) (node (node (lf 118209782210711) (lf 1335368) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107859607) (lf 963865983540903982) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321693) (lf 1130533264412213352) (lf 6510321693) (lf 6510321693)) (node (lf 3473695) (lf 9076897092324469669996) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663780156267462668) (lf 8264952076524132401176) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094009373) (lf 116561118134336) (lf 4094009373) (lf 4094009373)) (node (lf 7852597349) (lf 76969035431948) (lf 7852597349) (lf 7852597349)) (lf 3408207)))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 999903581552459918) (lf 10201186328) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575607) (lf 13690847308) (lf 12953575607) (lf 12953575607)) (node (lf 974951) (lf 828740400520101902) (lf 974951) (lf 974951))) (node (node (lf 13624254603) (lf 878297595318222876) (lf 13624254603) (lf 13624254603)) (node (lf 1044928033423917192) (lf 94568603549726) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6376005711) (lf 85221681004558) (lf 6376005711) (lf 6376005711)) (node (lf 7852433461) (lf 9076861016248450646038) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980732527781374738436) (lf 95668450951214) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148170899) (lf 1135023665605214292) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332425) (lf 1071946881670430756) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293443) (lf 8707800042780114944038) (lf 3293443) (lf 3293443))) (node (node (lf 48930482233365) (lf 756690509505986584) (lf 48930482233365) (lf 48930482233365)) (node (lf 3825639449) (lf 12080185396) (lf 3825639449) (lf 3825639449)) (node (lf 6510338079) (lf 675614713043927048) (lf 6510338079) (lf 6510338079)) (lf 3522861))) (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (node (lf 319523) (lf 86871887822876) (lf 319523) (lf 319523)) (node (lf 12953567416) (lf 123159664394326) (lf 12953567416) (lf 12953567416)) (node (lf 7315742795) (lf 738671705165398036) (lf 7315742795) (lf 7315742795))) (node (node (lf 13758603405) (lf 13087506460) (lf 13758603405) (lf 13758603405)) (node (lf 24741897609229) (lf 7527136360068471586846) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206733) (lf 1044920335634071572) (lf 15101206733) (lf 15101206733)) (node (lf 135805995245751) (lf 118753161773088) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7822230220957885309074) (lf 963869287243235380) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568025198314593222676) (lf 918828887084433452) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159866687640) (lf 138002668585008) (lf 123159866687640) (lf 123159866687640)) (node (lf 3490059) (lf 1108004263508508720) (lf 3490059) (lf 3490059))) (node (node (lf 119307280507017) (lf 7822131139562495524888) (lf 119307280507017) (lf 119307280507017)) (node (lf 864792845361676440) (lf 8265006136212335362102) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123709890961617) (lf 7969732104954111623176) (lf 123709890961617) (lf 123709890961617)) (lf 3277113))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 8412526040113757855906) (lf 7822230220953321111580) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 729161) (lf 936833943771676680) (lf 729161) (lf 729161)) (node (lf 16980484301) (lf 1044916484390125588) (lf 16980484301) (lf 16980484301))) (node (node (lf 11745222791) (lf 95668787241006) (lf 11745222791) (lf 11745222791)) (node (lf 1062952877763674276) (lf 138549069316126) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6241820693) (lf 1062934734277804054) (lf 6241820693) (lf 6241820693)) (node (lf 7986815033) (lf 1107999865461932064) (lf 7986815033) (lf 7986815033))) (node (node (lf 100615582834835) (lf 1008911880586788928) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 7896026214343152943150) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 1107986671658254392) (lf 1827019) (lf 1827019)) (node (lf 3408153) (lf 9076843033735778336848) (lf 3408153) (lf 3408153))) (node (node (lf 1269907) (lf 6641611576436974796824) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 954868679756546112) (lf 1466523) (lf 1466523)) (node (lf 1925351) (lf 8560262102494514708488) (lf 1925351) (lf 1925351)) (lf 3342661))) (node (node (node (lf 9740205143286557491204) (lf 107212584845336) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8486322024707362447522) (lf 112160655638556) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5436448843) (lf 85221546786828) (lf 5436448843) (lf 5436448843)) (node (lf 16040927441) (lf 828744798566613014) (lf 16040927441) (lf 16040927441))) (node (node (lf 5570224147) (lf 878297596391964716) (lf 5570224147) (lf 5570224147)) (node (lf 131403384938639) (lf 12215189558) (lf 131403384938639) (lf 131403384938639)) (node (lf 7986667543) (lf 129752774836256) (lf 7986667543) (lf 7986667543)) (node (lf 2056427) (lf 8560226089090658467876) (lf 2056427) (lf 2056427))) (node (node (lf 7896026202252887867526) (lf 1135019269370642508) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968418983) (lf 117659421818926) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369933) (lf 1130538761970434152) (lf 8389369933) (lf 8389369933)) (lf 3211553)) (node (node (lf 990895282651873428) (lf 7527091320773662916632) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559213) (lf 138551351017536) (lf 12953559213) (lf 12953559213)) (node (lf 7315693605) (lf 1107962482066194444) (lf 7315693605) (lf 7315693605)) (lf 3211601))))) (node (node (node (node (node (lf 90117) (lf 3424597) (lf 90117) (lf 90117)) (node (lf 34636696838159) (lf 864774696573861912) (lf 34636696838159) (lf 34636696838159)) (node (lf 16980091061) (lf 123151745400904) (lf 16980091061) (lf 16980091061)) (node (lf 16443580645) (lf 1098955282677366796) (lf 16443580645) (lf 16443580645))) (node (node (lf 92919001325703) (lf 1008913529116033048) (lf 92919001325703) (lf 92919001325703)) (node (lf 92919941079177) (lf 117658213859356) (lf 92919941079177) (lf 92919941079177)) (node (lf 7315496973) (lf 1130522263121756172) (lf 7315496973) (lf 7315496973)) (node (lf 15839592656) (lf 6789140491931134230550) (lf 15839592656) (lf 15839592656))) (node (node (lf 14161207443) (lf 94568939323436) (lf 14161207443) (lf 14161207443)) (node (lf 1071961176664227982) (lf 12886278208) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108004270019068054) (lf 135248185573408) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1139548161054703836) (lf 8560262117887677497380) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 13745439023113) (lf 1135023665269669972) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 8264961099116549947444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980386013) (lf 1108015258960576620) (lf 16980386013) (lf 16980386013)) (lf 3309861))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 35736342749209) (lf 117657945423896) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819226783) (lf 138552156323916) (lf 12819226783) (lf 12819226783)) (node (lf 15638257831) (lf 9002749776382260445198) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887652997285959254020) (lf 878307490923020316) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7181033515) (lf 95668115193886) (lf 7181033515) (lf 7181033515)) (node (lf 7449731087) (lf 1130531059349127182) (lf 7449731087) (lf 7449731087)) (node (lf 139104664461493) (lf 1044925280483049504) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117108525670547) (lf 107214061289518) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 16912810108) (lf 1482805) (lf 1482805)) (node (lf 6510288969) (lf 1130517866820010022) (lf 6510288969) (lf 6510288969)) (node (lf 3514795) (lf 936849882931986480) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233353) (lf 702645109585575960) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107974297) (lf 7896161325630509187124) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321375) (lf 8707538817509052563464) (lf 15101321375) (lf 15101321375)) (lf 3375413))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 864783497901375516) (lf 1351717) (lf 1351717)) (node (lf 6778691661) (lf 130852286586990) (lf 6778691661) (lf 6778691661)) (node (lf 16040943819) (lf 972858889278324756) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789794827) (lf 810737553727979550) (lf 43432789794827) (lf 43432789794827)) (node (lf 59926403915789) (lf 1134993975838048286) (lf 59926403915789) (lf 59926403915789)) (node (lf 12470512451469814947858) (lf 1130538756333289492) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1112522164304265398) (lf 135247849455648) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 30238650343447) (lf 864791194952532022) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973625493) (lf 9298077842039919706156) (lf 101716973625493) (lf 101716973625493)) (node (lf 778323) (lf 130852286480432) (lf 778323) (lf 778323)) (node (lf 3293453) (lf 8560226100085774745656) (lf 3293453) (lf 3293453))) (node (node (lf 119309428007049) (lf 810740302104395800) (lf 119309428007049) (lf 119309428007049)) (node (lf 94905178124558540946620442) (lf 12214403126) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709823844560) (lf 972852292208689160) (lf 123709823844560) (lf 123709823844560)) (lf 3473723))) (node (node (node (lf 9597689991) (lf 92369916723224) (lf 9597689991) (lf 9597689991)) (node (lf 10846928735012479320070) (lf 864776895194464284) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047028745) (lf 1062934733338279944) (lf 7047028745) (lf 7047028745)) (node (lf 9298226494919463764140) (lf 9002839851673342902292) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14026924169) (lf 105564391891008) (lf 14026924169) (lf 14026924169)) (node (lf 26941189349415) (lf 1008900885806055468) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704738771093) (lf 91269867290656) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852597337) (lf 1108016358136594464) (lf 7852597337) (lf 7852597337))) (node (node (lf 100615582834823) (lf 112163272884296) (lf 100615582834823) (lf 100615582834823)) (node (lf 30239992635415) (lf 9298023799943902789678) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728667) (lf 1130531063778312272) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 8781695132953935151192) (lf 3440925) (lf 3440925))) (node (node (lf 51129505521685) (lf 95667712540696) (lf 51129505521685) (lf 51129505521685)) (node (lf 1548349) (lf 7822338327135587500096) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 9003074032256896827400) (lf 1925315) (lf 1925315)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 86441664369572614550798358) (lf 9298023787849274884120) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564735) (lf 14227767368) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 9003056020057410568204) (lf 16443547813) (lf 16443547813))) (node (node (lf 11342651529) (lf 734173611149213724) (lf 11342651529) (lf 11342651529)) (node (lf 128104447402121) (lf 810740302507048990) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472298815690) (lf 1071941932861472780) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16577880275) (lf 828744798566744086) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465171) (lf 94568939372588) (lf 29139004465171) (lf 29139004465171)) (node (lf 167129056133164) (lf 117659019165768) (lf 167129056133164) (lf 167129056133164)) (node (lf 53332287348821) (lf 828752501791981604) (lf 53332287348821) (lf 53332287348821)) (node (lf 9335178535360133824700) (lf 9076861023945032040484) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 31338296188951) (lf 1135030262339436640) (lf 31338296188951) (lf 31338296188951)) (node (lf 35737953558581) (lf 8265006135112823734324) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832803997) (lf 6789032397843495747592) (lf 14832803997) (lf 14832803997)) (lf 3227943))) (node (node (node (lf 872488965) (lf 3211625) (lf 872488965) (lf 872488965)) (node (lf 53328528777241) (lf 6420178592157042720796) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362543153) (lf 16912449614) (lf 4362543153) (lf 4362543153)) (node (lf 1908841) (lf 8707800029585975410702) (lf 1908841) (lf 1908841))) (node (node (lf 11610988683) (lf 954852741669879836) (lf 11610988683) (lf 11610988683)) (node (lf 11745452171) (lf 98966650126366) (lf 11745452171) (lf 11745452171)) (node (lf 53331750412365) (lf 1130538755930636302) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135041812513849524) (lf 91262686642208) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117108257235077) (lf 864790095440904244) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638464533) (lf 7822230229749414133804) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509781) (lf 1062940781927301158) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211529) (lf 1044949469739221040) (lf 3211529) (lf 3211529))) (node (node (lf 84628054252196339615170568) (lf 756691609017630744) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115288703145) (lf 8265105214304626065460) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332690018337) (lf 828737101985218568) (lf 53332690018337) (lf 53332690018337)) (lf 3506485))) (node (node (node (lf 738671712145571973) (lf 3219847) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10773348923200854310916) (lf 7527046286976412385308) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1459221260487196676) (lf 85221278220296) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 13429788191944845590572) (lf 1098959680723746836) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961448981879698046982) (lf 1008895937332641822) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 90673421238057828838834188) (lf 963857187447881758) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16309215443) (lf 85222217875478) (lf 16309215443) (lf 16309215443)) (node (lf 7986913385) (lf 1098979471933243424) (lf 7986913385) (lf 7986913385))) (node (node (lf 47832447049751) (lf 13087719478) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702322458773) (lf 117659287601196) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 138005219033136) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293455) (lf 8707836081472738623544) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 11275534360) (lf 1269787) (lf 1269787)) (node (lf 1548443) (lf 116560447045686) (lf 1548443) (lf 1548443)) (node (lf 942187) (lf 7969822176946659196936) (lf 942187) (lf 942187)) (lf 3375425))) (node (node (node (lf 11208351879) (lf 783715955561054232) (lf 11208351879) (lf 11208351879)) (node (lf 100617059377319) (lf 105563585773596) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047159881) (lf 1130538755527983112) (lf 7047159881) (lf 7047159881)) (node (lf 13503516619794991923246) (lf 9003056024455457079316) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 114358739894408) (lf 112161461657676) (lf 114358739894408) (lf 114358739894408)) (node (lf 61026184060967) (lf 864790095776448564) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098997070630109332) (lf 101163324604448) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 860217) (lf 9002758795676143108132) (lf 860217) (lf 860217))) (node (node (lf 118209782145171) (lf 123156241842248) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855638) (lf 1135002771931070510) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321749) (lf 1044953871208480856) (lf 6510321749) (lf 6510321749)) (node (lf 3359007) (lf 9076897081329353392216) (lf 3359007) (lf 3359007))) (node (node (lf 85837127537679366701088780) (lf 7527082313574408159256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094074925) (lf 12885540928) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 8707529812508821061644) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457357)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 855771350710796430) (lf 1008889885857742872) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309039) (lf 1135030259721961544) (lf 4228309039) (lf 4228309039)) (node (lf 7047274535) (lf 9002677718788222386190) (lf 7047274535) (lf 7047274535))) (node (node (lf 80396297311661228071944203) (lf 774708756574732316) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 128105521160329) (lf 6420241643651337650206) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062970472097464460) (lf 738675560569667598) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8389566549) (lf 9076734915458884042774) (lf 8389566549) (lf 8389566549))) (node (node (lf 46732801155093) (lf 13087637548) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 13691584588) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 1130517866685792292) (lf 6510288983) (lf 6510288983)) (node (lf 3162371) (lf 1098969576328527910) (lf 3162371) (lf 3162371))) (node (node (lf 48932092846103) (lf 16912769148) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825655833) (lf 954862082686779444) (lf 3825655833) (lf 3825655833)) (node (lf 1826911) (lf 7674512142180183867400) (lf 1826911) (lf 1826911)) (lf 3375405))) (node (node (node (lf 1409392645) (lf 3195245) (lf 1409392645) (lf 1409392645)) (node (lf 10625756967207516225560) (lf 7895918118056491204636) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115624304824) (lf 123159530176596) (lf 106115624304824) (lf 106115624304824)) (node (lf 128108541542568) (lf 675621310113693716) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11610988677) (lf 1008913529384468508) (lf 11610988677) (lf 11610988677)) (node (lf 26941055131685) (lf 9297978755151535980574) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513262256791076936) (lf 137998641790996) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7986667575) (lf 1107976775717404704) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136348821) (lf 918833290969448500) (lf 117110136348821) (lf 117110136348821)) (node (lf 93089501971846011145191444) (lf 864785691287486508) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159866687700) (lf 1130538757541249062) (lf 123159866687700) (lf 123159866687700)) (node (lf 3326217) (lf 1062968266563715120) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462613) (lf 711652308840333336) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495992472) (lf 123157382692916) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510223393) (lf 1098953083653980168) (lf 6510223393) (lf 6510223393)) (lf 3424567))) (node (node (node (lf 2617319431) (lf 3473789) (lf 2617319431) (lf 2617319431)) (node (lf 99517145063557) (lf 7084360458003596869660) (lf 99517145063557) (lf 99517145063557)) (node (lf 1468229559387750406) (lf 137997836484616) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 16980484325) (lf 9002749779680795328532) (lf 16980484325) (lf 16980484325))) (node (node (lf 10671480971) (lf 13087522846) (lf 10671480971) (lf 10671480971)) (node (lf 130303739076749) (lf 8265105202209998159902) (lf 130303739076749) (lf 130303739076749)) (node (lf 7852433491) (lf 1130504671606538262) (lf 7852433491) (lf 7852433491)) (node (lf 974937) (lf 1062963868517138464) (lf 974937) (lf 974937))) (node (node (lf 84023517546404981246148614) (lf 918841539252813888) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 9297969756748374245422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056413) (lf 1062950677531951160) (lf 2056413) (lf 2056413)) (node (lf 3162391) (lf 9002983999846767853648) (lf 3162391) (lf 3162391))) (node (node (lf 221195) (lf 774702703623634968) (lf 221195) (lf 221195)) (node (lf 1564827) (lf 138550679928886) (lf 1564827) (lf 1564827)) (node (lf 1990885) (lf 8781587002582412951560) (lf 1990885) (lf 1990885)) (lf 3195205))) (node (node (node (lf 1188963496369373188) (lf 864780748853870616) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 127004935774343) (lf 1134992876326420508) (lf 127004935774343) (lf 127004935774343)) (node (lf 5302214667) (lf 137998104789004) (lf 5302214667) (lf 5302214667)) (node (lf 131407344877742) (lf 9076897043945958047764) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1204243) (lf 1376419) (lf 1204243) (lf 1204243)) (node (lf 96218744414351) (lf 12080971828) (lf 96218744414351) (lf 96218744414351)) (node (lf 7986683991) (lf 118757658394656) (lf 7986683991) (lf 7986683991)) (node (lf 1007723) (lf 7674674287159932289060) (lf 1007723) (lf 1007723))) (node (node (lf 6715326495144419672198) (lf 1597512) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669479) (lf 1135002771931119662) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820749) (lf 1071984265065775208) (lf 6241820749) (lf 6241820749)) (lf 3490079)) (node (node (lf 103914386137229) (lf 98966247473176) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107757) (lf 9298122889031309770816) (lf 8389107757) (lf 8389107757)) (node (lf 860261) (lf 828739301008474124) (lf 860261) (lf 860261)) (lf 3457359)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 8191210140077751713934) (lf 7896161310237346398232) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 116561923440716) (lf 12953575599) (lf 12953575599)) (node (lf 7986798631) (lf 972855590743441422) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624270987) (lf 810737553593761820) (lf 13624270987) (lf 13624270987)) (node (lf 8560118005452542083208) (lf 6641611579735509680158) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7449747535) (lf 137998239137806) (lf 7449747535) (lf 7449747535)) (node (lf 68727329169461) (lf 9076897045045469675542) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86321931657363) (lf 107214061240366) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388627) (lf 14228455508) (lf 12282388627) (lf 12282388627)) (node (lf 6510288981) (lf 91269867372582) (lf 6510288981) (lf 6510288981)) (node (lf 3326211) (lf 8560262118987189125158) (lf 3326211) (lf 3326211))) (node (node (lf 31337759285257) (lf 6346382606463792283672) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543129) (lf 7822338320538517733428) (lf 4362543129) (lf 4362543129)) (node (lf 6376054863) (lf 6051207670890045292552) (lf 6376054863) (lf 6376054863)) (lf 3178801))) (node (node (node (lf 172037) (lf 3285391) (lf 172037) (lf 172037)) (node (lf 1351843) (lf 774711505353801756) (lf 1351843) (lf 1351843)) (node (lf 12953551032) (lf 138552827412566) (lf 12953551032) (lf 12953551032)) (node (lf 7315742763) (lf 747678904554356756) (lf 7315742763) (lf 7315742763))) (node (node (lf 13758734477) (lf 92369916772382) (lf 13758734477) (lf 13758734477)) (node (lf 33538393350181) (lf 7896071241543333707806) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712333) (lf 1130531059751780372) (lf 1712333) (lf 1712333)) (node (lf 135805189939383) (lf 127550328537120) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7822230218758660702340) (lf 1008905283517022260) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973740197) (lf 1008900880974020652) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159866671256) (lf 138003205521456) (lf 123159866671256) (lf 123159866671256)) (node (lf 3522827) (lf 1099005860212703280) (lf 3522827) (lf 3522827))) (node (node (lf 119309428007063) (lf 8264852997332330070040) (lf 119309428007063) (lf 119309428007063)) (node (lf 516147) (lf 9298023804341949300790) (lf 516147) (lf 516147)) (node (lf 1013431976714764496) (lf 9002749773083725561864) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309881))) (node (node (node (lf 122887) (lf 734172511369134104) (lf 122887) (lf 122887)) (node (lf 8412490009117514285188) (lf 9297969746852769595420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 860233) (lf 972862740790706184) (lf 860233) (lf 860233)) (node (lf 16980484269) (lf 1062930883168043028) (lf 16980484269) (lf 16980484269))) (node (node (lf 11745353871) (lf 107214062026798) (lf 11745353871) (lf 11745353871)) (node (lf 1062944631225090188) (lf 864785697729937452) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7852433429) (lf 1071941933532561430) (lf 7852433429) (lf 7852433429)) (node (lf 7986683961) (lf 1044953867785797664) (lf 7986683961) (lf 7986683961))) (node (node (lf 118207768879251) (lf 1008913531800387648) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772796967) (lf 9297978763947629002798) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056415) (lf 1130538758749208632) (lf 2056415) (lf 2056415)) (node (lf 3424537) (lf 8781713142954398154832) (lf 3424537) (lf 3424537))) (node (node (lf 1269899) (lf 6715398552731947221016) (lf 1269899) (lf 1269899)) (node (lf 2056371) (lf 1008911876090298432) (lf 2056371) (lf 2056371)) (node (lf 1990887) (lf 8707836055084459556872) (lf 1990887) (lf 1990887)) (lf 3162439))) (node (node (node (lf 1188989885655097350) (lf 918841536568459288) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 8486285992611741450374) (lf 10469621788) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5167996941) (lf 76974068727820) (lf 5167996941) (lf 5167996941)) (node (lf 15906709713) (lf 936831191234117654) (lf 15906709713) (lf 15906709713))) (node (node (lf 82814444134824463330082835) (lf 810742501865848876) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 855780147877691534) (lf 105564391145536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151126) (lf 130852286480416) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 8707800041680603316260) (lf 2072701) (lf 2072701))) (node (node (lf 7896026205551489900678) (lf 13691543628) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 123156980039726) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241755165) (lf 1071986464089030764) (lf 6241755165) (lf 6241755165)) (lf 3244321)) (node (node (lf 990895282651873420) (lf 819738700300075032) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559197) (lf 954875276826345544) (lf 12953559197) (lf 12953559197)) (node (lf 958565) (lf 7674584201973245181964) (lf 958565) (lf 958565)) (lf 3244369))))) (node (node (node (node (node (lf 90119) (lf 3490133) (lf 90119) (lf 90119)) (node (lf 52228882882575) (lf 7822284261949826400280) (lf 52228882882575) (lf 52228882882575)) (node (lf 12684992669) (lf 639048) (lf 12684992669) (lf 12684992669)) (node (lf 15638241445) (lf 8707800028486463782924) (lf 15638241445) (lf 15638241445))) (node (node (lf 10268778629) (lf 1134996726496591896) (lf 10268778629) (lf 10268778629)) (node (lf 128104447402149) (lf 123155772080156) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947084) (lf 1044920335097200652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1990771) (lf 7674584207470803320854) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 107213927022636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 112161460944968) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568621101206) (lf 138005219033120) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1139548161054703804) (lf 8781623046772594769956) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 31337759301653) (lf 14228414548) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 100067638165556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304989) (lf 1130538762238869612) (lf 15101304989) (lf 15101304989)) (lf 3326245))) (node (node (node (lf 1597587) (lf 3195235) (lf 1597587) (lf 1597587)) (node (lf 53328528793625) (lf 123155503644696) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581121) (lf 14227767374) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 7969741115451901263886) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797112474035109892) (lf 89620667236380) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11745468587) (lf 7084360459103108497438) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465358) (lf 1062934733740933134) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664330421) (lf 1062939679260966944) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516339658901) (lf 1135014320159031342) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638579237) (lf 7527055302971760164908) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287234073) (lf 1130522264866586662) (lf 53332287234073) (lf 53332287234073)) (node (lf 3547567) (lf 972878680487821360) (lf 3547567) (lf 3547567))) (node (node (lf 48932092911641) (lf 7526974227183351070744) (lf 48932092911641) (lf 48932092911641)) (node (lf 106115288719529) (lf 8265096207105371308084) (lf 106115288719529) (lf 106115288719529)) (node (lf 14967038111) (lf 9002686722688942260232) (lf 14967038111) (lf 14967038111)) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3342711) (lf 10000375941) (lf 10000375941)) (node (lf 29140078338053) (lf 92369446305820) (lf 29140078338053) (lf 29140078338053)) (node (lf 1459212463857270788) (lf 698134917183275016) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 9224444023324234301610) (lf 1044916484389994516) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43433863536651) (lf 864780749256523806) (lf 43433863536651) (lf 43433863536651)) (node (lf 90671650296583557193433100) (lf 10603790366) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430150867) (lf 82471626735638) (lf 14430150867) (lf 14430150867)) (node (lf 135805122822326) (lf 936849882931986464) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 47830836387863) (lf 107214598111286) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702591025317) (lf 112161729380396) (lf 134702591025317) (lf 134702591025317)) (node (lf 778315) (lf 138004682096688) (lf 778315) (lf 778315)) (node (lf 3162383) (lf 9002947957855609290808) (lf 3162383) (lf 3162383))) (node (node (lf 828746454143238280) (lf 864783497632940056) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564861) (lf 9298077847537477845046) (lf 1564861) (lf 1564861)) (node (lf 843877) (lf 1098953083654111240) (lf 843877) (lf 843877)) (lf 3506491))) (node (node (node (lf 10134560903) (lf 107213659242520) (lf 10134560903) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 7822284264148849655836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973352521) (lf 1071941932593037320) (lf 5973352521) (lf 5973352521)) (node (lf 1957999) (lf 8560226080294565445652) (lf 1957999) (lf 1957999))) (node (node (lf 14026907785) (lf 107215269986368) (lf 14026907785) (lf 14026907785)) (node (lf 26941189349391) (lf 11544100908) (lf 26941189349391) (lf 26941189349391)) (node (lf 1098999269854716114) (lf 137999849668640) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7852597305) (lf 1108019656671526944) (lf 7852597305) (lf 7852597305))) (node (node (lf 118209782161559) (lf 10939383880) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424633258023) (lf 105564793733166) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056395) (lf 1062963871671484496) (lf 2056395) (lf 2056395)) (node (lf 3473693) (lf 9076843038133824847960) (lf 3473693) (lf 3473693))) (node (node (lf 33537319477261) (lf 6715425574329711493144) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362575925) (lf 7896125303430559924288) (lf 4362575925) (lf 4362575925)) (node (lf 1925283) (lf 9076861008551869251592) (lf 1925283) (lf 1925283)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 86441664369572614550798350) (lf 105563317338136) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4362592311) (lf 1008923970718318664) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 9003074034455920082956) (lf 1892455) (lf 1892455))) (node (node (lf 756688309476966532) (lf 878288799225069596) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716168319113) (lf 864783498035593246) (lf 101716168319113) (lf 101716168319113)) (node (lf 990906280989769868) (lf 1098963530625744908) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9224480056519836713138) (lf 1107967979624464406) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190509587) (lf 107213927071788) (lf 46731190509587) (lf 46731190509587)) (node (lf 1369129474381430828) (lf 123156577386568) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 48934106603593) (lf 936838887815544859) (lf 48934106603593) (lf 48934106603593)) (node (lf 1024097) (lf 9003083054849314373668) (lf 1024097) (lf 1024097))) (node (node (lf 48930482233367) (lf 15033172003) (lf 48930482233367) (lf 48930482233367)) (node (lf 31339772813337) (lf 9298023803242437673012) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353229) (lf 5534689829625983565832) (lf 16980353229) (lf 16980353229)) (lf 3260711))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293661) (lf 7084261378811794538524) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362543137) (lf 9298122900026426048596) (lf 4362543137) (lf 4362543137)) (node (lf 1621353597059760200) (lf 8560262105793049591822) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13758472331) (lf 954870333855924252) (lf 13758472331) (lf 13758472331)) (node (lf 15772016811) (lf 819741998432305182) (lf 15772016811) (lf 15772016811)) (node (lf 53331750412361) (lf 747682760227078164) (lf 53331750412361) (lf 53331750412361)) (node (lf 1103514964915290292) (lf 936839987327189024) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136316053) (lf 878307492533633076) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325255864357) (lf 98967589650476) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441764505) (lf 1071947981182058534) (lf 119311441764505) (lf 119311441764505)) (node (lf 3227913) (lf 1062963868517138480) (lf 3227913) (lf 3227913))) (node (node (lf 84628054252200188107210760) (lf 6346391613663047041048) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115288703129) (lf 9298122882434240004148) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332555735073) (lf 936823494652723208) (lf 53332555735073) (lf 53332555735073)) (lf 3522869))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 10773348927598900822020) (lf 94568469331996) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5839118409) (lf 747682759421771784) (lf 5839118409) (lf 5839118409)) (node (lf 13429720636300764741676) (lf 1107966880112705556) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9961593097067773902854) (lf 1008913529518686238) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 95119232770189) (lf 10603839518) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 82471626866710) (lf 14430134419) (lf 14430134419)) (node (lf 7986913369) (lf 1107986671322202144) (lf 7986913369) (lf 7986913369))) (node (node (lf 47832446984199) (lf 105564055601216) (lf 47832446984199) (lf 47832446984199)) (node (lf 6936804533563976614036) (lf 123156845821996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827037) (lf 936849887965347896) (lf 1827037) (lf 1827037)) (node (lf 3326223) (lf 9076770962947600744504) (lf 3326223) (lf 3326223))) (node (node (lf 237595) (lf 6420241640352802766872) (lf 237595) (lf 237595)) (node (lf 2056381) (lf 8265105215404137693238) (lf 2056381) (lf 2056381)) (node (lf 13060808272824844976162) (lf 7969930263337716285448) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3408193))) (node (node (node (lf 11208417415) (lf 810737553325326360) (lf 11208417415) (lf 11208417415)) (node (lf 96218610196615) (lf 954848888547246108) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047028745) (lf 698136016963354636) (lf 7047028745) (lf 7047028745)) (node (lf 1648378493358686254) (lf 9076843000750429503508) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 13959807116) (lf 116559508168788) (lf 13959807116) (lf 13959807116)) (node (lf 34637904994319) (lf 98967321378868) (lf 34637904994319) (lf 34637904994319)) (node (lf 1098999269653364884) (lf 138001057775648) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 729145) (lf 936838887815643172) (lf 729145) (lf 729145))) (node (node (lf 100615985488007) (lf 123158389325896) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107957927) (lf 11677532206) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321741) (lf 1130531064315183192) (lf 6510321741) (lf 6510321741)) (node (lf 3408159) (lf 9076861061328427384936) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663781805736280084) (lf 810731501045317656) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094074909) (lf 7896161332227578953792) (lf 4094074909) (lf 4094074909)) (node (lf 1876069) (lf 9002677717688710758412) (lf 1876069) (lf 1876069)) (lf 3490125)))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 1138823) (lf 1138823)) (node (lf 999886538786652302) (lf 10201137176) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309023) (lf 15033172040) (lf 4228309023) (lf 4228309023)) (node (lf 909415) (lf 675618011578810382) (lf 909415) (lf 909415))) (node (node (lf 9597722763) (lf 878296495806578716) (lf 9597722763) (lf 9597722763)) (node (lf 828755251310133384) (lf 6641602572536254922782) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1062970472298815628) (lf 747682759824424974) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 8389566517) (lf 8560262110191096102934) (lf 8389566517) (lf 8389566517))) (node (node (lf 29139004465157) (lf 864786796906020910) (lf 29139004465157) (lf 29139004465157)) (node (lf 3691421747) (lf 1376334) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348761) (lf 1044925283906158628) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195139) (lf 1107976775717486630) (lf 3195139) (lf 3195139))) (node (node (lf 18143619751945) (lf 16913031292) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737953542169) (lf 1008905279020531764) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338135) (lf 7969660047360073564168) (lf 6510338135) (lf 6510338135)) (lf 3391789))) (node (node (node (lf 2483134469) (lf 3244397) (lf 2483134469) (lf 2483134469)) (node (lf 10625756967207516209176) (lf 8264852999531353325596) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115624304824) (lf 138552693194836) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925227) (lf 7969669061156398088212) (lf 1925227) (lf 1925227))) (node (node (lf 13758472325) (lf 1134996726765027356) (lf 13758472325) (lf 13758472325)) (node (lf 26941055131661) (lf 100066161770526) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513262256791060552) (lf 828747553519894548) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 65428660084791) (lf 101158828245024) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 6641530511650192507012) (lf 918841538447507508) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 7527136367765052981292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008925627905638552) (lf 138001057775664) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3391755) (lf 1071975465952673840) (lf 3391755) (lf 3391755))) (node (node (lf 119307280507029) (lf 7526983234382605828120) (lf 119307280507029) (lf 119307280507029)) (node (lf 833265998702641304) (lf 138550545711156) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 106389051217826615441096736) (lf 1107960283042938888) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3506487))) (node (node (node (lf 73735) (lf 3506557) (lf 73735) (lf 73735)) (node (lf 99517413499013) (lf 810733699665920028) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468229559387799558) (lf 828747552714588168) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 15906676941) (lf 9002758786880050085908) (lf 15906676941) (lf 15906676941))) (node (node (lf 11745222795) (lf 94569275613228) (lf 11745222795) (lf 11745222795)) (node (lf 130304812884109) (lf 117658348077086) (lf 130304812884109) (lf 130304812884109)) (node (lf 5704933397) (lf 1044920335768289302) (lf 5704933397) (lf 5704933397)) (node (lf 974905) (lf 1071971067906097184) (lf 974905) (lf 974905))) (node (node (lf 84023517546408279781031942) (lf 954868685058244672) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857884217955877012) (lf 98967723868206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810587) (lf 1071957876786708536) (lf 1810587) (lf 1810587)) (node (lf 3277079) (lf 9076770976141740277840) (lf 3277079) (lf 3277079))) (node (node (lf 1286299) (lf 7527046284777389129752) (lf 1286299) (lf 1286299)) (node (lf 2056383) (lf 918839882200711232) (lf 2056383) (lf 2056383)) (node (lf 1876163) (lf 9002947931467330224136) (lf 1876163) (lf 1876163)) (lf 3227973))) (node (node (node (lf 9740205143286557491204) (lf 878307490654584856) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 100617059360903) (lf 10469572636) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053954476615417994) (lf 738675560435449868) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960233) (lf 747680004065984534) (lf 16040960233) (lf 16040960233))) (node (node (lf 1543675923) (lf 1597608) (lf 1543675923) (lf 1543675923)) (node (lf 131403384971431) (lf 100066833006646) (lf 131403384971431) (lf 131403384971431)) (node (lf 5973401623) (lf 127553751547936) (lf 5973401623) (lf 5973401623)) (node (lf 2072827) (lf 7969822192339821985828) (lf 2072827) (lf 2072827))) (node (node (lf 7895918115861830975622) (lf 112163272900684) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669463) (lf 11677581358) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369941) (lf 1130534363923857512) (lf 8389369941) (lf 8389369941)) (lf 3522847)) (node (node (lf 846763051944411276) (lf 7084369463003828371480) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8389107741) (lf 117660629778496) (lf 8389107741) (lf 8389107741)) (node (lf 7047258149) (lf 936825693675978764) (lf 7047258149) (lf 7047258149)) (lf 3539279)))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 18144022470681) (lf 8265096191712208519192) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575583) (lf 9298122895628379537484) (lf 12953575583) (lf 12953575583)) (node (lf 843815) (lf 1107963581577822222) (lf 843815) (lf 843815))) (node (node (lf 7453250302387237781643) (lf 878300893853155356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1044936279962468488) (lf 6715398556030482104350) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5436465167) (lf 936833944174329870) (lf 5436465167) (lf 5436465167)) (node (lf 139104664576213) (lf 90163174998048) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99516071190675) (lf 918829992434565166) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308953267) (lf 1135024765116842070) (lf 16308953267) (lf 16308953267)) (node (lf 53332287332377) (lf 137999849750566) (lf 53332287332377) (lf 53332287332377)) (node (lf 3350935) (lf 8707836071577133973542) (lf 3350935) (lf 3350935))) (node (node (lf 48929945329673) (lf 6420169582758764707864) (lf 48929945329673) (lf 48929945329673)) (node (lf 11511056563710617616408) (lf 112162266251316) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6376054815) (lf 675614714117668872) (lf 6376054815) (lf 6376054815)) (lf 3211569))) (node (node (node (lf 303109) (lf 3309935) (lf 303109) (lf 303109)) (node (lf 1368227) (lf 783718704608559132) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 138553498501216) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 81367081943060) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980775231620) (lf 107213659291678) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055082509) (lf 8265006123018195828766) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843409) (lf 1062934734143586324) (lf 1843409) (lf 1843409)) (node (lf 135805928259798) (lf 129749620228128) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 7822230220957885309060) (lf 1135006073083625524) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702591025331) (lf 11543314476) (lf 134702591025331) (lf 134702591025331)) (node (lf 778333) (lf 127553751547952) (lf 778333) (lf 778333)) (node (lf 3178765) (lf 1099008059235991600) (lf 3178765) (lf 3178765))) (node (node (lf 101715094446217) (lf 86871619387416) (lf 101715094446217) (lf 101715094446217)) (node (lf 417835) (lf 105565330604086) (lf 417835) (lf 417835)) (node (lf 123709958095064) (lf 7674593206973476683784) (lf 123709958095064) (lf 123709958095064)) (lf 3359035))) (node (node (node (lf 2617434119) (lf 878287699444989976) (lf 2617434119) (lf 2617434119)) (node (lf 8412526037914533249156) (lf 98966515908636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 598025) (lf 1130522262853320712) (lf 598025) (lf 598025)) (node (lf 15906480301) (lf 1098959680723877908) (lf 15906480301) (lf 15906480301))) (node (node (lf 783713206178758790) (lf 98967321215011) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1062952877763674252) (lf 94569274867756) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726248130400632852) (lf 1130534358420930582) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958569) (lf 1108004263508508704) (lf 958569) (lf 958569))) (node (node (lf 87421443301511) (lf 1135014321366990912) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772698647) (lf 100067235512366) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826971) (lf 972891879123910736) (lf 1826971) (lf 1826971)) (node (lf 3490073) (lf 9076861048134287851600) (lf 3490073) (lf 3490073))) (node (node (lf 1286173) (lf 7084333434206809341976) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 1135012667535720512) (lf 1400987) (lf 1400987)) (node (lf 1892547) (lf 8781623031379431981064) (lf 1892547) (lf 1892547)) (lf 3211591))) (node (node (node (lf 1188989885655097348) (lf 954852741401444376) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 8486322021408760414342) (lf 8265096193911231774748) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241787981) (lf 828747552983023628) (lf 6241787981) (lf 6241787981)) (node (lf 15973843176) (lf 972859988789952534) (lf 15973843176) (lf 15973843176))) (node (node (lf 10134659219) (lf 878300894926897196) (lf 10134659219) (lf 10134659219)) (node (lf 1071961176664260774) (lf 918839888374759488) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804653084887) (lf 138004682096672) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566573) (lf 8781587017975575740452) (lf 8389566573) (lf 8389566573))) (node (node (lf 7896026205551422750854) (lf 13691805772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 138550143057966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369885) (lf 1099008061853302892) (lf 8389369885) (lf 8389369885)) (lf 3178789)) (node (node (lf 8117414155484147122316) (lf 8264961083723387158552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980123837) (lf 1008918473160097864) (lf 16980123837) (lf 16980123837)) (node (lf 7852564517) (lf 8707601870102859120652) (lf 7852564517) (lf 7852564517)) (lf 3342675))))) (node (node (node (node (node (lf 155659) (lf 3539285) (lf 155659) (lf 155659)) (node (lf 86440483642843358226989070) (lf 7896071238244798824472) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 16980091053) (lf 1008922871206674504) (lf 16980091053) (lf 16980091053)) (node (lf 16443613413) (lf 9002947933666353479692) (lf 16443613413) (lf 16443613413))) (node (node (lf 11342520453) (lf 10939990040) (lf 11342520453) (lf 11342520453)) (node (lf 101716168335497) (lf 138548935098396) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886871693) (lf 1130531059214909452) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577896691) (lf 747680004737122326) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 918828892922937388) (lf 1220629) (lf 1220629)) (node (lf 1369129474381430828) (lf 11274928200) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1108007568553951382) (lf 747687708499165220) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1139548161054572732) (lf 9003056033251550101540) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 48929945346069) (lf 14228676692) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 864790089333997620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804045) (lf 1108016360619688046) (lf 14832804045) (lf 14832804045)) (lf 3162407))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 53330676293663) (lf 138548666662936) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221944865) (lf 14362001486) (lf 35738221944865) (lf 35738221944865)) (node (lf 16040911015) (lf 972855590743572494) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797121270128132100) (lf 107212853280796) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11611234443) (lf 7822230222052832739358) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 1071941932995690510) (lf 1712209) (lf 1712209)) (node (lf 1135041812513980628) (lf 1098968476816801824) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117108525703317) (lf 11678277678) (lf 117108525703317) (lf 117108525703317)) (node (lf 29140480991253) (lf 783720898397323308) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288921) (lf 1044926383417786406) (lf 6510288921) (lf 6510288921)) (node (lf 3383707) (lf 1107986671322202160) (lf 3383707) (lf 3383707))) (node (node (lf 48932092846089) (lf 8264843990133075312664) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288719513) (lf 9298113875234985246772) (lf 106115288719513) (lf 106115288719513)) (node (lf 123160269340830) (lf 738665108095631368) (lf 123160269340830) (lf 123160269340830)) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 55528894341157) (lf 954855490448949276) (lf 55528894341157) (lf 55528894341157)) (node (lf 1459221259950292996) (lf 698136016694919176) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1941613) (lf 1062930883167911956) (lf 1941613) (lf 1941613))) (node (node (lf 25840603750407) (lf 878307491057238046) (lf 25840603750407) (lf 25840603750407)) (node (lf 90673421238059478307651620) (lf 9298077834343338311710) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16309199059) (lf 747682760361295894) (lf 16309199059) (lf 16309199059)) (node (lf 1112522164304265398) (lf 972878680487821344) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47832447000599) (lf 1008906383028650038) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702591025301) (lf 11543363628) (lf 134702591025301) (lf 134702591025301)) (node (lf 1007699) (lf 138005084799024) (lf 1007699) (lf 1007699)) (node (lf 3211535) (lf 9076734934150581715000) (lf 3211535) (lf 3211535))) (node (node (lf 972861642219094152) (lf 92369177870360) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548467) (lf 112162400469046) (lf 1548467) (lf 1548467)) (node (lf 827427) (lf 1107960283043069960) (lf 827427) (lf 827427)) (lf 3522875))) (node (node (node (lf 11208302727) (lf 774708756306296856) (lf 11208302727) (lf 11208302727)) (node (lf 10847144912192639614982) (lf 7896071240443822080028) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7047094345) (lf 1130534357481406472) (lf 7047094345) (lf 7047094345)) (node (lf 61030076637231) (lf 9002947938064399990804) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 9530605704) (lf 11275624520) (lf 9530605704) (lf 9530605704)) (node (lf 34637904994343) (lf 95668786495534) (lf 34637904994343) (lf 34637904994343)) (node (lf 990910679573217428) (lf 10402267168) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7852466233) (lf 7674593222366639472676) (lf 7852466233) (lf 7852466233))) (node (node (lf 100615985488019) (lf 13086867528) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307581975) (lf 95662746697774) (lf 34638307581975) (lf 34638307581975)) (node (lf 1663131) (lf 1071971070926241872) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 8781713147352444665944) (lf 3490077) (lf 3490077))) (node (node (lf 51129505521677) (lf 7084360455804573614104) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362575917) (lf 112163071557696) (lf 4362575917) (lf 4362575917)) (node (lf 1990851) (lf 666609712812425228) (lf 1990851) (lf 1990851)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 86441664369572064459407374) (lf 83568118792216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 1135024762163740744) (lf 4362592303) (lf 4362592303)) (node (lf 7449944167) (lf 9076861010750892507148) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 92369916755996) (lf 1138699) (lf 1138699)) (node (lf 128105521160357) (lf 92369580523550) (lf 128105521160357) (lf 128105521160357)) (node (lf 1062963875027697804) (lf 698140415144149006) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007157) (lf 9076626829067826954262) (lf 2007157) (lf 2007157))) (node (node (lf 29139004497941) (lf 1135001675037114412) (lf 29139004497941) (lf 29139004497941)) (node (lf 167130062790702) (lf 138549740404808) (lf 167130062790702) (lf 167130062790702)) (node (lf 5973401685) (lf 936838892849070116) (lf 5973401685) (lf 5973401685)) (node (lf 1024065) (lf 828753594659766310) (lf 1024065) (lf 1024065))) (node (node (lf 31337759301641) (lf 15033720928) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655861) (lf 105565196386356) (lf 3825655861) (lf 3825655861)) (node (lf 14832738461) (lf 666607513789169672) (lf 14832738461) (lf 14832738461)) (lf 3309863))) (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293657) (lf 711654507863588892) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362477601) (lf 117661971955796) (lf 4362477601) (lf 4362477601)) (node (lf 15638257833) (lf 8781623034677966864398) (lf 15638257833) (lf 15638257833))) (node (node (lf 95118293049483) (lf 963859940924637212) (lf 95118293049483) (lf 95118293049483)) (node (lf 8633859947400709554314) (lf 819741998834958366) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750395977) (lf 1130494775867523092) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135041811574325428) (lf 972868784883023904) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 99516339626117) (lf 98966985834548) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864341) (lf 7527091331768779194412) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709622509721) (lf 1130534359494672422) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260681) (lf 1098992666072973360) (lf 3260681) (lf 3260681))) (node (node (lf 84628054252200188107194376) (lf 6420178589958019465240) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 101716973658265) (lf 117659824472116) (lf 101716973658265) (lf 101716973658265)) (node (lf 53332287299617) (lf 972852292208558088) (lf 53332287299617) (lf 53332287299617)) (lf 3359031))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 9297942725255005323292) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1468220762757857286) (lf 1130494775062216712) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 13429788191944442740780) (lf 7674584206371291693076) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 9961593105863866925062) (lf 1134996726899245086) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 130303739125901) (lf 9298113863140357341214) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309182611) (lf 137998776008726) (lf 16309182611) (lf 16309182611)) (node (lf 7986913337) (lf 972891874627551264) (lf 7986913337) (lf 7986913337))) (node (node (lf 84022336846697872777953286) (lf 107215269199936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424759972) (lf 138550008840236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810643) (lf 1130522266074546232) (lf 1810643) (lf 1810643)) (node (lf 3522835) (lf 9076861034940148318264) (lf 3522835) (lf 3522835))) (node (node (lf 253979) (lf 6715389545532692463640) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 117659958689846) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 8560226073697495678984) (lf 1892581) (lf 1892581)) (lf 3547567))) (node (node (node (lf 747680011046158471) (lf 878300893584719896) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 127005338443943) (lf 963856087936204828) (lf 127005338443943) (lf 127005338443943)) (node (lf 5302231115) (lf 698139315498287116) (lf 5302231115) (lf 5302231115)) (node (lf 16040943791) (lf 9003074038853966594068) (lf 16040943791) (lf 16040943791))) (node (node (lf 13959807112) (lf 123156577935456) (lf 13959807112) (lf 13959807112)) (node (lf 61026184060943) (lf 954862088324022324) (lf 61026184060943) (lf 61026184060943)) (node (lf 1098999269854716052) (lf 114359611818016) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 7047159865) (lf 972867685371478052) (lf 7047159865) (lf 7047159865))) (node (node (lf 118208171532423) (lf 138551552344136) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015777091751) (lf 112161863598126) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389402717) (lf 1062977065811017832) (lf 8389402717) (lf 8389402717)) (node (lf 3440927) (lf 9076870070726705397868) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663781805736280076) (lf 7822230218754297856024) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107765) (lf 9298113881832055013440) (lf 8389107765) (lf 8389107765)) (node (lf 7315726437) (lf 738667307118886924) (lf 7315726437) (lf 7315726437)) (lf 3539277)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 999903581552459926) (lf 112160387203096) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228243487) (lf 16912449608) (lf 4228243487) (lf 4228243487)) (node (lf 7449927719) (lf 78068547059726) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 783715955829489692) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962468516) (lf 7527046288075924013086) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436465227) (lf 1130494775464869902) (lf 5436465227) (lf 5436465227)) (node (lf 7852564533) (lf 9076770944255903072278) (lf 7852564533) (lf 7852564533))) (node (node (lf 46732801187861) (lf 878307492130979886) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282405043) (lf 1008922876038611028) (lf 12282405043) (lf 12282405043)) (node (lf 5973401625) (lf 1062939682415673380) (lf 5973401625) (lf 5973401625)) (node (lf 3219847) (lf 7969822193439333613606) (lf 3219847) (lf 3219847))) (node (node (lf 31338296188949) (lf 5829873772398985314328) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362543157) (lf 1135006070465953844) (lf 4362543157) (lf 4362543157)) (node (lf 6510338127) (lf 9002677715489687502856) (lf 6510338127) (lf 6510338127)) (lf 3457325))) (node (node (node (lf 106501) (lf 3309933) (lf 106501) (lf 106501)) (node (lf 303139) (lf 9297870667660967264284) (lf 303139) (lf 303139)) (node (lf 12953567420) (lf 9298167937122211463254) (lf 12953567420) (lf 12953567420)) (node (lf 7449976939) (lf 9002686729286012026900) (lf 7449976939) (lf 7449976939))) (node (node (lf 11611119757) (lf 10940022812) (lf 11611119757) (lf 11611119757)) (node (lf 59926672416811) (lf 864777994706092062) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101206733) (lf 936833944576983060) (lf 15101206733) (lf 15101206733)) (node (lf 13798700558169410289718) (lf 114354578391072) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7822122132367603810436) (lf 954862087988478004) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025196665124454420) (lf 105564659515436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311374647448) (lf 114359611818032) (lf 119311374647448) (lf 119311374647448)) (node (lf 3457291) (lf 1098997064119550000) (lf 3457291) (lf 3457291))) (node (node (lf 101715094462601) (lf 711652309242986520) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495894168) (lf 864791188845625398) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 123710025179345) (lf 7674584199774221926408) (lf 123710025179345) (lf 123710025179345)) (lf 3211577))) (node (node (node (lf 1543626759) (lf 3539325) (lf 1543626759) (lf 1543626759)) (node (lf 6641602578041397330052) (lf 7527082315773431414812) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 663625) (lf 1130504670667014152) (lf 663625) (lf 663625)) (node (lf 15906676909) (lf 936830091722620948) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671480967) (lf 107213927809068) (lf 10671480967) (lf 10671480967)) (node (lf 846771849111306380) (lf 123155906297886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5973385237) (lf 1130531059885998102) (lf 5973385237) (lf 5973385237)) (node (lf 7986815065) (lf 1098992666072973344) (lf 7986815065) (lf 7986815065))) (node (node (lf 87421443301523) (lf 963875884313002048) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424645268) (lf 819750794927980590) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827027) (lf 1130534360702631992) (lf 1827027) (lf 1827027)) (node (lf 3375385) (lf 9003056057440805912656) (lf 3375385) (lf 3375385))) (node (node (lf 1302683) (lf 94568200896536) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 105558351347776) (lf 1466539) (lf 1466539)) (node (lf 1876131) (lf 9076734907762302648328) (lf 1876131) (lf 1876131)) (lf 3293509))) (node (node (node (lf 1188989884648439812) (lf 89620398800920) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 6715398561535624495238) (lf 7822338307344378200092) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679437) (lf 747682759690207244) (lf 1679437) (lf 1679437)) (node (lf 16040960209) (lf 82466593570838) (lf 16040960209) (lf 16040960209))) (node (node (lf 3422740499) (lf 783720904101576748) (lf 3422740499) (lf 3422740499)) (node (lf 131404458746023) (lf 100066833055798) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839151127) (lf 138004279394336) (lf 5839151127) (lf 5839151127)) (node (lf 2056435) (lf 7969930278730879074340) (lf 2056435) (lf 2056435))) (node (node (lf 7896026205551489900690) (lf 954875284275494988) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 100617327796375) (lf 116559910174766) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820701) (lf 1130537662458789992) (lf 6241820701) (lf 6241820701)) (lf 3178785)) (node (node (lf 990878240020267148) (lf 819738699897421848) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559221) (lf 123158187999296) (lf 12953559221) (lf 12953559221)) (node (lf 893029) (lf 1062926485121400844) (lf 893029) (lf 893029)) (lf 3178833)))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 35736342749213) (lf 116558433779736) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819292335) (lf 117661435084876) (lf 12819292335) (lf 12819292335)) (node (lf 16040927463) (lf 6125057700878335901710) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 819744752848519196) (lf 1155085) (lf 1155085)) (node (lf 1044936279962452104) (lf 783713201815928862) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7449731147) (lf 1130522263255973902) (lf 7449731147) (lf 7449731147)) (node (lf 139104664576181) (lf 828752495148040224) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108257235091) (lf 918841538044854318) (lf 117108257235091) (lf 117108257235091)) (node (lf 16308920467) (lf 14362673238) (lf 16308920467) (lf 16308920467)) (node (lf 5973385289) (lf 1130504672680280102) (lf 5973385289) (lf 5973385289)) (node (lf 3449251) (lf 8781623047872106397734) (lf 3449251) (lf 3449251))) (node (node (lf 48932092846101) (lf 6715317487938654404632) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288719541) (lf 1135006070466002996) (lf 106115288719541) (lf 106115288719541)) (node (lf 6375989279) (lf 7674521149379438624776) (lf 6375989279) (lf 6375989279)) (lf 3244337))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (node (lf 1400995) (lf 810740302372831260) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 114359612170320) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 828743699054985236) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 774708756708950046) (lf 1171471) (lf 1171471)) (node (lf 59926672416805) (lf 105563719991326) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839167571) (lf 1071941933398343700) (lf 5839167571) (lf 5839167571)) (node (lf 135805928259766) (lf 130849266073632) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 7822338316140471222316) (lf 103916265447589) (lf 103916265447589)) (node (lf 761939) (lf 138004279394352) (lf 761939) (lf 761939)) (node (lf 3195149) (lf 1108015258624950320) (lf 3195149) (lf 3195149))) (node (node (lf 119307280490633) (lf 774711505085366296) (lf 119307280490633) (lf 119307280490633)) (node (lf 1007667) (lf 963870381587365942) (lf 1007667) (lf 1007667)) (node (lf 123709958095056) (lf 7969741112153366380552) (lf 123709958095056) (lf 123709958095056)) (lf 3391803))) (node (node (node (lf 188423) (lf 734173610880778264) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 9297978754052024352796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 1044920334828765192) (lf 7047094345) (lf 7047094345)) (node (lf 139104127590573) (lf 7674674278363839266836) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9597722761) (lf 98967322124340) (lf 9597722761) (lf 9597722761)) (node (lf 1062952877763625100) (lf 918828893258481708) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311307530389) (lf 1130538756467507222) (lf 119311307530389) (lf 119311307530389)) (node (lf 958553) (lf 1108013059601661984) (lf 958553) (lf 958553))) (node (node (lf 100615985504407) (lf 12886237248) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424767508519) (lf 864786790799114286) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728715) (lf 1130522267685158992) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 9076897076931306881104) (lf 3375389) (lf 3375389))) (node (node (lf 18143888187405) (lf 783709902878392344) (lf 18143888187405) (lf 18143888187405)) (node (lf 2056363) (lf 12885491776) (lf 2056363) (lf 2056363)) (node (lf 1892515) (lf 9002983960264349253640) (lf 1892515) (lf 1892515)) (lf 3227975))) (node (node (node (lf 10268778631) (lf 963859940656201752) (lf 10268778631) (lf 10268778631)) (node (lf 8486322024707295297670) (lf 9298113862040845713436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315529805) (lf 936833944040112140) (lf 7315529805) (lf 7315529805)) (node (lf 15973843152) (lf 1062931982679539734) (lf 15973843152) (lf 15973843152))) (node (node (lf 12013707411) (lf 819749701120606252) (lf 12013707411) (lf 12013707411)) (node (lf 1071952929991475342) (lf 954868685393788992) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804250415255) (lf 135247849324571) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852565098911132447113276) (lf 9002947946860493013028) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1253401) (lf 116561319460942) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 7084369478396991160372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 1108015258624950299) (lf 15101305045) (lf 15101305045)) (lf 3195173)) (node (node (lf 1302559) (lf 100065759117336) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 1135019264605519944) (lf 12685058221) (lf 12685058221)) (node (lf 827429) (lf 9002749775282748817420) (lf 827429) (lf 827429)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p26647 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x206c3f2878f0c6a0d6435a8ee720ea3bcc1b983711e024124742507580aa3be401880770e661f243f290751d0a41240c78731103618d43dd872b10961f4c841508588520e72841cf011df20d6477690818dc210ac77f839d0c061a1c19190790d5941d602a803100ee1cc440d878f0c6a0d6435a8ee70f4241d483fc6d51e011ad611c861d04cd18d602a803100ee1cc440d87a10e661f243f280710c6a3a148248f010d6a3b9c30e863988a613c436046358e62206c3d08729109241fc77981bb0c7218d4773863b8c463f6a31cc73110361e843c787330f921f94395884b0e2a2094686862120ea13fc77386c302f208e430e90150d0a03cc2e6845304ca3bb400486370c7218ec2cd82e9094a1fc4078884f013e1cd4049507fa0fe3c0430c8ff51dce3bb483b8623047a09fe776827f05c20c3a83fc62109fe1b0c83ec68720f71b8477f507989a2112283bc4291d41030e0a7800903fe023c06180dd1c411ad6311823d04fa09fc14482e11dda1ad477950758c4608f47ed837b1de609fc839c2e11dda1ad6215830e8c6b3c0430e82390e561ccc398884b0f92206c41287e50f1e114c13382650d6a0b842e686350c6e3bf430f8672a0a700c403b500f8472063c1ae900f00f5414602a8ef70dda3bcc8288ee7047a188c1448fdb04fa3a141b981911e0201ec7fc9068a0a33bdc829862100aa414403d87330e621f2440d87e50f1e41bc34386df8dbe3bfa838c2e904c941be11c861d04ce114c1ac84f10d8541b617080dca0a73bdc02a8f0120d21f6c424872920a541ae3f1905d04c941a630c84f308a5419e3ed818f10921ca403c5065901a1f72831c6dd1dfd418627183470275417e3688f00a0bb206c3c7505b82fe070c0de8ef71c9e13d407a8150a0b3156424550578c4a1b1c82ac5e10ce5414e03d905183463a82827c2eb04c914162f086a68a07140c2ab8504a09b135c224435780be116c27c904906ae054a825c18b1d4140ce0c48ea08fc30da4819415188a605441abc3570fc1412630c84f908a5411e03c904590361cc2821c1b9070b0194046438387060f3c1c250418c0618ca819c239206540fe11c82e904ca032c81ec78b2077210c3a45039801e002c0b95037801605d281ac23904ca403403c50338c260174133435790761d521a9c357078e0d4a818c57f0b4216ea817c17b1c7e0674763417b8336069c721417782f6005c0bb4db39b1e36cc1988da6a05b08ec02382568d5f03f409a46ab8d5e174c355479790821e5a5f7c6950d322fba3ccc7cf0f3108662d18218a0571084211827ea053107c1be50278bd2009a812c0fd02e9408e3e4882e849708dc01a82c30495408607e813a8d8b18f433146c18d82176c362501f883a10da7ccc1d71f3215a2091c123203d170e1e483d1086d17062e1854d0b811f1e1e187cf0f8d1ece42387b2a03f162c7b9501d8d7e1af41bd850083f707540fd44c7898e1a32153c23f054e009a7fec0551ff9406e7bb83b1026940661af8266a02f106c21950158c3a1142805c02f2015404e0308452a02308f431385eaa01f099c806cf810e51402e11b846100a6092c804c0770eff1dfc803c84b0e551e7e421879ea00b18b413290039f0220a2800c8490f353fde7fa8ff700ed3ffe7f887f69ffb11447fdc0771ff31f6c7fbc8490e51200e42388029feb08e43c387db04ce1acc2294ff38efa3fc642487da9fdf15542b3848c9fdb08dc1254a2f94c628bc11189a28d131bdc3444feb8be6119c22346898d1215a27f4c6a50e0d3f9e07e81369f0b10847c24fe5839e10540a1820a9fc7073c20b80c904193f86350869d0bd5085e0eb82169fbf13ec7eec71f0edd1c262c68708827b1bd438387090d0e181c2f541398272003c09e443b8476010c3058345051a097221cc43b078a10e238bc0090e2e1c523adc8470eb53f6e11e8371051209f27ecc5f504953f5e2718534863b0c741f04fd5862e0dfa7e9c01d02e93f4607e81788f7320ec3dc4fcf854a0b5a653cca9194e15a27e6c81b0fad3f2e425877e9f931a1c3614fc181fe0f823c2c049069604ea38ec71d0f0902760ed809c8ed73f043b54fc78c5209f27e2c23d04fd3f0e07e81729f83216440e41318262048c013412b823e04ac0134fbf854a0c020fcc58b03f13ece0ea8fb29f7b0fec21b4fbb8cb60b727dcc7d50e83210c3a04fb787fa10da7d8c1d51f6120d642188348f5b1a1c35347258e4a1eb27dac6f50e11203642587d28fe71d8440f47218e421fca3cac84f0f291c7e38f880a8f6b203441187b49f5307547d44fb38b1e3ec61fd81fa9f5f1f5c40d87829f5b1e9c42387629f5316447d44fab8fa6212c4154fa9881207ea7d3c7a7108e214242ac72310a93e9631286be9f470eb47ba4fa1847e09041f04f9f854a0b727cec40d1f0d3e6e3e68761909e1d827ccc103042d1e9642787a49f2f10f421f85689f2b0c5419a4f938d0e1aaa7c8c50f097e13727c7c4bf09f53e3618b82a507fe0f827c5c1cd0afa07b2404c401024a3dca393c727101213ea7c4c1fb03ee100409d4f87862a0daa0e4c3a903913e160eb815f042d3e0e3be8f8190921e1a7bfc0fd004d3df60eb821889d313142744f7b8f963de642c876a8ee7208c3b94f7787563dd61fb84328ecf0ffc16c47238e461d9a0fcc1d5024e07e27b9c1d503f1) (q (ReplayFast.packedGroup 6 0x1bc36f86b50296035c4d946df82fe41cc773861d1b6e403c02690910376058c0d98ef71c9e00b403a87330f921f942298fdb0dbd42468398ee71b6e403c026817f006201d4742861d0e661cc43e4881b0fca1e3c82484531e0213c431090910d6a0d6436185d30c65171e30185c6a1233a1439987c90fca4124780861d08a613c41d486c0a097108c109500fa01e019c0328e851de6412c7738ef31d0a0d748489094a0f3209483c50a38c2a128c228500fa01e01a4077500f9d0a36dc779804d2146187480750a3a0e63b9a84dc35d0d6941ce03580ee89df06c404644eb89d6153c2774a4580c241ca13fc3f905ad08661008e20806709fc6db8ef9043200cc84d8e8502fe0a4c04680411c9e291477b81991d41291631d8ee70526023401f8dfb0082393c007861d00c2343c75081df2146114c3f1881b0f1e42941ac83b5076e0fdc0fa8a44a14b018435a50a389e214e429b81750afe42762d185bea13705fc149808d0082393c80cc1811d4100ce77c827f1b6e00cc10c4fdb89e213cc78086211f910c3602d84f50402114c0a887df000e210c3a480ca80670a4c0198e85036e0234020803f203100ce149830d1dce18740308fdb1bf600cc04680412033393c6fd8d0f1d4240640ef8ef71346135c0fb858b142140667278dfb1a1e3a840ef89a303ee162c2c2853a8067070c0de8ef71c9e3a8427a80f50066077c22987dd10961d4426b81189fb700fc06f808d1d423884100905a861b08f4311827d20820dcc80c42199de60c3410c8fdaa12719d477d4fdb82fe02340208e4f032e3a8210cc28b1dce086477646db9fee114a10cc17f1de6343c043904b0db63a1410c8ea1032e06947278ef7104a03f429d8fe70b0a3e2236dc06102fe412c74282191bf63a840cb81a51c9e3bdc07e86db0eef1ad403d83591fb63c0236dc61d00c21e243c8884b0f921f4c3f2845309e214dc01b907884331874030823902fe343c06f8ea11c42065c0d282e91c9e3bdc13280fd0f221f243f2845309e214e4812817908420862186c30d0bda1b6c3bb503b88a2033c81d87de8eef3bcc319862120fd1b6e8488e8505163b9c849909a861b3bcc3bb830d1d0a427436d50a18b1607da36dc6db010a271a84fc6cf1dfd42761458ee7213737ec7768ef3010e022c84d8e211d4210a4500909d079e0f14108841913ee3f0c1c7834d13d142767798eed1d4210a450084331eee0fec4d186af03be393a84dc61d00c208e4174809104ca40fc3c4879103fe212c3e487150fca114c278902502ea393c079803300110c36779813f21220c34773835d212b3a847798eed08522bd484a8afa861b42443bb8dfb1de600dc311823d04f60b8431986011df6120c22387d710361e8477682c120ee0c32848c13f1de60a2c773835d1dda3bcc04589f71d4242542148a008eef00fc77990910eee3a1484986daa13309941879001a0021e1a36dd0430db63bdc78086e70c42410477f509381163bcc7768ea108523b9c50080df1c420ba44ef841b08660f2417d47779dce18740308ef31ff20d7478086b50c421e443c387c910921f943bb845309e213d477b9093212f18cc2e986bca1273a847798eed0852424a84ac41906fa0f1c21950938116037c29c8e210b5208041195091807e08f4145862304fa4244742837b1e021b6e82186db1ded4246311828b047a09f413d841f1d4204fc68780df1c42084c1008a8ea11b0d74133482589c62092845c4ff06ea05da83dc34709c61ab2839d0691fee01ee11c807aa0df18dc326505d8bba177c0134ff986d2412435a8ff7a0ba1f8a7edc4ff02f1171e26d8efe84ff3be42e3827e904b17ec77f46359ff200022e3c5c500aa3fdc31a8055211600c403b88251dce171c77648259e02015401880770e661f243f290491d0a3f6c3ddc6d51de518d631a87bb1ded171e2e385c50e62206c3c7826505d642323ddc055006217ec03b906f1dfd18d602a908b0b8e17140188ffd00ee1cac39987310e52212c3e4881b10921c543f2878f0f761e843a9845309e22094773863504c9209611e8825047a41ec839827aa0f700c4776907b0bda171c34386c306b209ac1bd8e85031e030c07a8e4f09c61ab4191908f88560e727fbc6230c423b9c78080311fed422e2fb8efaa0df1a1c2e287330e621f2440d87e50f1e114c83784f109ea422c77350898ab216fa840c23d04f941f68038074a0eb41d477950199dfe1b24780407d9c9e0654750407b8c364062000c07b000201f2412cef305121a161b9827c8ccf00c422446358cea422477e427f9df218d413f8ef320fa3b9c018861d04720154840826500ee3ff439587330e52212c3e48849104a1f947fa8f010c4241bc34285cd0cce423633a8efca1030154376c6ed0f0d41f602a823d0c463f6c1448e8504fa0dcc78090491fa31f6c376c8490e52414a13fc055006201dc39987310e521f2440d88490fca1e3c13f8ee70c3a3fd4780862120fa41ba13fc0550dda3bdc01880770e62206c3d087bb0e56212c3e9823d0c463f441ac839104fd3f4683f8eed00624234840817f031e066c7428e4f09fe3f42846c0311dda0dec742818f2101422e361837b1d0942261758eeca10f1d843b65083855a0f82803d0070fa541d63768ef6a0a3080475046359df63be402a9051006201dc39987310f92) (ReplayFast.packedGroup 6 0x343c3658eff04fa3a1407a84f902a20d5c1ac8277076a0edc1fb833d08360f8475082f3043109f6001807d050e019c3348f010d963bfc0e1823d1a26343c1b8827704fa0ed41db862707ee0cf420d8efd07c20bcc71084a314310c3601d87890f22212c3e487d30fca111c224845308a2136426a859b08de152c18684fa86f708f41bd8fc6901708f4815821290030d8427c8bbe8daf1b5c77b4669847a19a21bcc3791df91f7e40f87bb909e20023aacf9b08611d4626d844884cf08e4133474d8472184c84647498472428c178906a80fb01f47764379800618941bc474580061bac779407d80fa1ba400147358472413a398c54b061b202c423881282ab184c7ed41038be6183c316407d9dee0c3474281191de601f477381551b6e040c02a800308c6414c02a800308c618443988729103621243c78ff50d6a3f6c78083591c421ddc1da83b704221a161fb84368cd318a4342407d82323bcc6db830d00fa3a12186cdb7206605546db800308c6040c4e341559b6e015400184630c2234340bf830d08a611442cd81550e561ccc398884b0f92206c38a882f0f1e19a4773823904ca3f6c17582e302323bcc0e081bb1c9e3a1401680f501e2002404f8473094a024c3f8884f0e6919a6001861108a613c408c8ef303763a1427c8f010c520dcc7e4862d0be23bfa0aac17f0006118c00041198dd6000a081c0030c560a7c08c8e85053236dc03ec0550006118c308837100da040c03e84f11fa2114a03ec1bb02f203f403e410380aa000c231861106e206ec036830d13ee114c27886b302aa14e429b81791e0215fc08186291f9213b208ccdb72066046231ac6d10005137e39990230c5904666db80030c560a7c14c811906b2137a2e5d0230e65137e02880030c22118c186904908a63c04278862906f33f2483141558382055429b430d8006118c31a41558006118c2688825006241f42244119861a393c07a802d00a2000c308846302aa01e41d783b107521cac39987291d422edc5c0884b0f9221243a887e50ea64124229814f1e0213c410f86291f92046434c8efe861b07040aac0510006118c4fb83731e0218d4824404d837a0c32019c4df0ad1000e019804d1df20de46db806500ce018c7428ee71c4208e430e80030c3e188477e8f0105e2128c27c83690b95000e77683791b6e19a477c8003052618cc2e9803300c638840338ee700ca3a1402681550e8a0da4780474586b21afa0aac2e90c3a08e4134878b0f1a210c41d87490eaa3a84100815501951ade174861d0472128c35b8839107e210c3e487df0f161d3422a826902960342334ceed0cd23bca35bc4a30cdb18dc335466980660de46db804d00ca3a140338ee721361e1c424879b00c61eea327c84b1065172e134806f9fee1152019c003006601bc22c8ef6830b21243a24153908620e2037c0031df2343c776806f0526070c197808d1c9e003c01f8dfb030a1834311861f0c423b9c77e8f0104720bac0a980611d0a3a8407681df0c9e09a43c887c9107e2114334866d0b96113435b47d7858217dc241906e8c9f0d641da83b702e60fdc06d81f514a1054e11c805f01ea0da427c82690f1a20ec3aa901902a5061677c8633208217b43008eff1df60b0424181850fae206c41b86fd0c9d27be800830a8eef06ec845468b803a0372019c03320e9171e11c9098865f06fc186c041011906162f685c70076112a019c0331dce3bcc776861d00c208e41868e2105d209943c388490f360612186c03306f236dc19781b91dce3bcc7768ef90d1603f43bb878710921e6c186477780c21dda345c3791b6e0cbc7798ef920fe06e431084ff0a6e14e42bf86bd0d0e1a2c276415581a2001c2268154865f00cc77380611de63bb4742909b0f0e21243cd832f0f7738841748184865f3be40198ee700c23bcc7768e8521361e1c424879b06f236dc186c0df1d4237ec214830f06220bac16090931df9061683b830e806706140198ef6830b1164001403380663a141868ef90c4608f477983791b6e0a2c319827b04fa4104300841f1dfe3bec3dd808d008200fc72783531bf6171c1978483030a27bc80789ea8f773bfc7428e211dda3bcc68781bf1d42084c7278353040210a4197843915490c36186803380661eec78047bd90b21ef41e140339df2188c11e800306f609f41458032861b3be43118ef3061a3c041bc8db70516410484f437988ba000a186ceed1df2188c11e8ef300de0a2c319827b04fa410430082f306f23bfc77d830d008200fc72783531bf60b6c2e3832f09060b045948b2b201f161c24a430d9df2180477d8eff0baa3bb47798d0f011a037c06a81bf1bf60b6c0138e4f06a60b0408285c7065e1324595406f800600ce22e8db6800700cc77c900f00de019c77380631c423bb4174861d00ca3a140268ea100063bdc0c6830c80073bb47108ea11d0a0804174861d20a208e41498d0f20960604727800304d20d641b48f010c4218cc2e986be80071e243c8878b10961f2442187d30fca1d2422980cb09e2000c83c8536a09726cc82589dea0a3414482d406f9df200cc6db90731dce187403790711dd942461ff8354a0e301a4710804d0dda3f6e11c907080df36dc74290331b6e00c402680790e661cc43e4881b0fca1e3c03746df8d0e1af2037c04d1d0a41cc773861d08a6))) (q (q (ReplayFast.packedGroup 6 0xd641ce4eed807a17fc4068fcb209a11241268e7109a20c8c7769020903706dc7b48f5d08ca019440d8f21050e023240dcf3f10363db477dc293011908d621481a504693be679f89bf007a17fc7b482bd1fda1e043c187411f9a3bdc8268449088e39c4268848103623f9c7ae81dd01c6028c0488e309def11647b449bf84863da479f8041007e021c0428e711c1e030c15e89bf03323b82779c0610e6b187439a4eed836206dc7a7832b1ce111ae2358ea29dcf016417486130b8d0b4616882569a270a341488d129d4717fc7f68faf08913a86311860509ab420413d825d09aa096a742c18d1dc1393e1e882dc9c43010c12b4e1f8dd63db26fdc6dd1ee1344e6898f6c9b6f1bac7a74d138dde3d3a19ec03d08920934268833c9037184c40d4d118dc63dc2687c72b0e523f2c7c0824d1fda099413383eb064e0a842098705092b1ec41b5448f891e154424a42f38c3a0184175849b05e52d5e01d8b5690470be43f3c6271f89046607e81192049190617c87e689c3208c409403389c200ca167c3a70865025e1678641012d209620c84348fef00dc24084b10ff21fdc4068ff11049343618b834c977f18a413d42ad855a17aa565c20109f22b2a5c0d0650cd1025e04b82ae96e317dc04880370582029c7dc84468e8f0ba402c8091006e12040678747101a111c2e287ea96af135c2224ac1879207ea3a6c05d0e99201602c88049037206c0aa4aad8b02122a409c03710252a962fd844893ef27dc5608143177d27de0a3814515591b6e36d82669393284c41789b2934f271c5858145151d21660c589c88fd70ba43f5484f8c4218ca425c61f0c652126214843915f5211e1fd8f72908b107410948438c42425a420cb7102962d5a41fc6210dbd20ee18d81049073419422948338e721f52417c5a304291b5e36b878e904f12042234825888e171422848239f56205a40dd003102d206640b85f3007620ac4068448902b205431d415580b2055240bc5f30c5920567ff84b281a301641748265207a0342409c4811fd50d261a484e485e70bcc31d481188be3a8a407c5af1619202e0548026900b1ad430e82e905e51ff622b80028ff7168c7be47ed8b0a07da3f5c0cf207a0992179c7e505e609923f3c62704f51f8e50489bb043e269a3edc62920391ade02c86b68fa7016481f47cf80a640d23e4c1d51f1109a630982688f8b075c40547498c2a1d223e1c0531fb51f060308ff88f7f018484d47af846e3f620bdc1a102f51e9e37a8fe883db07340f64207839e081a106c1cf04191bfe37886fe849f08dc1274249846e0922126c237049907be0e681ee83e307340f841e9839a07a20f5c1cd03d51e461c58f9c841f073c107420b839e082a104c1cf0411098e11c826284cb08e413240fb8f9e03ea049c7cf01251dd63e787748ed31f3c3b4470390461c0a3c3c82310091dee41187ec8ebb208c3ae46cb8f921b2a399c7c90e651b5e40d86d68ea7206c3f1474b90361d2a3a1c81b0e851ba642086e88e9f21043f54745908e1e9a385c84f0e151c1642787048e7f213c3f3471390b21c4a39dc8590f5d1ce642187fa8e6f210c3bd471b90961cfa004c8490011173641385cc8a9720642a547199026152a38ac8150a951c4e407854a8e1720442a544c38ffa130a1e1c7c507851c263e083c28e0f1f0c1e147058f7e0f0a07dc74f01f5024e39d80928e071ce404946e98e6e024a004c71300111b5e38c80088d971c6c00446b58c3a018424e84508d1b0754850466980b6428a322c52b2061131e37b84c6849717e4125463b80c2405231ac6f50e1113662cf8fe2820b076408244758dee1a32157c23f055d09ee11e827a84f308f413c437b887a11d20fac1d503e907de0ea81f683fb07540fe425f8476097a12ec23b04b9096611d825884b708ec12d4277847a09da1bcc6f90c890d5e37a870686431bd4382430d8dea1c0a16fc2410641095e11d8256842b075c10a421b83ae086a109c1d704250b6e37a870a84fb01b41bd421980da18ea0a8c05b00c2387a001c00300c21364773414f82ae009a08cc0d3004d030e16d83c905bd01f62a583c306ae205a001c00308b6000c1868eed0006417c0a781191de6030c001861100fa054427f83751dce09a41bc40c38006116c742800309b23b9c2f980030186184413e87c90f221ad40a3821889b301f400181191de6054482f44d5883e3e321abc8230f890cf6191813a8187000c061830d8dd23bda0a8c067050e19a2061c0c30006046477986351e02054483142f38f921e420a8c07d037e010427183470d0e418409c8f9320f6009401184090b22173c2e8813c829f17cc00140c380061ba4001845b02a23b9c7278003029e3a1483180c31dd909f60018611105e18b2061cff91e0203d400186110d0e17cc01d80c306b209a477e86250d8613c410c4269847209a2061c0030be61844061862c829f393c09f814e84d30bac802414f800618442f9814f0433114c3f1881b105a18b20a7ceed0472000c30884f1029e1ad413283590d660bac1bc8f00829f000c2f986111a223434368830c818708e4001861100fa20ac414884b10921c543a987870fb600240a7826908a2030417080c300c638820a8c745000601f403382870cd23c0436b800308b601f43a281c3050e019c3348f01047a393c00186111a26) (ReplayFast.packedGroup 6 0x411441680571bca118c77fc6110c593be62f085d10d593bb60158ea1809e01da24fcea1208a20b424f4ea180ae379402a8ef900ae37947768ea09dfb00ac03b449f9df23dbc24f81031ed9032e065807889bf137c03b4ef980ae379424f84631ed93bb624f8f6d00ae37942318eec9def015c03b8de48e8f015c3a38de4859b0b341f04eed9ede127c7b6860f00ae379477680311ff93bb6251849b1c6203847ae449f80ae379422e849e9d4301dc0158e0e893f3dbc30a80571bca015479f8d7f1b0600c47fe8077093e128424d872b0e5220347e58f811fe21cd42298f211d423c2c2ff880f1d4711242238573097e12143a787149d43188c30282850c653a167858e1f850a3a82689c0571bca00a4017802d1e1639c4688c28f0c0a0d0c12e4ae380ae3794570c45d00ed29be2ff84469093185c0158848904f17fc41347eb8c2a00ac3f54a41862e0e024e9c7d90e6601da0d0c0571bca068477049c986ba2bd242cc5831f692126178882f80ee4034132481b8c2a1fae24d8ffc8ea318143194747832a3b82168c7511ee1034602b845d1bc9032e0c48ee080df0cfc168405780ae00fc065806f1e9e070c06886110c3a3db4790829300ce0232068c057007e032c0378f4f03863cfc3a38f6d0526039406f808d20863d747188ee100ce3a6424e820101a23c823a3c0571e7e17cc3a3806700c63c8471881551f0220a41a980e51eb91de6414862c8e8f015c01f80cb00de3d3c0e18f3f011a0a1c07280df1e423d7471880cd88be201202bc05700de3d3c1438f211e7e206c74c805d05263db4309828d1e16383c01a82bd0f5e1df47c08fdb1c623f2c41585f30fd5015e40d8e991c1e3cfc02b8f5d01c638c47708091040203340338f210c3a1f4a066c0571eba032c0378f4f03863b840718e3110363a647078f3f009a02347388043019a3c2a02bcf3f1c1e206c74c803709021de4718809100ae20bc0338f2108ae12743a3482f90363a6470780cb00de3d3c0e18f3f009a0234738804301ea3c2c11b82bd00121cf40534779819601bc7a781c310363a64031804d011a3b84738804303021de4785481b9c1e032c40d803700ca01bc7a78f3f009a410c73880431e16030c15e85ff101e1e043a0882f1eba038c7188ee10122077c051482f894e12042478ade903701bc7a78f3f051a0a4c1438f0b1eda3c842fa8613101e1df47e58f811056055471887eb81c63d741a9c45f0c5901be03780cb07123cfc1a987eb007e037c8218e31105e3b8421c8e990852080454647eb9c1e1fac7ae848f0902115c58243538fd63d7470f8f3f05220a2c0458f0b1e420d4c71880df1c1e030c77082bd0852123c3bc8481166a0e4c1cc8b29165e10647bb435390923cfc02c82e91dc210a42e3406f8fd63d740658e1f10923cfc40d8e31093a0d4c145808b1e4214e402c8fdb09e201ba1a9c3531dc11f162408b0486a7387c3f58f5d0196206c718849d10920e2479f8d851b0203b401f90431d322164100807f037e03447388f2103ca188c3e28f0b20820cac1a98a8a9037037c70780630fd63d740658e1f1e7e206c148808b1e1614ec15e803509a2115c751481b9c1e1fac7ae80cb1e7e0cbc40d8f0b01860af456e8ae1095a2b8a40dcee11c1e39c40ef8e1f0712032c6c28d810086079430285af04ba096c7908e9907060ffc1ae81f514811fae4e48f6f1e7e206c790884901ca038c7078e310122016425187ea939319e470f481b9c3e0a2c311881a937f111c7d5862c909321243088f6c9093183430e8f210516206e82086e11ee1203e01a82bd1fd91ede01d832b049916be0218291208516ae02e835d04cd1196305825c85cb188c82041e7862e107c1c04185825a13a20adc15b0209032e065818483270ba457340cb9ed211640658f0b03260a44021860504ba0ffc79f81e71c62018c06f808d1dc20b741e88fa305ca3d3c2148afa85cb383c770819307fe032c7858f69068606dc73881f51d32140c0ef84f514dd079e6c08d8501963c2c0f28f2103260a44021860504ba0ffc79f82e903ce3d740728f9f15cd08d603281b70119079e6c08d8501963c2c0f28f211ed2127477085af10290796148804300ce3a820c9c0cb1e163da468980cb1e16010c7b4825b0c0a182c6888f6c830b3db40658f0b1ed21b8c7b886ef08763d3a07ccfcb105618b2066c091057a00d402b823701ea077c05180090e79032e7b484591dc23da40658e7109ae0334045803d1e7e3a8c15e8e0f01ca3d7407c880e819703340de80ca81f33da473884d7161203de2bf84e70aae16ea066c2351d323da40668f5d1d0a1eda066c2351d32090c7b48f3f01ca383c0618ee1057a063477b89d2819708d474c803d0bfe08dc7b48f3f1afe360c7a7819308ca3d7407180e51c62383c77080570122080415e84291fda1df43c0818500121d0439b80cd019603e407b80a3014e08cc23782ed05ca079c0f285ab00f9119611a8e991ed23d3c0c98f3f08ca1edc04588491dc11ede7b48465046a3a643bc80df1c623b8410085af13911de625382431e7e383c061848f057a12044ea42359ed23cfc03289bf1df2383c06f80e51c623b847ae84650b5e206c7a78429034a3bb43bc87b7046a08cc0ee81ff1dfe39c40d88efc9dff00f42ff904d06561c763ec871d04993bf63578fc30646)) (q (ReplayFast.packedGroup 6 0x2ada46ec5a31f09214e110821f17b5208e1fe87848db7108c36d47cf821e07b23dacfa706691e4e0998f728f0b106c21b47398b0a211a38ac3150f79127e2d0849e8e0f0fac2b980a10dd3045c0f846db81b61fea345c57f0b7919061d88438893f14ac2de449781b60c02239c74f0ec90e76021808c86cf38b476d82011d290cfe429874f09090c9605b81fa859f1d843ac4233883208c61cf8f7483c309ac17d41b58b0a3ec20d0c58503f503d620c82ce81a317fc40740cb83624092037c6050086096a027c04f00e5015e0cd87b70efe0002003c0070c82015c30e8f2105123cfc07a81e080af08c406881a10f0a01bc36d8641000e02fc02b8de51afe360c0da8e991e7e1b8c0f082891e42032c11b872b0e523f2c7c08ff11fda4294228845305760acc1b3836302921c1c38b84730dd1078603780571bca1b6c06887850462068474c8f3f0dc6383c04a8243000e127c7a78295031e01ac17c807901ba1cb40ff80e10e6e3d7477084290b6608ca0dacf3f01eb127c03781e10e523e0439c872b1f96203407a8e7101fa01a411880d10342090c3c286db000e015c6f286e31c1e025402280dd064a06cc0af81b4846317fc0d041e181a21e1438a40f5867e127c03780070c8207847a782891e42187479f80d1034208dc3c286db017e015c6f28d7f1b0619e47ae80771ffa171c39587290e5a125c17182e71f021e7c8528311057a0aec11880f506c61c5c37487068463001c32081e11e9e0a24790861d01a21b6c3c280571bca01dc0d08d7f1b0617fc68741e181a206841218785093e01bc36d800700ae3794195819b00f21cbc3dc81e108563cfa0f0c389073a0d640dac5ad0529068602b8de508ba19040038f0b051e3d3c02b8de5034239c40cd806f050a3c8430e8f3f0f0a1b6c6bf8d831dee1f3c394872d05c20b8c1738f811fe21cdc3cf90a50f7e114c1ac835b1d3213c434581ff1dc210a411881df03c21c1c3cb82cb062106860378641000e0a14790861d1e7e0a3c7a787850db6015c6f2845d1dee1ca43968f811fe21cdc39c90a50f7e114c1ac8e9909e21a2c03481a101fa05e40ff81b51dc23da421485b104651e1602b80311bc91d1e0348f7e8e731b6c037849f05c20be479087218c3a099238ac6db1ded1b8e804880e8db7015c02a8de48c83015c6f2805500ae379401886408b5b01ac411442789c61e12049c47301261c0c3fa854b078612942d6842704651a2e034868b02f9190602b8de51eda118c77b8f6d0be63c022f8c5a5042d0cfe770842f1e7d001e0038f0b093e0cfc7b6861f0c8217f42f84641893e0cfc7b68f3f00de11f4790861d00ae379402980d1000e3c2c01786411eba01dc3948f8104ca0b8c1738ff108a642943958fcb1ffa125c11c80bf1afe360c805824d101e0aec18283150e120f0c57d87b30e0610e4004838902920daa320c679093d0cfe03780071e16127c23e8f2100ae3794029833e800f127c02b8de5000e118c2308f6d0cf23d722e4c04701e1001e24f80070b923db22f8d0411ee10b4626d8aa4805713c41ac86da800f015c6f2849f00de11f479080530e2a36dc0038e7105ee0d0c7b885f1006201e439586e3101a3da422481c10d32270a003cdb70e2a127c037847d1e42187402b8de500a600b403c872b0e523fc431d8453000e0d146fd40078b36015c6f2802d101a0b4424f806f08fa3c8402980bf0cca35fc6c1825d008e383c2f98449102600ac25f80070c811c5638a87471ce11c5617b8dfa8c8320340298239006217cc38b8449088e11cc2b984a50e421c522e4c61f0ea111f6035864080df034402b8de51c62013c01880770e523e040378f210c3a11f2259c7bd0f260b2223ecfdb1e7d11e6023825a86df1ed427d436da08a01da19ec5fd066201cc3bf824c8677012468843258bfe0cf2086c5a51ef900ae40680571bca00ac168871b04b20ac405185f30892045c08688dd0e2d0b462f6860b05a10bde024860b06960972176c03104f33e2403b406f80ae37947188f3f009e01bc176827885eb17d440742ed80ae3794236803105bf01dc822882d059b184440b427980ae3794027849f1afe360c7b68679050a0a247ae8f0b1e9e00bc2158ae30e561ca4396880d1f963fc43cf873906220c3c15982bb05da11a42ff8449049a111c192847d08f21f1c24e844f0966165425f854a80df38c479f849f00de3db433c8f5d04f23d3c02b8de5009e127402b8de508c2344c166807684f3015c6f2804f085609e40368e9908c212740c78001059b1cb439c84b30b663b8213cc0571bca127c3138d851b0209ec170830f0f4241145718029005e3a12037c6eb00ae379424f8627009e36146c08f4f059a09e484082f705ea005c005833f1e1601bc1f0833b05be174c12e42cd9e9e015c6f2849f009e36146c0837106de0db474c82cd05ea0f847c980291f3a3c2c02380491c1e39c4048846d0be603d403b872b208a1c5c41685c90c593e7602b833f1bc93e4e0378f4e9f1b1e7c185406f80ae3794027833f1e1601bc7c68e0e867f1844231833e859b0db41b7849f0c4e015c6f2804f04f6005400584630c220b34785833f805e17d426f42cd9b0a360419f8f8d1c1e01bc1664f8d8c22015c6f284631dda3e26822882d102d0cfe12b825b067e1744157c2af07c13dbe01880789e03) (ReplayFast.packedGroup 6 0x3242418c6c86870f2c1ee82dd05be07640ed8343004e34ac11d8d17191203443be8f8103b6075c30e80610e150d0e1e583dd05ba0b7c6958c890cca076c0eb80370c3a01841a18d17057a17fc7f687f10ef90d0e69580610c3a00dc2ea81db03ae096c12f83431ade0a44631845d00ee1ca43f8cf810e173f6c23dc26520da32921a1cd2b00c2187401b8c4107ba072c0ea83d308b617cc1a1904f1f9a1d4c224844710261144229857308f612fc2cd870b0fe2129405f82e905f6226405088f8a09f18743c7882d02aa0d4c65280e31ac90d0e22d862b1a56018401b8c63053a0d0c1a28077197a35f4395880d05a10b7e0ec81db047a009c2ea904f191200dc82d8d1704b60a0c1428c631ade11b402a82dea0b70af4829d0531ade17fc15e803711ae0a2c631903f88ba40fa829c45b1209413e2aa8567092640ac15f85f91212120c01e904f190a4146308845b01f21eba827c5550ace124c15f89092097120c23f867918fd40fe02a86e2a057175481582c109062422815c1d903aa31d42fb825b05020a0c1428c7d188a3214018846d00aa1844316882b105a2034822844900f213440bf819b026e31ba80ecc8b191217bc63c8c7700c2116c13448f783b2076c47c88f7004d206615f8c7486db076c0ec860f047a000401385d504b6116c141862d188a20b4018805506d900060218049188a31bc23688190c5a136c4168c8d208a182c000819b18fa0a047ba4fd9828a08223d3c58908061e9a7bac34504b13db605081ee9ebb09ac1d4829c9c6315c43e74dfb9f5201145db4de582d205bc0134dcf86961e62601c56d1eb92ff632986510bd52f6e34f86a30bd52f6621085a502e2085a5e0c5db0b9e1ab25c3c42102be084a5b4c5a502c208525afc5a502c2085a59dc42102da084a4b5c599157d04ce22e8dce824b2b140998223024a285219cc2bf0671214e13582fe8e4b09ac1dc433f810203ba165c4bf0a221372099c13317bd06d62bc833f1efd04960998ac5036a1c946f288530596089c5c3812512d63ea481886aa92d72cec0928b950d1e25ac04f80b9015202c45fe87990e1e304c2c88409176e07e4083811b180e009c2b98b0d00fe1c3c609839707ce0cdc5e08315066a1ea43cb874f1eda2ccc5af8b6901b203ba5dbc5912039049620081251ee616446fd4b878596214c11387ef1bf52d7e2538c0296670f9c182903e95f70f241e28e308fdf164420483568597214c1658bd5017212ec57d877b811603c2165c85316661dec16586470c922f743f4c5911ee91e66305825e8ef70fcc1f58bdd170e0ef62c8902a85972f6c2b6894d1666214c6f2904b17ba16442048fa9203a40ac0fc809f015202c4083811b170e2f640138bd7095611bc24287e90fde1dec3a288030f320b2c1ab868f1f110b2e03f81cf0a8e3f64165824315f60cdc5db8415062a0f0c19a82a107122d7c1368294866f0ea4138829485970b2c1de8336a0971c345ed430389562f5a17fc30307a20bfa818c1270d193f462008fd08e4b04cc56290310e4940fe15082c8a04b1964245472582661c945ef4c05897e1c4a403c5850b7d1c960da8ac514ea161425e900b2066073c2168b3d173230441f3859d202a102480e902503f2041c6008c0b0ae61a6425f850f09ba1ffc4038725066a0efc389846f180940f605c848ca06b181412f50338b0a2022818c21f17bd40ae092901ca04b29d4811c0b91f5140762048f72a0332f7c80ac70f182d403e05c81f68ee31d3c3b84e9b82963a6a805c5a10a5e16ea802c6950d323022801c3151d293ffe1d384389ff31c3460b4ff78d360cd27fac4cd02093fa61fe8fb48267360c0994fe380d609da7ecc68f06ad3f4609281f49f930fc4383869b0ed2215c7bf4c03890a11bc6014fb985660cca790c3f70f0904ce562813314ea087450a4133942a2b147dc83fb0b0a3dcc0998357097a3c82099c3fb0b0a3dcc25e84370b8216fc20c85a10a6e05dc4fb813309c61b045e18c171732304434a8fc78d663a6a7dccc15044a28527d9c38908713eae7bf885503e1127e2bf849e9f4f0eac21c4f9d8c16182416d4f9381723eca2a4c3350f461eac3de87870a9213727c4c51b09b93dfe32485790dfd3dd62048fb49ee310240fc4f6d8c8e3ed27b4c3a905293d7623784849e9f14dc79fc5a10b7d3c862df85c10b423c2e27185369e0312f42df41b5836a2b1277bc3f9086d3b861d2843294e30eb421c41b5836a29c45ef4ae3880e2b8a6bfc0b30156009a539c251052929c610f8d7f036a214c539840714e135fe5318d7e9d331c944034d7f844e087c6bf4a738e1e2b8c5394e95882a16740a586b3041e0dac742c7b30edd38c61368e3094c7101453144c989920412738c2751c63036417d4e0f8ed2201a538c70f14e5298e2c2832490a7214c531822714e135fe6bf8fa91bf71c3c6094de5929e089c4b641b59b0606d26dbc59f0192083a6c2c60904b9360e21c83b1162136061fc87849aff02dc5384d13897a1702096c12d06a1344634986951725343e03180dc836b06d450a4ae38b0628be32d8fb4836b05fc111821d044a06d45174ab781da03c416b8063073b0a341ce4aa58cba02ec16e4a2f945e2a942c28bda836b305453a80b703692a965528325145d2a961fc8405145f28bc5528229043e26ca552ca01043a)))) (q (q (ReplayFast.packedGroup 6 0x11b42f98ca51dda41144168efe84b311741ec8d170c0a32f4248872b0e521cbc4068f810f720b446be805508f634ac142862304b23dd484083231aa60d640cd908e88f7076c0eb861d0f8611ea248c05500ed0f660688783208a015457042df80a2060c03940898122029a000c2df07960f7416e824300020f6404482c10ace1554241849303ae2a5c0ea8a4b07960f4c625821f086e2cd21ecc0890aaa159c25242e588b633d2044c0290ace0f2c2aa83d9188a010c0208493103231d42488c850c3e0b9433c88f92082022414989d518fa0d341cc8b2885cb31bc63a83cb0aaa0f642b18c8d06aa13b417244918bee414216fc2df0002090c014849118da137c642861f08ba00a426f8c8500aa01dc3958729101a3f2c7c0864f0bde0a1463b861d1fb5193e63a85f90c9d17be014804918de0b448208c8c892300a42488c7f08c217ba327c8191fda31d22f7c05503b6075c06e82f918ee18743854491920e0be44098c7685bf0004121802905be015424884df1942241c17c8d270c3a1fd226fc0550bde118c30884de8923117432742df85be17e41218029207d0b7e00082c104860f2c1ee82dd0ace155433582df092201243028253051e124c41e904b079615547da81d514962ca42aa85631686243408b810f167e275427385310e1a2d02486cb2907a60f6465a86a9071e1a1c1bf8b2e907b15542b38493079607542b182db09da120c5948a4b16862cfc34d81171981124616083cb07ba0b742b38555090619e4248800308c22ce216fc3cb07ba0b742b3855509260b0416f466b800219ac0ed81d705f20372335c07101cd193e2418b7086db20dc7e6844685cb136c1988b2a80030f7400082e104860f2c16e82e50052193c1b68c45008620643358c748fe33f2c3ce464f8ace15546458c65094b0b0424984a485cb0004170824300520b9440c864f0cd717e47f686659f1a1e02172c3dd07a6000417e824307960b742b3855509260b92326c75310790b9602482e100520154332845d05c90db6160864c85cb01dc395872d101a1e7c18582c118de17dc1688c8d06da321414282e48ccb322c160848315be094c135828116522cbc1c78d548c9f206463a8d190c9b0c2c3ce864f0fad000600081db03ae183e06e80e684f3014c39a400187960f7416e8243000209e440c866518ea17e431b80291fda1e0441a879f0c9a23e4071860f18d919962aa85670486124c1e583dd05ba000440c84a48c1f0bbc18544a58906021c56f42799032346413c8c8b0ace155424982df89062b7a13cc5f91916092c3c18fcd191600a42b381d50aaa124c2418a4b088e112c22e8c650082022465f811113a9000612183cb07ba0b742b381d50aaa01242498001191632fc24182c11496077c67d41538c4609ea000c5550ace124c121804307960f7416e863704f20b7c62285f702a631dc13d860d0c46000464242df8582120c5a242798092010c014825304f20b040ea84830bee1f5c5928a4b165220dc1758fcd088e112c08b8cad18920a142368cb884f318dc0218c450bee054c63b8285190a183c000415383b6075c175861700a609943c581530cd603742518c6c84870f2c1ee82dd0ace07641e9855503b60b7c332823b04860d0c252802709261fc413c82c12056322c63b901d05fa0bac6428291188a117448d42798aaa159c24983dd03aa0f4c6448d7b04f20bf469582eb123e028444c42798c2a00dc141828518c635bc22e805504f11fc61e583dd05ba19940ed81d90476009c2ea825f068607541e981d7118222543f88cf91eee087c48047f187960f7416e85550ace076c0ec8665092608ec01384a504860b7c1e9902b05fa1fc2332c2df07960f7416e81d907a6076c33289251032243417e823d1226009a486c81903b2076c47b890d0fe235ec68b82eb1a5608f482980268fe323dc0ed81d701ba07640ed890b047a1fc4013490d91ee076c0eb8c8b05de03746364819921a206464449258ace1554249490d857a0b0468b490b92160bbc1748d2c9217159c2ae85550ac632541758ca6920f076c0eb80dc8ccb0f2c1ee82dd0ace15546a0866518f11dd606e8c9885bf0f2c1ee82dd0ace155416f8d4118f21294332c4931a120b0c2418906894b31e46a083cb07ba0b742b381d90aaa076c11d8343004e124c241896308b6117469e829118a10d0e0ec81db0cc90b7e1a183cb07ba0b7416f856703b215540ed84a5057e0b0463a823b004e124c3ba88f918fe20be22b89628eeb0b042aa8567092631dc1ee83d310260bec636877505d2192448f481380c218740718c4500621fd622e870a8eeb31dc1ee83cb07a6155417d8c6d05d23ed4492470b83b6075c06e82e1105d199612d823b0baa009a252c3cb07ba0b7416f83430aaa159c249870b120e23e425380bf0cca07640ea83d303b6075c409890b0476009c2ea890d1182225446b825f0b3e11bc7bb84a512021fd4208821f0eea0832485c1d903b6242c013890911ad242e46a89098cf20a62483c1d903b6241c484802691f311fc2418c7e902707640ea81db03ae038c47c8027121a2424460889511ae241404584a9102621a247cc1d503ae242c45f8893120e2354481808b0952219c409c21d19dd1c2e1ee81d907a6076c0eb82fb11ee1fc4013890b117e1c2c48347f183ae243448488c10e17) (q (ReplayFast.packedGroup 6 0x617c8d650002318c0eb845d04b100060728000903317fc01e90091fd90be622b82f89027002c06e47f99066111a3fac06b01b91f5669b8d670e6a34823e2cb0715ce0324547473d893a16ca327c873043a23122d9c5670aba15542b18c9d0936329a258cce70b6634da23dc2eb13de1cd2185c3071895054640e85b4820700f42ff881301a1012e0a884bb0c9e040c043804a85eb116c258404b8002054433d830b03b6076417a80270002193c0a8810300960f2c1e9847b0cee1cf41438283086a1f1415e8d151a16116c215894e8f8b0d0c480473d87ba07541e982fd01c6242c44c88f70142247a23dc1db03b20bd401380010c9e0544081804b07ba0f2c16b828308f619dc69383dd07a60bf46b980e305d6328438dc4a3124511ee1ee83d30cee0bf4071890b08b6246a185c00102a2075c33d8c8508b61fd217ac0010c9e054402583dd079607541e9823b047a0b5c33b867b05fa038c48588f71232225c48e80a108b63212081c10305ea116c47342f58206075c18383cb07ba193c185804305ae0bd4025847b18e20af41728adc88f7010c670430b83b60764013830b0207040c17a8c8500960f741e5823b00220b5c68a82bd0e35040e23d8102896311646b5447b8e7a0542081c2f5190a193c025847b09620bd46b9804b07ba0f4c1808ca105de040a258c15101c6193a081c2f51ae632140a8864f00960f741e580e304f6328408184a300860b5c68a82bd164d11ee6b983dd07a6349c17e82eb03b207540ed8a3d11b6009c0208cf503be32e217ac47b02a3000425887c502a219d46b041518c9e054411e81d903b61f5417a8043004e0c2e22d88e885eb1f1463f804b02a212c43ea862704f60b84327800305ea1e043cf830a8fab193c0a887c50be631fc02582830006203c7e5882b08b60b323e2c64f02a2012c3e287d505160a0c3fc8d15090200dc15e85ff1fda115c409cfaf088d03e617a85f501f11f560a887d509611f160a884b10f8a1f5623e80ec8f8b193c0a881d70516321423387f4896312c434047af8cca0bd2002c49b09020012258c1510c46193c1458001092318043194343885e10ac67441518686193c02583dd03b20f4c0ed84910f5e0bec0a88c7718da12741748ae91242021c013415187ba1ebc2b383cb09620b5c1a1804b0aaa115c24684810faa341c0a88c930c3a127404882e920751ebe24883cb07ba12c416b83430c9e012c00085670aaa1ebc24684571026021c3e2481383b2076c01381d7024a240c15e8ce08eeb0f741e987748f5f31dc30e806103b6075c22b82f3191619d4642881710523e04836826489230f2c2588343009600042ae83d30aaa124463b8c7508ae018430e803d05e6322c33a8c85102e20ac414880d1f963e047f88feb0f5e099431d8305095610dc2df895a8923159c2aa848d09220d0a3fcc61109c3117c27044b18686159c2aa848d0c9e075c25884570fe91fde44188b3043a2332258c1db03b208ec0218491004d0d0e327800103b207541e981db03ae33bc1a1823b0c12010c01384b104ba224445e821d043e21947d188e48963075c258434398fe193c02583dd03b20f2c0ea81db03ae0b5c00182bd06861c6c04587f7004e230444a821d10d11fde0ea81d7117e224c10e88668e3707640ed88d511ae009a1a1c1d50082021c65b81df14750c2e185830f05620af421580031a9a010c146834289630a446b0830788b60492053c21f060d001622b803709621fdc3fc80050e36029a3fac12518e11fae3c0879f08560c42327c64f01e11f5615e8b388c9f193c23d8c5f08ba1c2a3bac2fd120d1cf633b80008e5f01246e7470b83ae19ae0928cf48c9f116c32740738e5601ca327c2ed0bdd17862f0866285db184402a82ec8bdf075c0928c4a84d3018413444df80aa114a252c63d2021012e0258d3d0927116c00443d983b2076c2f39026809731e42b381d90aaa076c02583d9004e11ec69b848d09231204417447b8cf600020d3c1a700f10f66000867b18f2159c2aa8d37091a12044bd42438e5201da084c8cb043e2562081c1d903b64172052c5d90cc5012e63c800107ba0f4c025861f0c46350c68d82fd014a314433d8d371fde120422b80871609029603081db03ae117442487748097000463c804b0082314433a80a51a85012e0008675000231e46a1804b00863144052c67b1a6e11a43f5404b8096000430080870c6500260eb812519cd00060008c791a82090c2fb848302060b0c684804318a211740248cb10086314401484470faa1f643a08733021201d40028009014904260248cb1008631440ca8ce6820715542b38493000231e46a0848304860f2c1ee82dd0206010c628845d1671040e2aa85670926000463c8d410906090c01483cb07ba0b740818c511a12120c2fb824b0f063f3422e8446820707545258041196200260ef8ce68003090c1e583dd05ba159c2aa80011912124c0818c63008620640048ca501c635942408457167100260218d170bfe08dc0208cbd00520754048805b19f2077c05180850e7a1d0c4cd80090f06042412742f983ae09660928cf8820700041e583dd05ba090c644802907b2345c02482591ade11ec23681db03ae01543088077208a0374385882d1a56040c17c8d7a88f700041e583dd05ba090c0148c8907b2345c02482591ade) (ReplayFast.packedGroup 6 0x28223ddc7bb0eb123a603390808fcf019c3f348e78a223e3a472c14306d5236e0b7821491b3094406148cd8c3e17aa44acec91d3e0b0c6f9486582520d3242cc6590c6921560dd8216840f1db4103484190aa0c1a0a7c15d029d20f60ab84c8825f2ccc3cb876482430484097802690730e6c1c889fc906718f416c4827828e06a240cca21029626ea40ac11d004d1f564fe8bcd028a2ac2156cfa1055a0f823e7c411081a2ac23e2c5d30b9e1b0a3c9c8350f011dd67c1824c8e93019c13b473d8822083239bc70f17ed16ce20085b28e5b052c390c59d04151c7615282d88e1719bc33885ea867b00e419e41db88b6076a0d3c053034d11ae2b58f8886a700f423543378c220d4a041c083066d0cfe06c833e8e0712ac60146b5845638c2336c59d1fb10b7e01682de8cd70fb43e74661806a209a0e8c03b2099016602c8fda81f7074407d41d383a61c0a2a5c3f10a950c1e1fa83068bdf00f453745c580c21c82168c03b05a1032e03280ca8b7b0fcc7bf4325880a0c922d9c58b0f25017e02f90488aeb10743fd456389461854177866c83f30fec0fc42038c12080a2afc3fd10b101be148806e8abb10745af454b8af63db227bc57b0eaa3db2258c5a30a6216f2250c57502220fd40f6449984d640a2249c48b091e157c04f84ed020e07a2244c0b71fa1113e6418c810ad10f667ef820a87a70f441e282d886c716740a2820a83c3107c0f0434388de15cc2a5430b82be10841be43078afa07ba17cc58f03f50b9633086348407011c169825e83b700c42f9861103b601e43958729101a3fc4224850f09bd076e30880310be6148428b88390891064e03280fd036205e2049c5290a4e145c606400980d20372000c0090002024c62d84590002064a0a4c3b105290006419809300020f740ea83d303ae076c1728067010201fc17d82f50cea080c0a4890b138228f410e8a8885cb012c072845908ae3572101c45919e5076e101809303ae0b9402580e5024a3244677849d03b50b961ee855d07a6158c0eb806700ca020403f82fb0a022b9c4d38ccb198e0ba4647414987a6019c1ee806305f6346c47b814884c317fc01e8260832700242f740938012075c1a1830b0686075c10180930326116c0928cef03b6127417c8c9083b707640ed896512ce009a0c9c3430126018c0eb8193193a117c172419386860f4c03383dd00c60bec0eb845b01021f12049c34301260f741e980e50096019c03182fb060e064c249430780c6075c22d82e5824a32420c9c067060e0b94671808103250c1e0eb83068687024c0048d3d18be0d0c0728cf500963214033806300ca349c6508cd50c3a024410087d28687024c0eb883d0cd50b9e030874884c30b44198871c839700f42ff8fec829301846a181d700c6019464c88411996128c178878f153e2ba43a9808308aa05144f040938126188431180010cea19ec00482610396052462841cb8aba15542b1806500fe141c2df85388127000433a867b0012024c0e582618eea098469b8d431a36326403084570e9109863ba83dd07a60bf402581d90796076c0a4890b007e10dc13082930686245448b802684c307640ed88d911b6009a0e5c26103963142130c04b07ba0f4c06f828b060209ea0e5c3cb07a63164632849b08ae2c1c1448c55086a10ac5eb4093800219d433d860100120f741e9809300ce01ac6288c5918ca311c180873d08ae0bbc5b340938126314469b8d1b00c61cf422b84b11029024e049814998b23194626845705e5024e0408632801311740188055119a00040ea81db11d21ad4004848901c202f415882d300ee1ca47f8881910c9002635a88e900aa0024466870b0002024c171814900ee1ca47f88865039616cc39e86691acd072e02a80770e5620340ea81db0b8a0ac405e847714dd052600082e3047a027c02a81d903b6075c03583d9004e037403b87291fe2072c1308ffd089e185427881488397015403b87291fe21cac40681cb1ace30fc001861514de17fc7fe845308de128475142e3850a20ba130c1d7093622520a4ccfb03b20f2c0eb81491b0e412466d821902fa355480b826b085223920a4c6230d79024e04f8055039623dc13080bf0eea01a403b8ffd0e561ca43968f811fe21cdc47387d508a6126c24c8c431a5a336c11c8721214a062427b82e705c60d8c0a4814b01261c5a130c8f71ffa16cc39e82611a4123de30a861d1a5923a602a80770e523e0402580090e1601c400081d7024a19d447b88e901d523de000867b0e1523a603588e799f61cd4671400988ba0022424c6151091235e3db819b208e1e0a2e2c72b0e523f2c7f884510b8a18547f68d18919b000438586b508ba00a40eb867b024a33bc40d8cfa918308b41138996917f08844d046b58e1619d4000426180a6098403b87291f023fc435a87d480af17fc02b47b78bfe1eda385c45d05da1c2a44cc07101dd225e089824c912b049467d47c38c3a1f0a432cc930cd23462424c4a31ff9210630b873504ca0bc464c482f808e20ba074c04501d120f622b8d609067018c17c482f8c120b4c12d42f981be012a12cc4a31595081617884a310822a7a101c00b007e012a03ec203040a01f2000c1d704b2000422e8c6280030004031806700ca3294695861d19b20be46b28d2b105e0394644482f99f2080404887d31a81))) (q (q (ReplayFast.packedGroup 6 0x3e0c0e54d6f87fa0d5a6b5c2bf1fd91fc63f881ca9acf3fb43f8c7f1062103a602080e89acb044456e899a9ac312ec32e867e9abb085c0924d558b46107410b4d5382863f941c68ade9a9b00c42fb8448849f00e42fe824e8317062c842477f857e1dfa59ac345166913be032804109dd350e1ac90a49a830184175873520020c2269ec02f00ed34de0298076905f1874809464d852220ba1b6c483006e0db43eb45638c9a158a696c0031e8a34ae1988e5e98df31bc2184d2787f62b4a592c01716492c362208b0c9a4307ac68dc7f30b6934661fe83209a2f15ac2ca82cb0fbe16d2274c57f0a5613a268ac921210e082a685c66b210e0d8a096c317074604b2684c3fd10b128862ce8a2083b701540ed4ce9844633a2107c415041d20f608f883c896315fc25846b587f2407a267c3ed0d690c7e18f84ce87bb0f74000864707960b7203ec1cf00f90466034811889ef0fc427b4d079a0e223411588609a0f0884112885c826f04dc05e49b99372389471782eb1c4d26e664e89b91e2104de00e813699f708bc42f43f3844e0fca67cc3f103dd32de2cc8a90996b32d465b4cf5802a002c05e415b823a056a679c5990b2a2b52677c45d1b8133a6208836299cf149c2918a1499c71174670c45b1bb1336e1e783c5069d33662418df4977f08ec5df42db8b220b6a66ac3f7202d287632d8a1c824304847b94be38a462c4230bc2eb0c2d1e4e3c9864a977f08fc16c44cd8ada15ac5f1415b899a056a520cfe3177e2902665c1651239141630385050cc5185e30b85c6998f051c660c6b31d2d32fe2c6848a8bc3174c2f04cbd814206d24d8c23b136132e605a80268633175c2f2866282b70c640ad40a58b9e029265bc8c50442228265ac227045a222a066ceb91d9e3abc76d80cd1c3526c611e8294918302f407848bf918222fc46089b1045628b2460c22f118122fe11288be99630f3c1e28354902b010440a808c9437149c50d4cad8ed6082a50dc5130a36286a5f6c5130a362fb2653c319023a0412652c605109d328617782e91d61327617782e91e3d26e61788f3490e7176c2e786a685f3149c28d89b8817302e417c43f3844a21ca0dac64907e606d264cc58b06493256843872c841f16740a5820e9927179c2ea86ac991f022c0774c7988222b5a62ac5891fc20d5a618c69918ed2ec628b814515be0d8a40cca2515ae087454247d590321f523d9c4150f652eae30586a8974b2e946188bb0974b1a5464748d78062235a3bfc0790efe3fb2569c58b03f5206656988189717315463c8b8a93e30904011801902ea0e1a288cba513e214445d54b41882a2d023a4c5891f691ba61f685770dd109de13b874900da0712648c1cd039e28d253ec10f14f9323e3498ba4991b027c7d44c79884a31e2645c3e506691ed63da8c8284df09bc62048e582260b2a3d9c76f0f662392644c2a107d61c12642c3fb203d239618a838d11c9320e1f786fe9903176c82a4c7f8f4a0cd263ec5a70ad10ca65db8dfb02750b1e3ca870506520b1a63ccc55073627c263bc3ed167e2dc2624c38d06d530c634c8c308e2b104c38a48278a2e209a5a1c3ed039a1e8c3d587bd0e4615043354b299f5a19aa504c3ed021e2d0c33546af94d22824594810f1cf21abc71f4bb9977231245c54bb9872e0e3c5dc46afa0721aba267c4cf08e931d634a89fc85cb101c1724a7d822629f2637cf9b16e131b62e88672967f045c59f4c6587f21a5a1c0c31b0701318e7c085c498bf19641864c59828a06a2620c29718820a7262ac39707322822628c6870d7d1a5e20c8ee08b9b1a4434b85cc989b045c625c699066931261c88b8282e310840b84c478d0e2f0435f42c5864e0b1236bc0610dae171256ecadd0ec531161d2843898870f242194c4180861e623aec75d0f55241e15983c286172e1c0af8907061530fe18d83e0981b0b640238c038c0a09725ebc1171fed2dc61f68577022e07b2396c4150e592d9e2e786a896871d8c3a283329683052c2ce836b1d0a082a59fcfad066927f62be83f513fa0c1a59cc2dd05b22cd6023846496672f44597c6b318712cae843854a96532af4504814317712c9e2018858964b002c09b48659fce2c1a129c25310c9287620186a50b120b6a41cc839164923de5838043069908c620f82308a3f147c2948521180d147e50e851f142520e641c88f6964b20e45dc4ad3828e050c5694b07869a2b2c12d4b0584de0bfa574c6f92105081e382820682db05b40b380268c4f0c0403682fa86030c0417d862721011cde39b8c3c95cf13142764ae187261acc7a64adf8ede2b763ad81a888f32b2c23c834c95970d3430583509563041c5db491f8b3a144448f47738ee60f0a54bc4d9185129be02081369497169410d4a3d883a3e8a51dc47f0bdd05c62d281710435288635984bf0a1e052c27d49fd8ed2245a483c907070127be20b8ad693ab1acc4e0c4bf07b316741ec42cf859e06ba4cdc577133526ee5db83470fdd269e2bb83e9133704440f6496580c6019c17d49258c4a141a32fc11105950ffe1ff86a30cbe0c82491c65b0cf9246648c876e92430fd47c5491f897e0f6248ec31706f924663ad81ac922f215c37f49159d56385c1788ebe921b01940b9490b87ae0b5a483c62900d609ea481c6210d7d240670782ca91f31cec3af48f78726) (ReplayFast.packedGroup 6 0x96c12e848904c6039416e805d08b619ec173405d811a0f542ee82631f46038c07283cd07b6410c19781c300ba410422d855b07aa3df465d8d5119ee335c6438ca31a7e10ac10081df1459098e1e683db05da116c02e904104af115c6b140f38aca0f7c015804301e6098c00e808d079a0f6c11d82ed065e070c1408d7f08f2095a140c02b008602342b283df01e6098c17681c3065e410c22d86f90dee0f341ea83db0476027406a8281148223dc56582b10bd609de22b8d631a72348c372861f08f635a2131c0e501c60272079c02b0086023437c83df0aca1bdc1e6855b07aa154c1ed85610476009c079826305da03940718281102a04140db815915960c042f5827708b611646b68d3b089e327c692861f193a00dc04882390dad0bb622c84571abd0a0601583df079a095c12e860905b9098e821832f0209017619781c306a100ae131805d00560a1463082810dd6315a131c02b050a017417687f900560a1417686f90dee098c30686190c2a35e46ba86bf04d619ca131c02b050a0a041768d5100aa11143058d770d9e1b9c0188d791ada098c27884ff09be419c66b444580560a1414082ed1aa2015437b855b0ac200c42228d770d9e35e413184f109be1f9439980790fb613fc0c78cd6888b00c401582850502354437c86f70dea2eac35382510696134465d819b00f21cac4068d4d088a35c423b866285db118c17642638dee18a435e402b8056098c22a82670dba34c22e5c20301e1115602e845504c6172c36e8c688b97099c015446d8be611b4333445584c6118c1318455105a411431544558be6184c31642678dee1bd4133429d8c5a172c69b4267868a2eaa131c02b051e0174630803108aa0a7469482630f1e411469b426380a6098c6bc861b04ce1b1c376c7e50e6634da363c6b3105d098e37c86f70c4a3e94339835905c2098a22ac29d00560a3c02e8c611a52014c22a8d3e8c5700c469b44559aea1bb439a429d80560a3c02e87f8805700ac02e829c805718bc11d860500561be437b85eb06ff11744b9402b8c561d3422a805d18c200ac6278c5307be0f541ed86210c3e0dfc63582fd18ce0d7c363402b989e1bdc36a8c6b005616ac27f86bc8057187403086f70d7a00ac35f474d80ba0a7402e8c5708ba347c1ef83d50476181469a874d0c3e0bf46ab82eb16d91d3637c86f712e617aa315c05d0c560a7231cc483088d13e62368f6e88ab0f6c1ea837d00ba0f7c2ad8561053a115431c861f05fa141c27c8d5b1a66352c66f8d8906ba1b1e1758b5c89f30f541ed837d09f21b1c3a6880119911d361af8bc289f30f7c1ea82fd07b60df469a8d1f19a6355c228c36909f21142363c6d508ba315a31cc23b07b60f541be805d053a181422a86f90dee17ac1ed83d506fa25cc31c86c70db3117463546c792960d7c1b48cd28c73117462745ab88b2117462e44558dee240a228c2eb16b1062e45f87e30316088c10e8a6883172af41148a3480bb062c22d805c831701741468283052235446948d3f00c218740c585ab06b20d7c6bc84510c4a35d439a878f0ea61b0427884550936128c71244518dee114436345ab9a7e35441e683d50b5610cc67b8429177916ae694861d00c20f541ed837f0b5618946ba8d3f1aa233dc21482648b571bdc35e845189fe0b9e22c8d6c84cb0bac2e3418b85220a0c694828d1aa20f541ed837d19ae1efc1ae878d0f7234fc6a886f7079a0f5437a843319ee10a40c58bbb06461a545d58d7680bb099414882e71f020a346a882831a5234fc02e8cd71fe201842e290a5105e1cd417083590f8213c482b8d7480bb1be402e85ab06ba1cd430682631b0e35d2132c2e71fe23e04146828307aa0f6c36c845106fa18e41328cd30e9a337c1af90a48e9b01842e2882f0e6a0b84278905719b9099630986f900ba16ac3f082650e6a355c6ad82e11b9d18e622882830ab60f546ae8ce488a31844141828d05ce1b647c0874d08a2099c3e08ff11f02099c1ac86388f830d641738ff1051a0f341ea85530f82356c2198ced105e41a42788d4f032606e47b98bdf142a08a453a47c185ce3e047f8828d079a0f5403d84331a0a10a441784f10326330c0cb8a0088a31d34141828d05ce1b647f8845308a213c43e88e1b0f811f466bd8d2f192e126c0718d228f830a0c1468d7c8e9b0184141828d05ce1b64021823b0fa2016c64b874d079a0f5421987c1085204944a780d302d91f4602d8c970e9a0f341ea84330f8210a43e88a01811628023e8c06502fe065c65781931f86253c0698de48f830184672474d80c2347a372c0611a451b667c08d1d1a6a1d3466786d91a961bbc69d84ff1a861b02173c28d05221bd43e882e71a7e34d43728d470c161b646a586ef1a761eb42f984d10892138c01d8cb285cf20a4146828305220f541ed82cd1aa234a403082e70d6229143e0835f00f60dfc6b68cd70f1e06e43a9882f09e2064c65d8d51079a0f542198cf70852065c4fa42e785220a0c41482cd1a5218740308d791bb209943c78753105e13c41738e1b8c4a386a173cd291aea0b9c1798e259946038c6b14e1b8dee1af270bc5cf0d7937661488d79050634a437c82e105d635d46e7c6250ce5361e17086729afb347c36c8d329af73fc47c081550cd234ba3fcc45d18c112d623f85f70ff212d26b9c61d00b2)) (q (ReplayFast.packedGroup 6 0x19ca398c3090bc617741fe87850ce5111639888e6861325843fc880105061f844c887f7097a006c009802115c602f422283090f1a1e8475b808d052610ac76248019002075c09287e1132212f440a842f19dd205608681c3085920063f089910bc6177436d86728ff325f44b984a913011fde3f08991097a004c010828315c602f43bd88f4885b10b42178f228fe703740774445821a37d42dc85b718e211123a0c9690a3a21e238ec71d0c5618a43a046c78d8e25d425789668d8f12ac36347f18b2e26023f5c3f7203d1f863f087e28fcb260445c88891282165c372429d8a3a0a723f1c71112c11f862f185dd0ce6208c27a47db850219ca228c0db08a11f4e240847f1bed163e21e858e88f31fbc2718bb683af075c23c888c8fa3336476947c192961acc4c4458f8b1e40f23dcc5710dc91e8622b845b1da11e4e68d8b708267116c099478d88ba36b23c5c99b02220b3a3bfc4ab0e0616d43a788208efb027c381476b8a76016a3a4c4070642196c3a48c928e9b21e445389310a4e1b9611586e48e9724d447e854b11391d062b7856d12ba18644a9471d8ade15b44bc46f98226354a372c5b50fe6133a36cc76b0b6910fe21f858709d91b5e20b8d0a8d8f12b44b14665821e06a231cc59902860e4c7f2876f1ef21d6c40e81a90b6a044417a84ab12fd18ae2b8856d115118a63f785d50bce2edc21c907b021918862bb86991f210c86203865b0641186e2038a2e8c3312ec132c58d04c9171e5b885bb9c1e13722d5cc99027607d22b2c5890ac3196c7f4455b8cb61c720fec40903f913561cf88248913163c807447b887e1a942c484ec86cf0c541c786b316810d6637a81d50b223e5a12dc25b06ce1ad442e8359116511e60eb88c7045221821b3c25b06ce220c11486b512b50d9e116822b0d6a21d21acc22f11450c2645389630142241217ac977022221ea104c0bf04110bbe1fd83f711390a7611581111a410a0e387899484cb10f481241d783ae21d410e88a283af088c10f885c819f160c37a843d087e075c067425d8b421402086c05b12e5029e1e88fb681471074086407b852618ca02dc459053a028c02d84790526029c03d842b12c2028c14e805b08f2092e149843881a30af44fe407b88ae3d0202dc0a3053a016c068829105160a4c03d824b1e2e3d2c77a825d01c638a2125c07b01460a7406882910506018430e824b085619e41328f04849701ec21582830c3a0184068805b0cf2092c1328f668497034433c828300f60a7415f8d4104ba092a141c07b053a028c068828b0522016c7748f1d057e1fac0e5424b81c638ba03dc0a3053a0344149828b1e4a3c44030824b0efa3e04852807b06b23ce414186e11e6d0a0e2ee8c508497028c14e80d105223bbc02d8f330496039470041cb857e072a12ec2bf1ae5034602d845b1ec2097471680a3053a0a0c78d80e501a23824160861d00b21e2c3cf82e91ae60c24781842b051a3d22141c0a3053a0a1c1418f491e623c0c215847b0fe10976071829c819f168c2b4409188462d7a02dc29d01ca0a74071867b0cee034422d8e091ec63b6c716842f00b6024425182ef019e0c3c3a587a084b7341c3fb40a38bba1754319829d0026006c23c80e301ca028c01585d50bba0bd426a855b011a096c12e848908b63c6c704861d1c5a024476d88910fa6077c1b381b11cd1028e051855b88aa034622d8f30814f115c79440a38bba1754319801300360a74046847901ca038c22d85dd00363c0c7048edb1c5a00f404882bd01a235cc3c08f1b0e821e7c840827b01462e1c17080a7117911ee78182bf1ec111e622b845b1ea111562ee85d50c650a7622e847b053a148c4c8429d8ab61bec23c85ab0bba175400d801308aa338433d86790c66376c6e18ddd0c2a18dc14e8dcb085615846dc8e1f1b7e0bac03085c68ac317dc01e82bf0f2635aa14ec6370bee0a241478dbf1b720a7415f88310c95156e23d8553932213d6386899488f3116423c447b88b211ea279c45d1b5d11ee25e847988ba115c6e6445588ba316a228c4231ef9113e15e8d728897044472144498746332a222cc731f2d0f7e4b7870d12d90f6e26d844a86a317e43bf42f18226043c52342ed95de28fc08889c285cf019c02642b180a200bc0c78078853b3e04779428187f61e12096c6a5025909de10f82291355040e2408102806f17dc01b42678bfa0af4332880e84c713d42798e8084b317e46b542578afe16ea10dc03d089108062c18d6e80bb184c14e402b80ba00ac5884037806e18e2016c055005a066c03c40f3961e2c2434d8aec80bb00ac02e80f30c0a213c36c845d0d9231a413386d518ad03ce22d87f900bb0174079845b00ce006c37c86f70476095c0378605056217ac22d827681e7116c02e806300ce019407283df00360f340798cd700de19ec16e40f387aa156c10d86f90dee158411d80f31a52325c67286050bd6188430f85071a66096469740f387aa0f7c17d86f90dee156c1ed8561047603cc6518c9b0c0a17ac310861f070e141c6558451195103ce1ea83df05f61be437b823b04c6080407982e905e234fc6a286051199098e1ea855b04361be437b83db0ac208ec67b86050bd6188430f83870a0e081467e40f387aa0f7c17d802b07aa156c10d8a8880bb010c01583df079a023407985d50bba) (ReplayFast.packedGroup 6 0x61635281848e9709ac7ea474995ba24823a3c41d1f6d1d060a5838f0d6610547c347358a1e275238ec5a30c1d1c6e21180db0425180e30187ac8e1726ec21c462b87f616140d0862b1ee51bb634c84dc8c57355430c857485970b2c31583628a17142c25f85b50fbe1372363cc8d0e05075e1528fbf05f63e7c0eb82d68d4f088c208866195be082a2ddc5bb03d918fe20183568b8f15dc08b85c68c73051448f462b90061dba314c61d0dda137a1b0c36106ba3c521afce8d06be3a1a30cc095008a004a0fdcf7d078a07ea10dc92f021e229201cc039101a3f2c44b821a889708ac225460f8b0217ae25c85be8bcf166465685b4813318fc04c837a8027004c3a34121802604822f1c01318a905b6009816c829f004c0a742ad80260ab22eec0130e1517560098de48257004c095458f80262ff22afc01317b504c600981308aa7004c6bf411980260462153c013054d13d60098fe0827b004c09e44a5802617aa013c013004d125e2348a3a88f70a3c65244558092387a21ec4791a2510ce5ec853687e3019c145832e87bf19848038efc87ab014c69e437f99121f321b6d0051a222e5a17ac1011f320f147b942f1898a14ac27241eb822207aa176c3f501423eaa141c2bd0f5d02b600980ad1971099600980b1101503a600980e9004e02a409a425b85e20bb20f3c9ab138a087c4cc41d780261824252410d801e40da067c71117cd016e1d181e680270db412d8013021a14c44c389730c3211044be402581b62e1a010c423092d006e2d284508027016c17a801b097a04340098021004a168429b825b0c322b8c23c88c0804b12f40eb401b897a099400d8013011a1a04149828b03ae168401280cf04b5075e14185be819f043402d8583019e16fc0eb85a1176e3c2c3f742838b06096a012c10d0bba009400d85e70a6e15fc2df86bd04b6168c3d3817505060e0c3e08ecc86db016c17a43098f4e14d217ac7e313210a0e141805b07360e64496428380b621d41cb886e84b7016c400420587ea07c20bec0bf1942245202dc7a100b503d605b82d680df106477b405b840a264427a805b040a2644314865b1a123fa431587490b1208cc3b586b504b6229c43c8283119218e44a2405b82fa01bc25382051322109425d871d0fe20c2407a83df00b614242da881f0ec20db207ac37f061208144c8806f0fe2109425d871d02fa03d425383d50b6a207c3b082f510d2241437288fd0f4e1daa1eac205132201bc3f8842509761c740be80f5094e1424141805b0f4e1d3217ac3f10a9607b443d810705ea043c23d874a86ff05f445c4309840a26440be80f51a0e10747db83088507142402d874082fb18a418440f58c8217542ee863301ea157403784bb04ca178c2ee85d50036004c2f380211ffe10e433e86bf0cc618a441180bd01ba039c0e181b70a0503d61028991050613d42ee85e70d7a0ff441180f50872407c3e081c302fa016c092428380de12ec00d801300420c241fe86291046407c05e860e80df01bc10289911a1213d2037c20513221b1c2ee85d5050618cc1ea843d050601bc149837f1ba101be1ea843d00de000c01e85ff0506004c010845505163744796845d00aa1b8c70280bd07f63b4c219841d024911561ea843d00de000c2ff82651eb63c6403084551e5a0bac39a87891f96203c70280df1c560bfc38d4455852a01be13283d5087a3d6c14185d50026097c147828500de3cb41fb8f191ba20bac22e9017123510f621c82051322178c2ea8663087a18a44b9805b0a1218ac1d883ab0fc910f622a828287ab191c132867e86db22e44be854b12250c26102855285df17dc1b6428384ca1a02102c10d0036008410285b90506360435a80dd087203bc0e183d4850708142c185d504ca04342dc85810bc60c22102c20505de0a0c067801b0042208c21c80dd07620f52102c5dd0baa18cc10282ef05060804067810d0036004c0928133011a29c42988c928267115c0994205887a168414180cf040a10fe20c8fb6840b17742f386bd0f82208c0bec025003605f42ee8fc5004203741328e811dc638741028eb2887b16fc177c2830abe191c37a810d0b6e00047cb4283897a16fc2d0909d021a17742ea80250036179c14185310d7a1a9c7ff817d0f8226544698989130e252c3498e9a85070f542df85a104ca427414185e30baa009400d8013087a008405f80dd1b021e1433f866307c60fdc2468135087e027c44482ef1172261c2bb81f10ebe3de44698989043a19b2177c8890b1e22b408982ee8b1f1fdc4c343d584ca006c009843901de3bec340428383aa043413285e30baa18a41418f970b6e298c2c783098cc619fa141c3fb07aa10da132c5e30bba09943ed82830df62002141c30905050d662d18421042d0c2618487e1132209942c2810d06b210242d08f731e160d5a184c7e11322043429882652066324c3f7880084cb1e3418487e1132212dc132880085070a0c4ae4801850625823c6c78d0f43190447a478d8fc2264418484b704ca16042ee85e30ce61e141fb8025002604d421f85bf0b4214dc086443f8baa179c354843e86131e841844731879a10da184c3090bc617743c687308fef044444447318e620c242f185d50026008405e86630fed1fe63498e0c8fef17742ea80f1087201ec34147a18fc212f44c8478d9b02))))) (q (q (q (ReplayFast.packedGroup 6 0x78c73a82e91c29078e4438023044a08744c788b703bf10f419441bd88322524443838d0286008c00c841d02e60c540e7840b199a1ef43d18e77066a08740838bb7116d05260458148834b1ab43f74199833201ec34783c506ae162449f86991309068e339867e8333264c068c695127d01ee3988011047e0064120801f00f60ff43ef83e10002012c3238635017901ee2eb85e901a2069421c891104360fdc1fd82450d52177c2eb823b0332077c072807b0c8e1a0a0ccc1bd0f82066437e823b127a22d40f1810f0afe068c10e88cf0aea168c07185be848b069421c821b07f60fdc0de891101a2175c2f481c307621aa412284eb033109162eb85e90d52191c2ef823b03be03943198682843706940688647002208fc00c8241003e0f842aa81d50ace012c05e80e5091506f60088023037a04d20f1c23b127a22d44c5810f0456068a0efc1df05860b0477841df9bfe0afc70141a581a210dc21c83fb07ee23cc2eb8011004617a40a483a520361aa4212823b034a077c3d781e31d820afc75341e38476086c0f18dba84370afc6e281e3832a221a0efce531cba365c2fc82bf005e359a0d2c019004608ec3ed87c10dfa24f445a8699021e260c0d18247043a262c467849f02f235520d1ce3d057e38e20ccc76b0d2a1d32068c0011f420694068814911e50346068843907f60fdc2f285d70022008c2f4813503321aa40ef889b10b6068c44783a503c61c743318e6f032a378a0f1c89f10b6006401181731116050c6d281951c6d077e1fb819900460fec008813501a210e41c483e3084a08f400c823b03be0a641d282ed064e078c10d88850f8221c42be86ff062a2134428873b0e8a2f5c43e849f02f221fc6aa874110bd086e11e823f0032007c10d83190cf619d42c082fd213a1fca10dc10f0bae17a43548011003e39bc72d821b057a0912193c5d70bd21aa40118011026a179400c801f127a23ec436821d1186355438e81790cc602f449984e901421fe449b42ed8046004409a85e50bae08ec00f8327043a0bb446188fb0e3a198c05e8933014237f2193c23d04760a642eb85e90d521f047758f091b763bc402986750c2e3c32176c5d70bd21aa411d810f1ca6394410d831883bf0fdc46f88f111aa077c4314199833203420d6c0db05f5066621c838907f60fdc1f182ed074a06b449d8881033222c44c58947021e15f418a87b485db0fec477888f0456218a123c7c10456068a0d2c5df0bae10e403d81a4835b06b4115870d116906b63868884834b00047d083f707f60f8c21c81a5035a0e242eb85e90d52091c0de81c31ffe223c47888e10afa0c5434a86ff10a21d145eb84eb11d9091e00880190119077e10e810f0afa1a5445d82ed0e3a23aa0d6c3f7127d06960008fa107ee0fec0688439071210942f285d70022008c04583a52036069444d886d043a08ac461893b0aea1c7407186630d0506962eb85e90d5200047d083e30bca08ec0f181ad034a1f040d1821b021e198c72841a5847a08ec7848f071de2394c77583191dce12ec711800301be077c0d241e39126243c3d788ff0afa0c5434a87b4835b17942eb8011003e06b43e0833103c60af40d1821b0cc6091605e8dea8437087411581990e3a1a5446741e38dba39620d6c245048e175c2f486a900023e841f1823d035a3cf47898f3b0632184c23b84bb03c63cba0efc45f03be22920f1c467137d06b62eb85e90d5208f4008823f003e0acc15e81a501be02f417d821b064e06b442d888510e221ac0e681e30de2104c3e38916843739ac72a8ee71c2506b62ef8019004617a408781130302227c455858715ce05e445786c31f8d06967068ded1c160c6425d8e0708be086c43b40d187f60fdc2eb85e9047606940d6888f11be23c446a86a90d2a03420d6c3fb087222dc03883fb07ee0f8c21285d70022008c2f4823b07120a4c1d883a520361aa4225893d11f621b4494892f0a521e2c49b80d10a3a0c1c3b1875b035a051c38686dd127224ec2958eda8a3b08ec3c683190976147415e8eb708be3aea28ec8110005034676080d11d4d112e2eb85e90d5208ec225851d1d82392c753810f057a27f4442451d847a08ec3e0810f1c7a38ec71c8e45057a379c77380df1c21112e3d78e4b0dba39120d2c3fb07ee10942eb823d0022008c2f4823b034a23ec46a8893052a0a640a4901b0d52112c43341a587f60fdc1f185d7047a004401185e90476069414a82990292406c35488b70ed210943fb88410a391fde442844b12791da611d809f0f1a19ec078451d8afa109437f87c1127e112e11e823b1b66043c71e8e3b1c8e014c33a86171c9106961fd83f707c6223c46f88f10afa06943b488570d2a320a0d2c8f10afa07bc2a5809f11d612ec0784149847a08ec0a441a38d2a22d20ccc93b0d2a262a0c6c51d0895042665a8109116105ee0bd8199034606946c8417b82f6372c0cb8d9482f705ec0ca8e60831306343fb8189032a38d23fbc18d1b2a06046d0418d8332068c0c68d8c8fe3115c73344f388b213ca3f2c08b13611f8e34783348d4f16740a286a68fc3117422b8d928fbf075437a84091f411f6e47d8695121d1f06436869511091ebe47d8867021e224a3d0c5990b3e30a23c6c76f1d4a0af475e476f85860b0474e476b927a1a644c1474d8d2624da352c3151891) (q (ReplayFast.packedGroup 6 0x109c772882f0c7617ec2cd84470cce11bc2b984d30889004e0028eb300a600c44e980051d66014c0188ffb000a3acc852835b0b8a1efc0158ea9105e18ec00980070cea3b8c13c8ec28027166c0298031047233fc68185f71a9a111c25f857308de004c38c872b0e3e069c27d401388de166c740823b19fe340c25f84430ae61c6438f84fb03a2393401680490e2e023c06280131c3900b626080fb068500ae07c8005800a0a2c6da845d0056393400282851d5217fc1458db500620a247668ec3047a015401a8df900761cac7e58259005a001c76c867500ed00ee0188ea10562040a016c005050a3aa42ff8ec3051636d402a80351bf200c412c80070cea038477188491c3900ae002828b1b6a0a2476682851d521edc3c1904508ba00b2002c06d000a36d40158e4d00763b0c02b8e1d00ea1f64399804e80eb00146da802b1c9a188c8208ee508ba0b4202bc06d000a36d40158e4d00763404035847d1dc6117402a8057000e0d441778ea91bf2011c28e40578cf600146da802b1c9a340476c846900ea3b3402b8ea9011201ac2e4851c811300140774075800a36d410c8e8100a211a4036802b1c9a00ec31180750e562034168846280db00146da802b1c9a066c0c18ecd04323a02002c02b1c9a188c68081e51d5201b46fc80051c3a03b433d80070586120c01d80890e861e0c820824f1dc900160368df91a02079475485ff0c4600ac726847d1d863b8c0028ed90cf6001c24187d7106e3f3482083db1dc9001615e800480db039476c8d0103ca3aa40158e4d0c46118c22b82608057188c11e8d011a0a113c27881cb005636d41f8806711d2010476e8153083e098c07e81b101960ddc01381191efa0aac2ab854d0ab20f8404e81f301d20d247f3402b83963b64018846900563a04028806d1d520cec17b8ecd1dca063c2fd80750e562034223847f0902001c1718df880db072c76c802b1d020144234803100da387423e807790363b8a036c469006201dc3958729101a3fc424b80070cea19a4771402b9a0201b40158ea904323b340e58ed908d208f402a83dd08a638720e5c4651b6a34040e58ea9005601ac22a8e1c88cb113c1f88edd09de098a0e5c5ff0c4619ec00386791dc63b0c31b82bf03961e0441a864b0dfa118e8208ee488a702fc44c444f889e114c07784531c3a113c6da845588ba00c475087291fe219a433c8ee288a7113c6da8d0100d611f40158ec31dc63aa422a8ed90cf6001c22e80550c2a072c7f9845288ab11f4771803108c9113e27783f11dba11642818b0a87ab0a4402c42f38dce3b9202cc0591d51090e1ea8ea882073a0430c8e1c81f3016475940618dd63b7a02ec6eb1d990166761805900ba11746da405d80b2115c227405980b236d4081844e80b3017403080f91db201646fc80350bf2115400386751dc503e6017805d05e63b8c1ea872b1f96096433a800680b300bc02c87291d42161a02cc61d1f0201642c3405d9dbe17d423180f91b6a00bc02e40f99dbe118c30e81031db203e412144639dbe118c22f8db5089f113c76c42439dbe090c231844f1b69090e6fc80610ace36d41218f810f86161e0708e1c848700bc12145678bea18743bc81559f02037c0aa8e1c8207201470e810301be37e2227c0e501c637e42278e1c8ab7140c1318b0a88cb11a440d445587aa403413c43df8dde3b321eec3df11ae37e430c8e4c85b7102416d4277868a11920bcc00f001605e20f3c1e707ba28a413b8a8c87bb08741118a4283af107c15282fb04ea1bd420381d70aa6076461f41d7880e1bd420f82a507ba0c740eb41858a5a06120f1c41503c507ae2bb81ea805700ac22a4555822e18821edc03b07b514a60298efc8a3b00ac70f44878452269a096c40302590b9e14382e6849f0cc412741e58056079204cc48701310b1e1f582c68927161c249412188020482275c23d13e113a61c98826806b00d43714253875e094a245c5271d8d112e3c2892686a7101c1a940f5880a03d21b2c23b0f5e0ecc44a42bb86ca0aec225446791c6223c10f88ba8897222c111885a86cb193c45043618c8e1fa21afc38b062a322a1a9c65b177d0d36203855a868f0d1c1d943278cee0bfa18cc3e90af607b2176c39b072221c2174cf790e410aee114821f10bd091e1d0874a848b1c3c4c942418f1a37dc3b78def057e37c210dc2bd06a5081e2cc8fe483fb0c1421841e382961cd20dec58d18bd06ae18284f68333145c35341738a4235920a4c59103f901ee0de819900f6106c20c841d08160f142ef8019004617a435f8911124e05240d58a7102e506ae11e8207075623ca0a4c8d1039e0a8411e8241047623cc1d589b102920d3403881e3110e25c40838143072614a47448e831d1e33440d5836505761d6c3844207840e086c1af8e8a84370da41b08f0e840f3c9c1b08e8c83c7006401181b102e506f60cc807b08323e9c470419991e601ec20c894903c6073c0de86f1033201ec20d840b127e244449383ef062a0a841c787c70e12215c3a281490b7a0cd4443897b021e3e4c45b41e380f6107446841bd80f610744688993037a052447941bd80f6106c4938911054224fc1f5841912920c540e78199083a102c00c802302e6221c0a181bd043602fc0f18cc5040d086e20d89270832252444381430046006420e8173047a) (ReplayFast.packedGroup 6 0x2e343498b8884af132c23a424f8cb63e7a122c51b0a4e287a11fc56b047d090e128834c847f15b460d423d8e1a2b6211dc70d141508e604c8c7c846b005c005813a8437007407f82ae842b1e6410182da83f71e541f2840f05420b1464441a58a4206920f9c315071e30c20f2c53104ad077e34a86931745076e37b831c83af13645f441d18afa19aa0e5cbcd0d822cbc00241a18e1a30ea07dc58503423dcc022842101f602543fd41b18b2215820d3c7b31fc9069608986ec83371624016830c831f053c7be417d843e13620b6c10f07323e520b1c0891f51014e2d2814f042a014c0fd40ad8b4a028c20e8fa9176e02b410b40538152014a0aac15902c602220a7c0d701a6007a04ec1530842162c1098f7d02ce1564044809d029d054e06b8b3a829f00e4346413d8b0216842f5413189721912097c09901d104ae34c85c682431cdc38887370e1a2fe208cc66b11f21a92084c39107260e3c4f3410399b6247204ec0891582027207ec11b011103ee2d1806d042d03e60af8b87038a034c06b804e81d3075417a856881a305e411a40af803e04d409d80af15a5032e06d82fe818b031406589a3022e2842065c10f022629b2062ca5513d204445c94007800e075a056c0070c31023e003862a8113001c132407b800e02b203cc007024101de00385e280db001c0b6405f800e053a02cc0070bb9014e00385d4809f001c095404b800e163a01dc0070abd00e60038130806b001c2a9402d800e13d2013c0070279008e00384a4803f001c01340198386344a008c5a3100d001e0038019000e007c008806700b1007e0038011003e008c01680348047004401c8585097a16fc2d085c1004600ec0ef8034807716cc29b403980a6013a00fc01f000e23cc01c8011087a016201cc02d047a008c11d8329007226ec14a4039804600b41948fa9002208f411d89bb052e408c06f87e90cea0bfc01c8927047a05f448a842b1c3100e64aa89510882253200fc007003300d4008c23f047603d403d400791e600e4003807b07f22efc323805f013e0d4c21c83ab132622dc06889fc800f00e4036805912be004400f824506a601dc12285830dea177c0088019004617a411d801f0096019c0308d13097a155c2d080ed0d7a05d406e80050a6e1e9c09a84ed00763e8420f82ed076637cc74f8ec5000e39e201dc011004604d41a983c50e0213ac17683b3007501b6479805900da01e404584bd01e101e612283530022007c03bc0bd0972183c03ac6590ab232fa036c05911e601b401a40578d66001201cc05700720d4c03d895e80db0d4c03d87e50752250c1d7892b062a022c1c48583097a03bc80580bf12ae3a5403388c48073015c479823d047601d403b88c5021200e415d806d052a0ebc4a18389097a24ac0778315017e3a544ab852f1a2501de21c88f300f60fe422582e1047608fc16c8075047a006400f8077053219ec3f9407780f60fe422582e100be17942ef829301ca19cc3404075806a1ad403d4057848a015c45b406d91e608f411d806c80af087c468806700ad01b601c8f690575019e2d180618b063c0202fc23f047609fc03d405380a6232c02783f30446220202ec401017101664af80578e22263a02ac0a1025e152a029c3f319f5013e46283f312b100ee1b28e3e8073119c04582ba806f1f4c3e84035848a257a018c3150e0900b62eb85e9077a3dc40d240138d0218f434140078902115c2f7906500bd00160028edf08b6001476f8611000e36d4009880d08da13440ed8edd102e184402a8829105a3fc482284df09f213c40bf8536802720ac00282cd1dbd001e0028edf0c22001c4158816800f00b40038eb300ce00c41978e4d000a3b7c2f9880d05a23b940098ecd038610ec4e380391d5100c60038eb3000a3b7c143805c805b001476f80071d663b74016828707bd00b67618edd005a001476f855b046a0f7a016c0051dbe00fc02080431bf2393475484d7043500ae18d8ff4800f001476f85f30056001c76182691dc600b433b8ed8805b001476f86130be60cdc41484e102aa37e2015c0051dbe184c2f9862d1056203401b8df910520554761401380c200160028eb300b200ac01680131b6a181402180311dba00ec7268035038610ec04686331dca018c30f82d11c3a2e047714035802636d40188edd0b5e3a04015802d000a00d4759403b802636d40188edd0b5e3a04015802d000a3acc19d80359d9a0e0c4e440318062393419d8034806300c430f8ee3002636d4015803b1db2038c70e8ec30cf619a42b18006807700c430f8ee3002636d401580051d66126c31d87dd101a2d5c23f8481000e19346fc40359d9a00b417b82f2806300b43a8402b805a00ac22c8edc805b004c6da800507aa3aca015c02d002636d40158ea908ae3b6433c80e31dc638742518005002636d47598ecd0b5e3a041ae838315ed00b60028eb300b2004c6da8293038600147598605008616bc319808d1d02187c0318ec308ae3b8c70e8ed90d6e19ec003401388ba004c76680051d6600b40158ea90c0a0a3c761827910963b8a016c0051d661e3c82282430f1e41143c4880d000a3acc0098ecd06760a3c72682d11dca2cd42948df8802700147598053006233fc681802b1d52117400987890f1e20348228753034e01e476e817f0336063c7268e8101fa))) (q (q (ReplayFast.packedGroup 6 0x9544ce82210e8e26ba12ac22b044a1d1c51542378e0627820f5c28b02821d1c11b828b028200042d48fb7087210640d187e90fde2edc7d489bb0ca202a41398bc1066e08d433980dd0b6207aa11fc3fd0642196c2b282dd05b22cd4305834506760b5a11bc001044a0a2c0a085a91f6e10e420c81db0fd21fbc5db8fa913761944054827317820cdc17c82350ce603740f5c53b1371076e11582251471050617a828b00020504115841d1f7a10020a0c2f5028200020d1c9a9044226f20a0c225047903ae25589b6818f1c3455040998a9612bc68d400180022dbc2b6800100fa0a2c3a380c703aa16443f487ef1f7a194c20c8fa9087202644dd8273188e1ab400286890b261b4c4f18aa316ba2d5437c8b76818f278c1ea8a511546031c2558b74818f16642da87b9103a2d547bc8233063901f63868b7c800301f4000823f0f4e0a2c13980010ada15c453c407d85da00060008a1707e60a2c3a38ac90b32105c13f807d14f23ef420c8bb708722f1c08383890286198203ec3f3000209fc14587471592166420b8a1700fa09e40638233178e050c1c98660818f285c5ce866b0ebe3de426c8c1880fb0ff43d38b9d021e354c5e386971625000614583f30e8e00044de83db01822a6403e8a390fd23ea43238acd013e165c3bf407d8e8e152c05087650ec61d3c3a2880300fa2aac3d38ad10222031c14e85450a861214235864707bd031e3a384ab159901f61fe807d15a216241ab868f02da00ba060c747137a0ff40d885650cb628e456880c1159a165c25582cd013e0952060ca3915a22aac03ec1f3005f2ad434b8a9080030a2c1f98747000200bc03e89d70a9626a43f48fa90c8e28640db809f0ee21c0a03ec5990e8e15941228a19036e12ac36c402f8ebe3de40db40018b320a2c1f9800100fa1e9c1198245005e3de440e85b509561c2c53d407d882e166403e802f0eda1cfc060814304ee29d41398bb70872091408383890cc1030653087e91f52191c3be8bc880fb0ff420c86971f7a2922000c4170b320a2c1f9845500021e9c119824500fa3f940a183930eda19843b081110a962d2203ec59916622f2c0f5829c80031664000807d165a112c5c24097a10e3f9203ec5990cd61d7c7bc802f89b23f945e4400187fa1a5c57983fd083210d41c484170b321bd4278810f0cd60fb43af87631ef21d6c3a2820d041602fc06080c70282149c3dc81af094e01c407581a30c8e025c00081db07c2012c189860d1862282419a8237005e1a4436585cd09861bcc23882a300f9068e7f48d190b12068a22ac4170b320a2c1f985650642196c12281a308c6050c2f384ab184a0e4c22a44638466196c7db83d104a22be222ac1110cc107ae2558bc883472f0477c859903462ea422a876d1ef21d8440e81eb090216d222ac4d91741068e2cc87b9094e068a1f9c2f705ea0a2c1f9845508ce118a23ac4ab1a3511b6043829888cf08f4222841d0b4a32142098217086e10e4200813f07c60fdc1c4854b084e1d8c08c8315021e1d6c3a283350d9a06a2231c3f308c60a2a232c70d1565118e11e86b5085511565ec823c88a71664222840108972cac7f243f385ea0a2c1f9844a889f1c3452f444b882e11140a1870d0a4e179c223c4ab185511163868bd287e710641198fbd05ea10041f9842688871ee4255839088571c345a744278e1a2ed2200c70d150d0fce335875f1ef20a5e26c839084ef12bc14b42738fd2194c0d881490fde194401683fb1f7a106421c8fa902460ed4044862f04e6020414c42558186236412a827687bf1a3c68c43dd8b2e2b321edc52713790f5629389e287231c3461542eb9d6e3b541758eac86ef28542208a1e86bb0e6433241b79432278c26c89bc81a306dc068419f8b2a0d720bdc17b033d05b61f6816c842b011c10a424f880e093a123c41f048d0d961d586aa86bb15ac28543538a2a345a12dc17f04b50d4610e86d686773204356428b8e220a2c1818be1095a2f52181c4af06050a2e3888b650e220cec1a88be70ada166414583530b690d6e2a58b3686a30d4455f4353903a3de426c8bea8357103c4d48a170356275a14ec56d05390d46388833d01d20d44067429d81420a721a8ca6b141a0cec293856d17d6165c2da86e5103e1d842a58b8f166e287432d8bf103d6027c46c8b02869304445c4433b8e220cea1a1c03501d90cee19d833d8b52048219dca0d044a08ac55f8a6b01d3169437a87e90b223ea46fd809901d2014a0a4c25f0092011c0a442ef85de19ca028c05103060cf219bcfc5005a08d216bc3f90cb60b5c491427787f2196c19082dd01860f4413b8434865b1c3459142d7851e0b62153c2a705ad0c767f28b5c85ef1c3461142f58e1a289a179cfa50c4a4152177c2a91065076e20c81da85db15bc2b68c2285c70fe42e182d885b70cb469542d18d322b3a166c57105390b162a69058805705ac01542bb981a0b720cfd02f1b1e36ac0cf8dae83b307647e040138d02004c33942b18e1a2d8a157c5710a321e4a14bc5250bcd0a2e2938a0c850b146c5f841858b12061213fc527142d09e660d8111142d09a65f88b8f16e229aa132c1610b4a1402131c3b302123b1a130cef905b5026e321809b06f50426131810904c1098e084826284a309443b3426387360e5c4f2426193ea0e645bf425997de) (ReplayFast.packedGroup 6 0x2f9c3a38ac8833f067c0c680cf031a1d1c17b41b18556007a0cfc19f031a06c406782f707fa29e456481db0f4e306c0f184d5178d076e0a28515173a133c087839915b9067e0008c1f031b1c440164137808a04da084cf7b01830f9c20781fc81570e543324079821e2b72037c70d16b501b608483b31cf100c631c86c9059500be03c85b4805b01bc00085a9006200bc3f7802d0e8e149c5fa8bb71fae01b4360834715c22ef2016c00100de00c401787ef0b5200b411285b1176e09e47eb8fbd083205dc3608ad5198e2ad2016c00119e601bc01780ab04f201bc0008bf50a4e00c4017802d171e1e9c1818bf10fde1a3c558819e805b15b41cc802d17e2044c16c87bb053900b63f787e90ca215b40168303028a16d42f3881d082e3de45b282550cda02fc13a40ab800200c403ec7ef0b2200042d48fbd1046211c21c84191fae149c4dd81770d820ed413982351cfa00145e086d11f8a3b6c757829306d213cc5e1402f800201bc018802f00fa08ac3a38a6a80fb00bc000806f006201f42ca8515015600043a3803080fb1d1c5fa402f83b60004037803100fa145467980ab000201bc018807d006216a401787a7046614d416e86c1018228e454081e314c1030628a856d0182152c3af87631ef21d6c401818d15a22ad408884e8831b05143968e9717961b2432f40c195322d240f18b30805f00c467980c1095629ec06084ab0ada08dc3b1875b17420ff4087839909d20a7401740c187fa14542b685b5103e1d841518237028a07ac34b8a4880fb086c5fa83fd16962a0c56a854b0ebe3de41038bcf0d2e2c7a018c5a90242068428a80310b2a10747de85a90242107434280c08063068428a85a9024210ac679823d044a05140c680310b6614d411982ec806310ac0d08cf3031a109c1f5823d0342051411281cf0b5204847de82810816106403e836302ee1114150876d198a00c20c6c23d044a16a4090818d07ee1354229418d8a2a03062008443084d01be03780c10cb61fa40c6822b0d6a29aa0c6c00100de0634060861b0b120c84347865b0fd21ad45358bf102220c0c1a9418d8d6a2fd2060c5a90d6a0482037c2610c36162432d87e9000216a450d8535059a01bc45f8279028a39f40868fe714d606345f8406f8c36162400085a90a6a286c32d87e903b6030432d87e903b600040a2806f05db05dc73e42cd97ea196c3f4821b0c36162450d8cf30ada208c5418ad516f2105c16685e70f72050c5d78233179d0986000826083d7076c2da85e703d610545304261847a1c3461d8261150e30ac0a28515044a16a4090856d09560bb42f34261847a1c3461d81450a2a16a40908cf30ada111c11285e70f72105c20a826117a50bb62058fbc85bb0fdc0bb810d062e0e7c34b886485b31a6447242d787ce0f94596428b820e0a2c24242cd8956309a151ca390cd62aaa09dd021070204ea14ec515044a3162044c0db011107ae40f87610cd607ac5554261976a08c45be421b84560894519406d8dea3ea46fd8039015201b438d41f7864e1fa2044c4211efa084c2a68088813b036c313871a8113054c04e816701121f24073804103ed01e62558be880733ea40548bb7081216440ea842102a6022401c80790436194413040078d662ad2000c0070002033a04bcbb71f5202a404b40018002001c386882318450a2e15f8332833719bc0cd427f87260fac18a8113189508ee2cb8bea800f001c2d284510001001e11d8007137908ee13f8227000e000411d8823141908ee0d182810475025e04b87ee84ff001c13f8711141909fe000827f0b3215b420d8fbd135236044eb854b0ec2207c67385b484ff12ac50c42758ce22c1212ac7111605090e3888b36841304fc1044007800e095413c8711044a16642b6852703b30c0c2da4007800e095438885a902421fa4323881f0e7e1b1c5f5417b81aa036400f409780721a8434e80d904ea016417f40078b52095445f8001000e090c09082790b3205ec3888bbd012e07620bdc5a9069a093c32d83210c36182c2c4827f02120d2c34f80590cfe039429d817a84ff16a429d848a8487001c12a88bf000216a41db83b3024209e412187a70b320914055400784aa001c13cc711157d07661ad8a6a800f000413c80070b32095445f8527015715b413f87a7015607642a58b37090e2d2213fc56d015608dc0ecc761103e16d4255871117d502ae3888a6a800f1bd420f82a5080e093c00380b30156036400f81d9005509e619e82558002106c7de825482470fec6938123011109560008255104608f213bc2890d010956386800104aa208c54342558e1a000441182250b32149c12a842b08a608cc2218bb484ab08942cc856d04aa111c2da4255903e1d84335881d1ef23f94152825517a607ac1a6824f0cb60c841288b3519a909564118231176908de335854b165907ae40e881f1ef21d847f2866b170906c60d889b5044226920d8c22b044a28c20a0c225045602b63868a36800302b4000828b142e08ac1128a79190a2b22056c001051607ac0a082550fd21fbc0d88bb71f52191c3478107013e02b44e68fbd087210641c489bb13b627641f58315066a1ea43a78236815b09547d4809f176e041c3f7868f0fd2191c0d880ad044a2a4c7de843908320e244dd8a9d15360fac18a83350f521d3c3818a9e84ab)) (q (ReplayFast.packedGroup 6 0x23c01c826b17662a1401380db019609d40f081710cde0f2461c825100ee30ca013c03904d6023c5c58a2517662a140878b4d083e31e456b8bb11872009c32c84bb067e00ac0f5831b02d60e1c35d819b0cfd00ae09c81cb0056391c03d82c11bcd009e3d08a85169a30842a5875f1ef20364013408f8072107c13586f503aa16442048089022a025c5db8fa90172023c19480a906360404574837b0ad2169c27e86bb0d720ab4318829901ca037c28f80cc804f083410580bf027e009a0f5c07b091d07a62108153042607a407641cb8272072a0e9c10f035207ac03c403997ee28945bd8b4d05ae2ecc1ca81f715ae2f6461c8305081e1bd401c8a850452043c27b85170862074c71e8c211d721f3432c84bb09c61d8424941f7860a103c111843103e31f2c7bc8a9683a704e40e981cb94fa38f20d2c7ab0a921e1c2a381a48393022c0e4405783961b0402b8bd083d707ac3ab41e982ce01ea0d5c577062e34341a781070d1e16ea0d3cfe5034e354c3b686cd0355074e29a85111d7105ce0a1839302e506ae3d2816c82c310341f384310f9a0734087831502c106662aa8e99068905f65bd82a317a105863d2876103da07a419983350a820b0c15c82c6829b0e6c0cc4149845207341f3810f068d04a61d9829f022b10242c88f9d0291042e5108fdd041d03662c480f881071b7c13d838680e7012c039808302162d3459080d906462ee4094808b014215ec1f281ff0822087c27b854b0ebe1d943b18f790e9e1d1408a8bd118660c0c18a8c390a5a30a43d0846f041a082c05f813f191e071c253828a82532b5c048811d985230e42268c14822b05f45e840d9950a03647b88b0d162d03662c884091ee63ea407e80d9067e09b40fb4083809601cc041802518f22b5c10f8115176604b46198b2107460c5c20f826b048e126460a84490d6204fc12a8c38822b2d340508323072e2c8404583a904d63d7460a82950c62097c023845d1b15020e542859108123dcc7d483bd010501ce5bd807302172ecc3d380f99866110460a4073969a03e4025811d17a20c54025840f06460a84182834b043e2b5c4c680a10af607740e683e5063a30cc2c4812903561ef41e184b30f621d7c32381f11f6a045408583c516422d7c0458c39165e1b0461487911b8e11bc09f814d042601cc05f81d282532f44590808b18f604a467a816116d214b4069804f038d04a659786c11a9104761f28a8517a216447b884091ee63ea46198107013e0c2415083050f521e5c1b082c881f3012c10a80f9169a2ecc18b83a302522b5c0a9815f170e108418580d3011604740e24129825230a207cc0f9169906ae18283e9039a1d840fd81f081f3103c18281ab043e2b5c5ec8c3901420cdc6198b2101160ea407c4215809608540258a85077a2eca10aca85064616442048f731f52020e10a80fd01062c821a5cbb909ed042608484d8868f15ec0508cf90ec61d14391838b062a0ccc48384f6868b0fb4626433b87da1ba434c8b3e866f1ba47078554864f01fc00f431d82fa3eb4374417d822e0c22094c21f165605f2039c71700e5047608e8129003d0a6e1c1883f05350c2634c835e86072b5c5e88b4d192a152a128c4bf0a1e04aa025ca2504a2289425e804b05f342742bf85371a25012e02581251446113450c42d98aaa383c38342cb93e63e9c4e54251942e127c1bb413b941a2894025813b00ce0bb20f7c4bd002104ee09d82d905d904ee09d89bc836f166c602413b843e26a207fcf7707a20942047cbb71bf6107c1949021027603fc392838680972894025808f1b02285c53183f915c612f435a8ef708720f444d481b7144e15ec3b683f50ec207bc04f8ab6811f012c5128a17011e1e141fb88230502289c4eb89a913e61924165408f942e0bdc21c84bd13960eac17c808f13e626f44ff89a903e642742bf8a1e811f023c4de42f983fe10e41d582f91352275c59581b685f312f42c289f313fe16fc1b385a114450bde21c83a513950b7633f861f18da18ca02ac0a50921012e5068a2500961c3c5718a268097289402a8a17141a275c16e804a804f09d420f826b10a6078433783d70792009c1c3404b85da26a42a5875f1ef21b6c4de8411097a160c50c859f041a02fc02582f713e5012e20183571f6a1a8c34f805900961a0431182fe85ef152c3af8f790db626f42088a190b3e083405f8763100612f44e582f7144619141bb42f784ea15543968a1f13fe214c0f0866f079201da16ec2dd05db1c3c51342dd8db612f4030843d1a261fbc5db85a10d1e041c2848593137a287c50c8a23039e10442b9846f097e13743ff8f790e26083424e8cf083570e5c27b405580aa1c3c5064055944a01540338a2680ab289450b81ab144e160c16c89bd13e6278c16e84031f6a191c4d4805513ad06ae51382d9137a06ac1cb8a0c8357278c0d582dd93a226842a5875f1ef2136450142d9897a0b3621e80610b82168429b42cb814231d2151c40f07160c541bf80c084f32684502811713cd098622c8ce284ab14344e04237861239f2036c17700d908d63888be48437051403c41fd871a01e603c866a83d714fc39341db83b6295c0898a7683b7043c0888b9a833f105435983d880fb06340f581db031a07ac0fe818d019e067c03e81ea83fb1d1c06741eb831a0bda0edc22f044a) (ReplayFast.packedGroup 6 0x1f2044c1cf0296022202bc15900ad022620983150b2a0e3c28986b301120dac2a3836e82bf14b4262826482bb1acc5304157862a0e3c0cc412f957e08b451c40cb8b320f72012c71b02ba055c01280db08460214045812e805f00bc03e800101960bd438887a702be08cc506415f9446057c4de417d895627ea0b8c9f9133e152c4e7416f8f8a213a017cb270b5204841918f21005d05864da89970a9626b20a9c5710ada2692065c323005e032c03e82f508061c4441180d881972c9c065412f83620c02094c04f025200ba075c0eb136904a609482f5025204bc4de82210e1626a2097c9bd044e2832094c225025e08bc11285a90252063455c402f805a013c017815305ea1e9c4de823302bf287c0f189fe82a700bc1fb84d5005a013c017812f028a1454278817702a61b0422284f10b5214e46604153809e00b42788177005e04bc0a285150b5208da097c12f047900be3888a0d02a601f2016c02d005e29c40d08d0900fa288a017c02f14e200b2017c02f005a00040af82251a120bd20afc02d000200bc7c980c70002342417a84010ae23fe4293839102b7166426c84ad0db100be0168a71005d05460428326805f00b402780011a1208f2016c71102b615b40a88153018e013c55d8599005a1c345f983bd0f4e299c5f6822103ae3de440e802e805b00b4503415b82a2054c11a41518e22056c0a98001018e16a40a88185024105460008151044229ac2d483bd0241054626680cf0b322fac25584d917e23de428d815082b71c440278abe82a72c9c19e40c1897603020a4c56f0ae228da09dc6730c3e1a0a08ec0ed1a1e03c2063cb55018e29c408e411f8296067a063c11f018e27643868b53025f342403e411f818e1c445a840c7809e047c4f18233027601f40978d09018e05242b8870d0a4e2d6c5b98143082a179c2568b6a82931c34527413b884a3e4c0168b6e825f08941158a2a825301740c5411f823e2c9c38882b0823f1c444ee818d16c104763888b6481f312ec03d80f081d3176c5b3404f809e03a43a3842681d3013c3888b8e81cb1acc5c240cd8e1a296a027c711019a28f40278beb17ea11345ef404f809e2d7c1e783c504a62c0a070c6b31791033638880cb0806033406cc85900fa2832066c403203d032e2d487eb0241030605d865d091d02e6360800516ba1acc5bc40b5810e03c2053c09f091d025e23a854a808b011402080e6811f03bc07384bb0179022618a841319121252041c4171b6d01b6013812080d301a47e9800880bf390c71981911b1d00e60068812804f009c172803880770ffc152865b049e0c8430d869f0aa201641bc867d0cfe00ec31180e105fd008e31280228073009c30d85890071014e21c80a7047d013e5b4815b029d009e013840310b2009c3d3803981f23082015c1c5011623da013cb4d1766009c0298027007200ac0368b21097619640458c8f0ef6034c06b80b5009e02e402f883d038e07141e782c510a900e6013802b00da020c013802b1ee22a1401c8b7a8107196425d80778b120c3433f86a10d3a0162039ccf5009e139a02bc31b023e132201ccbf715ae0e5c10f81f1018100ae013805317662fdc013803900ae2a140bf8bd1186600ac18e84bb013e1dec59040579766009c02b8073004a2dea039c0570072009c5fb8a8515ae30cc5bd821f072e1a641288c7718722c84189816507521262036c17f0055015e013817f05c2015c0af8f8508422f640a9854d0056196442c830d078e2f04036808280af00e402b406d8a66072202bc9ef07d62fdc5428ad718660c1410f839718dd00e6013803900a719045904039804e05fc811802b97ee01cc6104027969a00e40158d0907fa1d1c013805300ae16241ab868f1766012c40c8a85011e3eb40b6405780a63424025874710322ecc1c6808880a734240258fbd0b22211c14087ef04e610e420581070d1e0e245d98b7b186630841f58315054209fc2b98521034900e60138bd080572d345d98bf7005600e4029802b004e28941d9839517a201dc06d8a8502c2043c0e68423081a01b4525813f02d205bc04b80570173196425d81ea812f0c541e0854116860464364816c80db0c543608b2f18723564274806d0eb101de1ca8a8502c20c145bd406d87d61e947dc870480af2a140a48c2080a700ac0c5802710720ecc35780270056062c0368839076633ac51280531d6a015c2c484c500ee025c32c84bb1d920b0415f8df31d3e02d4816825f0f320b14276833f0ba6173c7e186bf0a0d025e3e78c9107d62f4418a87bd0ebe023e542854b184101de15a82b7056637cc76482031d3d015e09c8a7d1c7d014e013802b0316324441c83b319d605f2015cb4d005603a408e402b80a6102405c813b00562fda029cb211766009c204811510720ecc029807700ae02243f787e90d421a7432880230c5e09ba036c7d500d902266198ad717a2044c290814304fe1d740d4405790b2012a029c5910dea3ea46fd8e9f1d6a015c15f85a500a604bc7644077804e0ecc03b87ef0fd21a8434e8651004618bc0948c410fce1a040728fa880ef009c28f853b04c5009e21f8026807328941148a84804f2c8401c80270112062c03b8bf6811309ac06d80cb02a61c6c0f081670556007c04380e701de011c48440778812022405c813b0057088c56b402797ee)))) (q (q (ReplayFast.packedGroup 6 0x37220dbc113036d060e73f8db10306391a0cec5ff0bf63a9a0c4c6c1000a061e58f86b315f1017e0c4805f030e060c0ce8e7c830f36bc0c38d9883b3154484441d781b209620eac5810c1e156424641d387322ec20e5c11102990176819805d009507262c1863e833f067c5fa402d8d0a00b20e2c5a100c106de1c683150d361ed20d9c873208106c61e3890a834701fc045827a804f11a40d040018002009a025c0010095068600084b4833300045d2419180022e0a0c6c00117a1062e0008c0682fb00046194171800228920b0c0011425057e0008a8482bb0004590415b8002304a0acc00115ad055e0008c2082a7000461e414b80022d320a4c0011829051e0008b9480af40c409380570a6202a40aa8151038d050601e8fec8017002c00b85aa825f03146f38e3d1c720a0c722412b825204ac3878a6a825708a410e8abe82532fe41118229146d04061f48755090d03ae1e28e4e80db000403640d98002036407580270e1e30da075c0d901d612f40308d130a62304461780750882307a075c0d901cb1c3c61d40d9800201b406c80e50202019c38780ea82031c3c0338a8681b31c3c0728101072e12f40948ad900c2344c298807501b104a610f82511a2614c4605844d1849040653d844d14e903ae2d188dd097a07945e98157186903965cc844d174103660e68ad1159a2b242aa8577033211bc3ff83bf036d033e0678aa70d262aa2067c69505a103360668b190d2a2bba066c6930d322bc2065c6a90cae2ce2063c70f176902660008bb28113073c1f786f1062a1dcc107407d80022dea037c0011665014e0008c288077044c0878a80805f02fc39e402d876a10e2003c15d15050006003802f005a00ec3208053084e01bc684800080a700bc01d8641000e0224684807d00a50226017803b0c82001c0d082f500023e4c20085710456133c3af8f7901321c34293839916fa01e409f8089014f10742f84099805e00ec32082f5000e06840008f93080208ac20d801b019608f40ac84450d2e0e9413583c707920df410482fa81130a5c11e403b807600bc003802d15e501be0038bae805b3c84016403b807610e401740538002288a01dc02f0076014c0008d090659014e01d802f064615741968d091046014c0448cb700de29245f18098812f1fbc048cbc120810226017832d007615741918a9104422924037cfff03f21fbc5db8c4703660704281403b800e2c7a017c71100de022450685a9024200bc11d803b204629ac053852517bd01be2d48121005e408c5358b27171e08ec5f5803b00dd02262d48121000e2fd40178beb007621641e2902314d62c9c5af896b01120364053408994d62e3c037cbf1012e2f7a01dc5a9024200bc42c83c5204629ac0038bf5032208ac5af8a0c805f001c5fa85a90242033c044802f171e00b401d87a7077a02441218bf114d625ac0c8851b00de2faa017c0070112033c5fa802f018e29ac066815f12d62fac2d481210b12186c121806f01b3148c5ef40cd94d60c8c2b68bf1050a09a409587610a860712017c0070112033c5fa85a90242031c535802f16be057c5ec83c507a22fc45de8315071e0cec04f80a11f76090a063c0070112033c2d481211ee202b65f8844117bd025e25682ae81130004503814b17c901be2b88096805f04bc1108a6a800f06c40038823000e06c406c81cb0a2a01f425d84010ae208ac01784270cd6043c080875f0ec611147bc875b031a08f4336829d017e0e24196901707920782027c39903a5001e0d8800700a606c4003804f00fa072a027c3f9154a0aa40c5400783620224003804f00fa342421c83a50659013e0d880d90112001c03e8d09009e050403780cd018e072428a85710e1a2e7c0ad8b9680df05040568367089e01bc2b88350815b050428a8149015a0404232404f83620364044800700fa342428a804f08720e240728401088a15c40a3807881cb08ac200408994e204a2003c1b103960ff40038fff0d2e272a003c1b103961d1c68480d9000e054c0d1851302c205f40b8836701d5001e0d8874709e219043608089000a0394003836715f1001e27886c1000e0012044c0d901122aac1108a5c81130364548822114a229340448a6083970bd40d88641065907263868aa882c301f42ca81610b6905f64f684ab13d505c60be89f882c3207440f8f790ec205c40b041c5903e076204ccb1315ca026458841b18e22066a053c4bb014e2f7a0d2c27902c60d22053c5890c36090c04c80cf014e12b45f540a78b1219642b8861b048616d440f8761014e33e204cc5710131067e3598bbc83372f7c2268bea832308840974163821e044c5324101828e07f206cc1910fd21fbc2c886f503aa13c42d4902301b21d1c3858fb1108e058c1398329020208e20b1c65102c50366388819101b2066c0ff81910fd2194481187ef09e216a40b1c5a702c5066e38881910336036620480d883371c4455f8191176e046c6fd814f1ee23ea407e807f0fd213c42d480ef0a662f7c33d8260832316a40908f9300fa10e417a83b10659058e7b883bd0c0e16440ea86ad0d120dec00a801d02c5063606d81e882e31cb40b8418b8976197409d8d6080bf062402f40ab845202aa0c2c2450a3d054e03e815282b30894103402f82fe00ba094c323025100b6191802c829711dc0c6407d82fe) (q (ReplayFast.packedGroup 6 0x3cc604411f822e2f0c0a487630e8a1d6c3af873b1b06045453a857f023e012c087816d09d21a3c10082f1181d047e68484b70e3a19145618741181d045e5e187630e8a360c08a8a750d2a05b450a402b893e00aa08ac115024a07bc0a4411582162f7c0a484bd0b0a3ef479f84190009042e0859015038a00aa085c00102290316085811700ae031208bc1470316044c0b040c5821603143f79018822b1c3c0ad410b82161b2436e8e6c821739ac3688e7281f7127c21f800481d314c468940d596d601345ee40ab97222dc45fd4057820e1ce4062402b81aa2f7c80a8c110056285402b8a7501aa2f7c07180e901f62b140a480ab06321c7460040ab82162e64074814901f62b1428b87630eb602ac274813f06b22f0a085c0e90292160c1f484030f4e0d5c605868f0aee24044cd40e9821e044407440fb8e1e05340e58c17021e03a660587a71731035602b8a75182200ac50a851701c605240748b99021e0fb41cc80d5158a05145d8835d0e920eec3ac8c170f4a03ce3f1820081ab00ac50a80e917320e6402b8a75021e304428b80e302921d1c6aa80d5182d03a607182330009038e0158149024a12f417c402b805603a409280e281d305246428747083a29d460b8ef70e3a2cf42588fa31802302c7e48b9881c73ffc002402b81d2305c5ef81491822015c53a80e3000a2374562841107d2036418b83a3080604b4605850f097e06ac20181490b06018425e8ae300ea0d5c59e8c010e5e152c015875f027e0ba2074c70f17bd038e5ef8149024a168c07140578292015c0928c850b462f7c071c0612029015e002805717be0fec34b8b1080af40546088149081203ec562805701c6285202bc149081203ec0928b110b0a298c40480570752022c7d48bb7022a2e64605815501fa0e5c34c827105363b2a071cab10299017e02f804a800b1b040028c110d662f0a06bc64102b9035609f8748813b106c04e40bf8b4a035c46d409b965205b202cc00102a5013621c8027009a0704689404d897a10e420d80270b8214c40e180ef017e14bc1d88fbd0db600cc20d8685087201343f08b1b00b22a2c08b8a2880b30e2457c8af320062c7a026cb09151e2bd40858b0a804f106c21b83c70db600cc04d802d15f6009c2c084b90c1e3cfc0ec855702ee1234082807a804f12f4025841b086e00cc016809b07921a1421c8d811f7a3edc36d82e1084a038c06a805901e202f40149039008e013414482fd0cea03a424f80f3024a27dc0c18d99004e39ea079c6c10fc2047c0c180f3000a17e4003810f025d03a607487e10282047e0c08195023e368c6ce82bf1b3505063f086ab033a03cc170803b025f09343c087830f3e41141878e7705be36a2079c00308c2369a074c125018a0682026c0f101c6035405e804708da16b40264059883610e421b83c9006600b40718afb01360f1c7de86db051a0a4c043828701be05ec02c849f02ee132202cc41b086e0f2417e85c100960f1c21c86851f6e0b8421286ab0a6e3fd43bb817501d21ff402c85ed01e604bc08781fa825f2a040898a5c823f2934087821d152903ce08f830f01e61e747e58140823f395c22f8e5881e70c3c15e879b18c637a2074c125025d038e17d828701dd026e04d841b1f7a1a1409c84e31a25026e20d8fbd0d0a04e42bf8f010066106c0168fbd0d0a04e42bf8437079210e42ab809b05f60a1c07785b709c9026e2ab841b1f7a1a1409c857f09ca106c7de86850272127c21b83c9078e00cc36084c7005a041c1f184391f6e1b6c28485b70d820e2402685ad00b218c434186090caa0a640258071013604940f28007043a2b54359844d155d026e3608005035e001c3ac876103da248429f857b158e307408f8bc4809b09dc17e4033883608c40f581fd1f6e07747ff8fbd1b02311421c843706e60dd41e483cb079a0bf40f486250066155c2a685a101d207c425e8d130136013431981331621026e276853680670bec17e86db05c2183c025809b006603cc71080df01c616fc2bf86ab007607dc09287f103f3033c10e86950d3229fa0fbcde71c7a392c1338e3881e70bf417d860f013600cc02586db03ee19dc33a85e10b7e01642bf8607007604cc09280f31c9507de17e82fb0c1e026c019804b01aa1b6c25e85bf01e215fc05e802900761f8409281a183061f840d08e40806704e4019868a83e3174c70b40e981d21b7a0eec1dd083608c47de8a5c83bb106c0fe8439074e0e940ee8fb70db608c45da89f3040604e45d4869303f106b662281eb083607dc621871b04fa06b20f5c1fd08720e9420d8fb7164608c421c83a5074e07ac0f882031395081e2c180008407127c36d83891a2614245798a910afa087410d8b1e83fb10e41d2815c83ef07f41e4878483e307ac21c81f103ee05f411886fb03321aac0ee83a702720444725841f043a10dc1e4815903fb107c06d884506e206b20fbc1f104621bec21c86ab03d607741d38139074a1b6c0fb81f9021e392c10e8a9083f31bec35581f903f704445d441f99c96087455541f78db607c40f582310df6033c10e86c9000907c621c83a7009605c425c85811e9e17020f5c28108720e94524410d821a02320bac257063e05d20f4c41f1ce1029631e80a50ce506962908c0a82c706940b18a5283cb116c22b8f58820308a408041e388ba) (ReplayFast.packedGroup 6 0xeac1fc80d7000202dc642828103ea349c08d800b00fa011405786ab0332061406380f705ce26e20a8c4bd0976035c0258439074a0eac35a8127824e0162099c4bd00d9049e0af81590132023c0c6411f82fa00ac0ab411b81ae14ea07cc1fd00d9003e007808701f1043629d810c820b07bc08240b1821602c2082c001190a048207ec1c31df503de08b8dde81d3045c6de8ef31ba5039608b8dc081ab045c6c940b1822e3742039c1171b59017603984bd00ba05fc2d985370b8101ce25e805d02fe16142e08073108e10e41fd843708321b041da85370246138c040813101531b2404bc10b026501ce5fa806b81ca12f402e817f0599017600e805d00e6035405880e901aa02a425e8585064a041481a80f701de046c04b8bb701c603f40e0806b0529025e25e809702372eb43558c2d0d3204c2082c0a901ee12f401640f78116054408d8bb71639035625e8fa90ef62c72039c4bd00ba1bec06a811b024e077c35580730152054409840d5897a035429880f681ab16147b983c70fda02a437d84bd00ba077c355811f02a204340dc80d50209047e25e813080e703c40df810c809f08740a2859d0a2e047c087839900e6013c1dd87590d9231fa0adc3a9033d04c609881171ba905565218b0115fa2bfc56d82d915d500f601e80028263049409840fb81f604e412c8e6282a70fa41f38a4c825f29fc087812d974e044452d40c5818a2f9a055c12f04662f642c0812d0096054c103812b0155040e568821d04462992055c12f02aa16e42c0857f005e08cc096804b02a6081c08581171b5a040c72080ab018a00ac3878c34820704b4097857f02a6081c2a6854f164a0cbc1f88a6f07420a440b585070c06040a0aacd13025d04b6097852f02ca04b2017c10b005d054e2c2812f840e08cc0904089822a3d0a031c57b0a9611cc097402f822a3b4200ec01d02a626f200ec01d141a00bc4eb804b05ca0bb2017c01d0292007450681710096018c4f180891432167c25c902313521964593885913e60f2403b8a1f16e207cc3af89ff13963de401781e081130074506804b043e408c4d44063803a283402590231352087c59389f3072e042450c401d809600746848a26803b007417b89fe803b05c40aa89e31432054c4de80c9003a275c150804b027a288c04482ca803b054c4de804b02aa0fe40b881ff097202ec078811d01da018c00e815b001a00d20adc04b02e212e405d80ed01e2018c1ce843882ab01340b8415382e21c74025414d836a1a5404c414985da28320a3c41f054a25920a0c32b1ccd04fe04c869502a504ce08b8dd68263042c6ea4043807e010c0d8411f843a047a097c0a10c921212011c687004504b62a7825c821b042c0868f52803300640ae400589520012092c4610009046622f8004822f1174002411588b60012086c4590009042e22b800481131054044400b880a002a07dc05704f103ce21280d8816b02cc05a406180c20002073c43d0001038e689800081b70724000406780ce0002062c70f1845026e3878c2a808316143f680410f9101e610e810f082a050c03c853d034d01e61cc809b00f21b3408c401f810e020400f404980ca0432022c049018a011202fc1c700bd03562ab85be802f003c00b808c806b00d415340ab815629aa068cae3000100860108004818f007400b80dc818b02cc7e78038815704445f8409d889a0012047c21d021e10540a187a11a2901ce28b835c80af05fc0b1403b8076031a012c66b021e0b3a010c45703c5006e36d80010e36006c02b81ad00de1b0406280730042009429a80d1030a0eac1b281991ed5008602b80210792407a039c0c500ae06b435a8c850846036c7be854d0aae006c38d80d501de039c25d80210556023c0bc81bb00e5008636d8057035a031400d80db01de008404e8679076202aa06ac6db00ae06b400d80db08463df42a685570e3600940c9853909cd031621c80568157001429c826080af1b6c036402d82660012015c441000b042c5ef800501c605240028125083a16946ae8169014604546c1874717b2344c24f84ff029e00a42788685087200b4355805702720db404380c51b2e08643148e54800b0524015857f000a12f484e402b800a03cc3a38116800b035468480f3000a00ac08a8a7501f602ac2bd866b173103ee06a80fb0291047e08781d281ab03cc015811514ea047c0e8866b0af62ffc5b88c090732043c56281490216035420b81311762303a08fc005173103ce6c18a14800b360c50a800501e6045e015811514ea045c60b40058292160c1198005097a3cfa08bc4a1181503ce119811f000900ae01580f30e8e2b12079c14900560804347876310061d7c7bc8d83022a29d407987a7142a302c0d281110aee13742a18fe5022d03ce0798b98822f08cc5e1402b822e00ac0a44117825a045c079811514ea2b1460b8b9918160fd41198173178504b608b87630eb605242d1812d0b7e17042bf85090292355409f8d83022a29d429b8bd917860e4c0d48111181504b625e8148822f05246c1804b0e3a360c4d9875f1ef2045a08fc49f029103ce0a4802b01e5045e0a48d83009a283c26c89de81e705241918d83022a04e402b80f30df61aac34a8e4a81e703cc20c8fb7182d03ce08b8bc3062a045453a83ed06461d8c3a281491b060e3c0f9811f00ae))) (q (q (ReplayFast.packedGroup 6 0x19040b7404d8146002c057801f00be0e8c1d786c902de025a01cc0a30016007c07780f1012a024c06880670daa00840e08bb7017a00e4026809107460ebc0c34091815e028c079815b0121024e05786ab03660ebc02f407d801602c4057809300fa1aac05d83af036600b205dc0af00fa024c02f407d812601b603e8075011d017e016802100be1b840d9813080bf00b401086e10daa18c409887ad012d016604080fe808301040c081088083042c02c403f8216397a019c11b1a5900662108127042d005608581171b3d003e0968323022604ba004c0090016013407780ed0496003c302864d0c661764029400f8016002407780ed049600fc068806d07f210e400c800b00de000421b80fd03662c9420c8cb10769002621c80079b02005404a87f501be003c0208c6501760344036800b0012031c01c83f9051e0ec401981350096017c00380b50d5604c405c8073821601ca05cc0cf03f2087452c869314b5001e02586c1001602e400380968173002c05c810b05d501061d58a72801f003c2488040800f001c10e8ab50d662b52020c00f1b02002c02985d10c65003e6c08015012a037c06e80410c3e003c005867e801f034403683f905a610e421b809d075a0f3c0d98b25001d0106068800b07f201042ed810501960274066813080830104082c3d11ded01061fc8491057500ce30f82ee802b013401c800b023a03c400a804901fa10e2006c02d013a06e41c284ef007e00cc025800d020a03b41088109005e065c04480410d0a096a020c1b9022900360dc8385007e02740068017070a00fc017804103cd0036006804d023900ce0dc8385007e003400b80f5121a048c019811c824706e407a84ef0912079c0174115813a10cc1db41098216048a044c10b0111039600580e18216039203bc10b00ed030e02a800b0d8a212c341405580161a0402a867e811b002c046839d007e123c06140c986562baa058c6c90261028621c80c4813f002c040808e813b002c000409b801602c203bc00b022a3caa034c09b17d5013e00580ee8093002c0374045983200ac612402582521a4c081400180d2013c03780af01a600040228fb708321b0423c813300920074012800715aa08740858e7a80d3013c03780af01a600040228fb7083200740998ad502862f3a022c0d3009e309c069806f015e04cc050808f0b26000400e804f15aa017421c8389009a14245418b79187608740648417041a1db43b0830703a2027c5d780f1046601c40228bce809f034c03780af02660274566806f015e000400e8145013a10e402783a51629013e06986c101c20096069806f015e04cc000804902163a4a000c0d300022fd4069819b000301bc0578133003a1c3c000822304522b6423c8a38800301bc057801d02660e6c3878509009e02740008c3b15062b5406887a716962ebc0848b7900ee196460f857b022e0092027c0af01362b3406887a708f2054c6138a7b1742013c00e404982ee10e402683a500d201240774133813201bc04780a10a6d049e2108167031d04860858120824704547324121822a3d5a08fc1151eb1046e16d81408187030c01b8241168904660688403160d01ae0158afe800301ac000405d80ba0002013c0270001043e09e800080830104000410d955a0002026c04d000103fe79f800081f3075400040f783b20002008c011000103d638e800081d7183c00040d78aea0002069c645000102de2d08000816b14ac00040af8a620002051c52f000102862bf80008133168c0004093896e0002047c5bf000102062c2800080fb1604000406f8b820002036ca630001016608a8e90801f0fdc1aa400180da00047d3815c800303e40078159031a01b402c80990002057c04780d702e1000603680d701f201b421c80591f26055c2bc809907de0634037800b02e20ed403e86830c8e00040778081024606dc0be4001800216b404980df1a4e0664355810c8127172c14c407d80da10e402c8f9302ae3ef4037800b0cea0a4c14783d302961924058406f81f20164378800b001e000433f86810c8e01b40ac818d039e02840b8815d1f4e02641f7808f02be3e4c7de828102ae0f4421c807d0af20a3c07a814b05421c54426813f0dfd014e09d867e803f002c016400f8002048402980bf0142057400580f900b21bc400d8c85014e028c0af807d02d2034c0e683f50afa06340a7801f001e03c4025809f00de0a84049810f0e2a1d7c102409382ba10747bb809880df057400580530146029c0b4814f016a052a029c001024203e4050815d083a3ddc0b880530d8201bc005853901263d547a68125023237841498f648143035c03640838016053c1a140639b0a300c341405387320e4c0c8400b897a000409084bd001603e40c6400b816e002c05784bd0976129c06b804b00a6055c2bc864908de02840ac814300c6020c0af876d0e7e121404f8d27023d028620e8c8502be1a14050814c816f002c05784bd000212ec25380b7009629c403e80530502057c0ab813f08de32f205bc4a7097612f4057800b016e01f400d8158816f02dc0ab846f00a502de03e828102be055c031c21d00c5002e25e800b029502be25e8058808b167c10e814312323f92005c4bd02ba002c33b84bd097604cc06b83f901fe319480f8437009603ac05b8126801704cc25e843902a2) (ReplayFast.packedGroup 5 0x1a0400480230d56141421d8507068201940068087006a05a40158102805f002c0174009809200540058439000214dc05b8059021e01840258009010e3e9c1498365002a04e4005803f005e048405c80d702d2053a004c0450092005400580010a6e02dc030810f001101160058001002a012429b8059002e29bc087804b001a00fa00cc015076e00640954041800a004200ecfb30082005400e404187320e4c1cd8bbd171e00c405b800b0156023a011c63d004500e604e80388033026400c403f808200ba009c03f0016031401880d300b2004c00a804b08720a4c1d5813903b6042201fc0c5002a012c005803100b2034c00980a10756076c09c803f024a035201fc0150272042c6c94031801600540284013818a00540058049004e000429b80ff016e153c00480130d0200344924009806219d402a86b5001100c600a802705b9008e3038022802300440188ba108720eac58a4031962a027400a83230022002c024853700b204e453d8c25003a044c34c8399006200fc1d28293179204c403c86ab0e8e2b32018c00b0211004604e8beb002203d400a801d159a088c0188a7b07d20e6c02680490a123094387848702221e2c0808c2b0ec601c40688b270cb206f43a2809b168e2e843478338806300448118068802301a40688011002a012c0058beb183229ec5a382290a96019c3af8acd1ef233a461380d30089004600a804b00160204008806917d630645668223009a039c5db80ff184a041c02e8573006101460008038809b104456640398a6e0122019c00b000200cc00a853701c500ce103800b01fd0056005806f015e028c0858015038606fc0458085087200e401980d1176e013406c8154809b046418b800b08722c4c0c4842d00d500ce05180150016070c21c808b021600cc02680511086016c7a286c91e8d016e37086d51ebd014604486e1024100ce057800b002a070c21c8085011606fc08580a30d56018c028800300661aac421805b1e8e1b847af405b8d56016c5da8f450e1e096202dc6cf1dae3cbc02d8e6680a310e4028405b88520322028c6ab001600bc03b8089024210a412c404d811606e40e1810b001602bc051887303661b7c01780770112047c214819f00b6068c1c14039802a070c21c807f037e06e4244810b001602bc05180eb01f2155c03a807b1076329c36086ab01b2075c0cf8f5e802b002c00a806d015e005400580a3005a01f404b86c110860ea402f40158016028c00f8015026200e441f8096802b1a3c00a80db00990056057800b0146007c072810b0dc21b2401080970376070423d801501aa000c02883311b5a10bc26d8b891ffe)) (q (ReplayFast.packedGroup 4 0x2400580150292001404f810b0272035401d8056800f002404e8011000a01840d98015001601cc0708131000e187c33a863301361bf421785d117f2009c3394007801603bc0788011000a0184039801501d6027c33f804b00aa007405982d50042006480f80068023003400f4005802a02dc01c40018016002407880170092002400a800b012a000429b80b701fe027c0758207017a04dc014804701c2004c33f80110a0a001409880e90006035419885fd0ee9005e02780098066003400580170cfe187c01180090092005400e80f70002043429b8013016e027c01586330ba200440298005003604ac7628037011a0edc0a38cf48057002c000800d002e03dc0868013001200aa00bc00d0012002c01880b701a603ac009801700570a4c00e800b002200147918ec5004b10bc05640178016003401880ff0a9e02dc0758013013e034c30080090092005400e80170366213c0618a6f0a0e410c2d780110086424400283b901f63c8c2178ec48047002400a8148801b002400a800b0d060034025865902910036005802f00920054000853701fe153c05b80eb00c2027c341868100120074044800d0242009400d8bd9017e0bcc1db80a50a0e021c0b48082801b00bc024800b0d06000400a801d011214dc05b806101d6004c07f854f013e) (ReplayFast.packedGroup 3 0xb000200340164001800e001402480150016002404f801d004200c405a800f00020d9408783ab00e604c402580b9014e13fc05440018092000c003800b001200740108289006219d4000800f016a030400980e1004a01ca007c0030cea001c0058009003a008414480d10001000e00a80390012026c0058007002a0074010828f000a027c02480b50066000c1b2810f07560b8c0788131009604dc08586fd001e0352001c049016a00240058007003a0084147800500220c8c00180eb0082004a001c0090016026c0708003007a0afc12487810f3e0c4421780728023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26647 : (runProg 6 (evenMask 217) (s26647,get4 s26647 0) p26647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h34 h35 h60 h63 h64 h72 h80 h88 h98 h100 h103 h120 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s26647 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z729,(R Z5002 u100 100),Z729,Z729⟩,⟨(R u93 Z1532 93),(R (R (R Z5760 u63 63) u100 100) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2549 113),(R Z6975 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z173 72),Z4102,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1017,(R (R Z5177 u63 63) u127 127),Z1017,Z1017⟩,⟨(R u34 Z1937 34),Z6074,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z7305 u80 80),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4328,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1198 u88 88),(R Z5367 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2237 u99 99),(R Z6342 u80 80),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3202,Z7544,Z3202,Z3202⟩⟩,⟨⟨Z566,(R (R (R Z4648 u63 63) u103 103) u127 127),Z566,Z566⟩,⟨Z1409,(R Z5588 u100 100),Z1409,Z1409⟩,⟨(R u109 Z2357 109),Z6682,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z781,Z5042,Z781,Z781⟩,⟨(R u93 Z1591 93),(R (R Z5810 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2603 113),Z7087,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z267,Z4146,Z267,Z267⟩,⟨(R u29 Z1044 29),Z5233,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u35 Z1994 35),Z6146,(R u35 Z1994 35),(R u35 Z1994 35)⟩,⟨Z2989,(R Z7403 u80 80),Z2989,Z2989⟩⟩,⟨⟨Z491,(R Z4390 u103 103),Z491,Z491⟩,⟨Z1304,(R (R (R Z5411 u20 20) u63 63) u127 127),Z1304,Z1304⟩,⟨(R u60 Z2258 60),Z6418,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3335,Z7625,Z3335,Z3335⟩⟩,⟨⟨Z582,Z4910,Z582,Z582⟩,⟨Z1441,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1441,Z1441⟩,⟨(R u109 Z2409 109),Z6772,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5076 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u34 Z1723 34),Z5935,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2714 113),(R Z7194 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z314,Z4196,Z314,Z314⟩,⟨Z1111,(R Z5271 u100 100),Z1111,Z1111⟩,⟨(R u45 Z2090 45),Z6222,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7431 u80 80) u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z513,(R (R Z4468 u63 63) u127 127),Z513,Z513⟩,⟨Z1346,Z5476,Z1346,Z1346⟩,⟨(R u45 Z2300 45),(R Z6474 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3375,Z7705,Z3375,Z3375⟩⟩,⟨⟨Z607,(R Z4938 u20 20),Z607,Z607⟩,⟨(R u29 Z1481 29),(R Z5667 u100 100),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6821 u88 88),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3593⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z4056,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z936,(R (R Z5137 u63 63) u127 127),Z936,Z936⟩,⟨(R u35 Z1825 35),Z6008,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2780,Z7241,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z383 72),(R Z4266 u20 20),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1148,(R (R Z5319 u20 20) u103 103),Z1148,Z1148⟩,⟨Z2175,(R Z6294 u80 80),Z2175,Z2175⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7481 u80 80),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z545,(R (R Z4552 u63 63) u127 127),Z545,Z545⟩,⟨Z1370,Z5533,Z1370,Z1370⟩,⟨(R u109 Z2323 109),Z6606,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,Z7818,Z3452,Z3452⟩⟩,⟨⟨Z683,(R Z4971 u103 103),Z683,Z683⟩,⟨(R u93 Z1499 93),(R Z5717 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2515 113),Z6867,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3716,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z746,Z5007,Z746,Z746⟩,⟨(R u93 Z1536 93),(R Z5772 u100 100),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2555 113),Z7016,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z181,(R (R Z4120 u63 63) u127 127),Z181,Z181⟩,⟨Z1024,(R Z5194 u20 20),Z1024,Z1024⟩,⟨Z1966,Z6082,Z1966,Z1966⟩,⟨(R u113 Z2927 113),Z7321,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z462,Z4336,Z462,Z462⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z5375 u20 20) u100 100),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2242,(R Z6354 u88 88),Z2242,Z2242⟩,⟨(R Z3208 u128 128),Z7558,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z570,(R (R Z4692 u63 63) u127 127),Z570,Z570⟩,⟨Z1413,Z5601,Z1413,Z1413⟩,⟨(R u109 Z2361 109),Z6696,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3500⟩⟩,⟨⟨⟨Z35,Z3793,Z35,Z35⟩,⟨Z789,(R Z5057 u20 20),Z789,Z789⟩,⟨Z1623,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1623,Z1623⟩,⟨(R u113 Z2616 113),Z7121,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4156,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1077 93),Z5245,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2031,Z6156,Z2031,Z2031⟩,⟨(R Z2994 u124 124),(R Z7409 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z499,Z4422,Z499,Z499⟩,⟨Z1316,Z5434,Z1316,Z1316⟩,⟨(R u60 Z2262 60),Z6428,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3351,(R Z7660 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z588,(R (R Z4920 u63 63) u127 127),Z588,Z588⟩,⟨Z1447,(R (R Z5637 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2435,(R (R Z6781 u80 80) u88 88),Z2435,Z2435⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z904 u20 20),(R (R (R Z5087 u20 20) u63 63) u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5962,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2754,(R Z7198 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z320,(R Z4216 u100 100),Z320,Z320⟩,⟨Z1119,(R (R Z5284 u63 63) u127 127),Z1119,Z1119⟩,⟨(R u109 Z2116 109),Z6244,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7439 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z528,(R (R Z4510 u63 63) u127 127),Z528,Z528⟩,⟨Z1352,(R (R Z5493 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u45 Z2308 45),(R Z6487 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3385,Z7712,Z3385,Z3385⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4944 u20 20) u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1486 93),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2498 49),Z6831,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4064,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z962,Z5143,Z962,Z962⟩,⟨(R u34 Z1831 34),Z6020,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R (R Z2809 u56 56) u63 63),Z7272,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z4276 u20 20) u100 100),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1154,(R (R Z5332 u20 20) u103 103),Z1154,Z1154⟩,⟨Z2185,(R Z6306 u80 80),Z2185,Z2185⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7494,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z551,(R Z4564 u100 100),Z551,Z551⟩,⟨Z1380,(R Z5546 u100 100),Z1380,Z1380⟩,⟨(R u109 Z2328 109),Z6616,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,Z7825,Z3458,Z3458⟩⟩,⟨⟨Z692,(R Z4981 u100 100),Z692,Z692⟩,⟨(R u29 Z1503 29),(R Z5726 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2519 113),Z6904,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z767,(R Z5014 u100 100),Z767,Z767⟩,⟨(R u29 Z1556 29),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 (R u35 Z2578 35) 49),(R Z7038 u80 80),(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4128 u20 20),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1031,(R (R (R Z5207 u20 20) u63 63) u127 127),Z1031,Z1031⟩,⟨Z1974,(R Z6110 u80 80),Z1974,Z1974⟩,⟨(R u60 Z2950 60),Z7371,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z472,(R (R Z4366 u63 63) u127 127),Z472,Z472⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2246,Z6371,Z2246,Z2246⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7571 u88 88),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨Z574,(R (R Z4708 u63 63) u127 127),Z574,Z574⟩,⟨(R u60 Z1420 60),(R Z5608 u100 100),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2365 109),Z6753,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3810,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z798 u8 8),Z5064,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1627,Z5845,Z1627,Z1627⟩,⟨(R u120 Z2667 120),Z7165,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u72 Z284 72),Z4170,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1095,Z5253,Z1095,Z1095⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6186 u88 88),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2999,(R Z7419 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z503,(R Z4432 u100 100),Z503,Z503⟩,⟨Z1327,(R (R Z5453 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2281,Z6440,Z2281,Z2281⟩,⟨Z3357,(R Z7667 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z593,Z4926,Z593,Z593⟩,⟨Z1456,Z5645,Z1456,Z1456⟩,⟨(R u64 Z2454 64),(R Z6788 u80 80),(R u64 Z2454 64),(R u64 Z2454 64)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z920,(R (R Z5114 u63 63) u127 127),Z920,Z920⟩,⟨(R u35 (R Z1788 u33 33) 35),(R Z5982 u88 88),(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u120 Z2762 120),Z7210,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4250 u63 63) u127 127),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1138,(R (R Z5297 u63 63) u127 127),Z1138,Z1138⟩,⟨Z2136,Z6251,Z2136,Z2136⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7462 u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z534,Z4518,Z534,Z534⟩,⟨Z1356,Z5510,Z1356,Z1356⟩,⟨(R u109 Z2315 109),Z6512,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3413,Z7797,Z3413,Z3413⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4955,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1490 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),Z6858,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3632⟩⟩,⟨⟨⟨Z141,Z4074,Z141,Z141⟩,⟨Z970,(R Z5152 u100 100),Z970,Z970⟩,⟨(R u45 Z1879 45),(R Z6042 u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 Z2820 120),Z7285,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z4306 u20 20),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1167,(R Z5350 u20 20),Z1167,Z1167⟩,⟨Z2189,(R Z6319 u80 80),Z2189,Z2189⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7509 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z557,(R (R (R Z4586 u63 63) u100 100) u127 127),Z557,Z557⟩,⟨Z1394,(R Z5560 u103 103),Z1394,Z1394⟩,⟨(R u45 Z2333 45),Z6656,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3464,Z7846,Z3464,Z3464⟩⟩,⟨⟨Z696,Z4986,Z696,Z696⟩,⟨(R u29 Z1508 29),(R (R Z5737 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2524 49),(R (R Z6934 u80 80) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z774 u80 80),(R (R (R Z5035 u63 63) u103 103) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1580 93),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 (R u35 Z2589 35) 49),(R Z7071 u80 80),(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4136,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1038 u88 88),(R (R Z5221 u63 63) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u35 Z1982 35),(R Z6122 u88 88),(R u35 Z1982 35),(R u35 Z1982 35)⟩,⟨(R u60 Z2962 60),Z7390,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z481,(R Z4382 u100 100),Z481,Z481⟩,⟨(R u93 Z1286 93),(R Z5401 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2253,Z6386,Z2253,Z2253⟩,⟨Z3325,Z7607,Z3325,Z3325⟩⟩,⟨⟨Z578,(R Z4905 u20 20),Z578,Z578⟩,⟨(R u60 Z1429 60),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2386 45),(R Z6764 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5072 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5856 u63 63) u127 127),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2687 49),(R Z7188 u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4188 u63 63) u127 127),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1101,Z5259,Z1101,Z1101⟩,⟨(R u72 Z2071 72),Z6210,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3041,(R (R Z7427 u80 80) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z508,Z4446,Z508,Z508⟩,⟨Z1333,(R Z5464 u100 100),Z1333,Z1333⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z6464 u88 88),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3368,(R Z7671 u88 88),Z3368,Z3368⟩⟩,⟨⟨Z600,Z4930,Z600,Z600⟩,⟨(R Z1465 u124 124),Z5658,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2472,Z6799,Z2472,Z2472⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z931,Z5120,Z931,Z931⟩,⟨(R u35 (R u34 Z1820 34) 35),Z5998,(R u35 (R u34 Z1820 34) 35),(R u35 (R u34 Z1820 34) 35)⟩,⟨(R u120 Z2774 120),(R Z7232 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4258 u20 20),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1143 u88 88),(R (R Z5312 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u34 Z2154 34),Z6274,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u60 Z3061 60),(R Z7466 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z541,Z4534,Z541,Z541⟩,⟨Z1360,Z5526,Z1360,Z1360⟩,⟨(R u109 Z2319 109),Z6527,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3433,Z7806,Z3433,Z3433⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4966,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5710 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2511 113),Z6863,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3641⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4084 u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z984,(R (R Z5164 u63 63) u127 127),Z984,Z984⟩,⟨(R u34 Z1925 34),(R Z6054 u88 88),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u120 Z2872 120),(R Z7296 u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u1 Z421 1),Z4316,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1193,(R (R (R Z5362 u20 20) u63 63) u127 127),Z1193,Z1193⟩,⟨(R u35 Z2209 35),(R Z6330 u80 80),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7540,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z562,Z4616,Z562,Z562⟩,⟨Z1401,(R (R Z5576 u63 63) u127 127),Z1401,Z1401⟩,⟨(R u45 Z2337 45),Z6668,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3470⟩,⟨⟨(R Z720 u80 80),Z4993,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5752 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2529 49),(R Z6944 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z741,(R Z5004 u103 103),Z741,Z741⟩,⟨(R u93 Z1533 93),(R (R Z5763 u100 100) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2550 113),(R Z6979 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z175,Z4104,Z175,Z175⟩,⟨Z1018,(R (R Z5182 u63 63) u127 127),Z1018,Z1018⟩,⟨(R u34 Z1943 34),Z6076,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7309,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4330 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1199 u88 88),(R (R (R Z5372 u20 20) u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2239 u99 99),(R Z6343 u80 80),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z3205 u128 128),Z7546,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z567,Z4666,Z567,Z567⟩,⟨Z1410,Z5593,Z1410,Z1410⟩,⟨(R u109 Z2358 109),Z6683,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z783,(R (R Z5046 u63 63) u127 127),Z783,Z783⟩,⟨(R u93 Z1593 93),(R (R Z5816 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2605 113),Z7092,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z268 u8 8),Z4148,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u29 Z1057 29),(R (R Z5234 u63 63) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u35 Z1996 35),Z6148,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨Z2990,(R Z7405 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z492,(R Z4392 u103 103),Z492,Z492⟩,⟨Z1307,(R (R (R Z5417 u20 20) u63 63) u127 127),Z1307,Z1307⟩,⟨(R u60 Z2259 60),Z6420,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3337,(R Z7635 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z583,(R Z4911 u100 100),Z583,Z583⟩,⟨Z1442,Z5632,Z1442,Z1442⟩,⟨(R u109 Z2412 109),Z6774,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,(R Z5077 u20 20),Z883,Z883⟩,⟨(R u34 Z1729 34),Z5939,(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R u113 Z2719 113),(R Z7195 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z315,Z4202,Z315,Z315⟩,⟨Z1114,(R Z5275 u100 100),Z1114,Z1114⟩,⟨(R Z2107 u33 33),Z6228,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z3049 u124 124),(R (R Z7432 u80 80) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z518,Z4470,Z518,Z518⟩,⟨Z1347,Z5479,Z1347,Z1347⟩,⟨(R u45 Z2302 45),(R Z6478 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3378,Z7706,Z3378,Z3378⟩⟩,⟨⟨Z611,(R Z4939 u20 20),Z611,Z611⟩,⟨(R u29 Z1483 29),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6822 u88 88),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4058 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z957 u20 20),(R Z5138 u100 100),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u35 Z1828 35),Z6010,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2785,Z7245,Z2785,Z2785⟩⟩,⟨⟨(R u72 Z386 72),(R Z4270 u20 20),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1149,(R Z5322 u20 20),Z1149,Z1149⟩,⟨Z2178,(R Z6298 u80 80),Z2178,Z2178⟩,⟨(R u60 Z3066 60),(R Z7484 u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z546,(R Z4556 u100 100),Z546,Z546⟩,⟨Z1374,Z5540,Z1374,Z1374⟩,⟨(R u109 Z2324 109),Z6608,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,Z7819,Z3454,Z3454⟩⟩,⟨⟨Z684,(R (R Z4978 u63 63) u127 127),Z684,Z684⟩,⟨Z1500,Z5718,Z1500,Z1500⟩,⟨(R u113 Z2516 113),Z6875,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z747,Z5010,Z747,Z747⟩,⟨Z1553,(R (R (R Z5773 u63 63) u100 100) u127 127),Z1553,Z1553⟩,⟨(R u113 Z2557 113),Z7024,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z184 72),Z4122,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1025,(R Z5195 u20 20),Z1025,Z1025⟩,⟨(R Z1971 u98 98),Z6086,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2933 113),(R Z7332 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z465,(R Z4338 u103 103),Z465,Z465⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R Z5376 u20 20) u100 100),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2243,Z6358,Z2243,Z2243⟩,⟨Z3209,Z7559,Z3209,Z3209⟩⟩,⟨⟨Z571,Z4702,Z571,Z571⟩,⟨Z1414,Z5603,Z1414,Z1414⟩,⟨(R u109 Z2362 109),Z6720,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z790,Z5059,Z790,Z790⟩,⟨(R u64 Z1624 64),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2628,Z7147,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z276 72),Z4162,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1082 93),(R (R Z5246 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2032,Z6164,Z2032,Z2032⟩,⟨(R Z2995 u124 124),(R (R Z7411 u80 80) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z500,Z4426,Z500,Z500⟩,⟨Z1321,Z5436,Z1321,Z1321⟩,⟨Z2269,Z6430,Z2269,Z2269⟩,⟨Z3352,(R Z7661 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z589,(R Z4921 u20 20),Z589,Z589⟩,⟨Z1450,Z5638,Z1450,Z1450⟩,⟨Z2442,(R Z6782 u80 80),Z2442,Z2442⟩,Z3569⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3868,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z906 u20 20),Z5093,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5970 u80 80),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R Z2756 u56 56),(R Z7199 u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z321 u8 8),Z4234,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1120,(R Z5286 u103 103),Z1120,Z1120⟩,⟨(R u109 Z2121 109),(R Z6246 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3054 60),(R Z7441 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z531,(R (R Z4512 u63 63) u127 127),Z531,Z531⟩,⟨Z1353,(R (R Z5498 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u45 Z2312 45),(R Z6488 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3388,Z7713,Z3388,Z3388⟩⟩,⟨⟨Z618,(R (R (R Z4951 u20 20) u63 63) u127 127),Z618,Z618⟩,⟨(R u93 Z1487 93),(R (R Z5692 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2499 49),Z6832,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4066,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z967,(R (R Z5147 u63 63) u127 127),Z967,Z967⟩,⟨(R u34 Z1832 34),Z6024,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R Z2810 u56 56),Z7280,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4278 u20 20),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1155,(R Z5341 u20 20),Z1155,Z1155⟩,⟨(R Z2186 u98 98),(R Z6307 u80 80),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7498,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z554,(R Z4570 u100 100),Z554,Z554⟩,⟨Z1383,(R Z5549 u100 100),Z1383,Z1383⟩,⟨(R u45 Z2330 45),Z6630,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3460,Z7830,Z3460,Z3460⟩⟩,⟨⟨Z693,Z4982,Z693,Z693⟩,⟨(R u29 Z1505 29),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2521 113),Z6912,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z771 u80 80),(R Z5016 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5781 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2579 49),Z7050,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z218,Z4130,Z218,Z218⟩,⟨Z1035,Z5208,Z1035,Z1035⟩,⟨(R Z1975 u98 98),Z6114,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u60 Z2958 60),Z7375,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z475,(R (R Z4368 u63 63) u127 127),Z475,Z475⟩,⟨Z1254,(R (R (R Z5389 u20 20) u63 63) u127 127),Z1254,Z1254⟩,⟨(R u60 Z2248 60),Z6372,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3317,(R Z7575 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z575,(R (R Z4730 u63 63) u127 127),Z575,Z575⟩,⟨(R u60 Z1423 60),(R Z5610 u100 100),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2382,Z6756,Z2382,Z2382⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3811,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z802 u8 8),Z5067,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5846 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z7173 u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R u72 Z285 72),Z4172,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1096,Z5256,Z1096,Z1096⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6188 u88 88),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u60 Z3009 60),(R Z7421 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z504,Z4434,Z504,Z504⟩,⟨Z1328,(R Z5454 u100 100),Z1328,Z1328⟩,⟨(R (R Z2289 u100 100) u124 124),Z6444,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3359,(R Z7668 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z594,(R Z4927 u100 100),Z594,Z594⟩,⟨(R Z1462 u124 124),(R (R Z5646 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u64 Z2455 64),(R Z6790 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z923,Z5116,Z923,Z923⟩,⟨(R u35 (R Z1789 u33 33) 35),(R Z5984 u88 88),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u120 Z2771 120),Z7212,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4252 u63 63) u127 127),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1140,Z5298,Z1140,Z1140⟩,⟨(R u34 Z2144 34),Z6252,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7463 u80 80),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z536,Z4520,Z536,Z536⟩,⟨Z1357,Z5519,Z1357,Z1357⟩,⟨(R u109 Z2316 109),Z6514,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3422,Z7800,Z3422,Z3422⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4956 u100 100),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1491 93),(R (R Z5707 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2508 113),Z6859,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4078,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z972,(R Z5155 u100 100),Z972,Z972⟩,⟨(R u45 Z1886 45),(R Z6044 u80 80),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7290,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z406,(R (R (R Z4310 u20 20) u63 63) u127 127),Z406,Z406⟩,⟨Z1186,(R (R (R Z5351 u20 20) u63 63) u127 127),Z1186,Z1186⟩,⟨(R u35 Z2197 35),(R Z6322 u80 80),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7514,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z559,(R (R (R Z4588 u63 63) u100 100) u127 127),Z559,Z559⟩,⟨Z1395,(R Z5564 u103 103),Z1395,Z1395⟩,⟨(R u45 Z2334 45),Z6658,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3465⟩,⟨⟨Z714,(R (R Z4990 u63 63) u127 127),Z714,Z714⟩,⟨(R u29 Z1509 29),Z5741,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 (R u34 Z2525 34) 49),(R Z6935 u80 80),(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z776,Z5036,Z776,Z776⟩,⟨(R u93 Z1581 93),(R (R Z5801 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2590 49),(R Z7075 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4138,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1039,Z5222,Z1039,Z1039⟩,⟨(R u35 Z1983 35),(R Z6124 u88 88),(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨Z2965,Z7395,Z2965,Z2965⟩⟩,⟨⟨Z486,(R Z4384 u100 100),Z486,Z486⟩,⟨(R u93 Z1292 93),(R (R (R Z5402 u20 20) u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 Z2254 60),(R Z6402 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3327,Z7612,Z3327,Z3327⟩⟩,⟨⟨Z579,Z4906,Z579,Z579⟩,⟨(R u60 Z1432 60),Z5618,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2393 45),Z6765,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3545⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3823,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5073 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5862 u63 63) u127 127),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2688 49),(R Z7189 u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4190 u20 20),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1106,Z5262,Z1106,Z1106⟩,⟨(R u120 (R u72 Z2072 72) 120),Z6212,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨Z3045,(R (R Z7428 u80 80) u88 88),Z3045,Z3045⟩⟩,⟨⟨Z509,Z4450,Z509,Z509⟩,⟨Z1335,(R Z5468 u100 100),Z1335,Z1335⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z6468 u88 88),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3370,(R Z7675 u88 88),Z3370,Z3370⟩⟩,⟨⟨Z601,Z4932,Z601,Z601⟩,⟨(R u29 Z1473 29),Z5661,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2483 u80 80),Z6803,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3586⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z4050,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z932,Z5125,Z932,Z932⟩,⟨(R u35 (R u34 Z1821 34) 35),Z6002,(R u35 (R u34 Z1821 34) 35),(R u35 (R u34 Z1821 34) 35)⟩,⟨(R u120 Z2775 120),(R Z7233 u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4260 u20 20),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1144 u88 88),(R Z5316 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u34 Z2156 34),Z6278,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u60 Z3062 60),(R Z7468 u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z542,Z4536,Z542,Z542⟩,⟨Z1362,Z5530,Z1362,Z1362⟩,⟨(R u109 Z2320 109),Z6528,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3434,Z7808,Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4967,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5712 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2512 113),Z6864,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4088,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z985,(R (R (R Z5171 u63 63) u103 103) u127 127),Z985,Z985⟩,⟨(R u34 Z1931 34),(R Z6055 u88 88),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u120 Z2878 120),(R Z7299 u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z429,Z4318,Z429,Z429⟩,⟨(R Z1195 u88 88),(R (R Z5363 u20 20) u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2212,(R Z6334 u80 80),Z2212,Z2212⟩,⟨Z3158,Z7541,Z3158,Z3158⟩⟩,⟨⟨Z563,(R (R Z4618 u63 63) u127 127),Z563,Z563⟩,⟨Z1406,(R (R Z5580 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u45 Z2338 45),Z6674,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3471⟩,⟨⟨(R Z721 u80 80),(R Z4994 u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5754 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z6951,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3713,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z742,Z5005,Z742,Z742⟩,⟨(R u93 Z1534 93),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2552 113),Z7011,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z178 72),Z4114,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1019,(R (R Z5186 u63 63) u127 127),Z1019,Z1019⟩,⟨Z1948,Z6078,Z1948,Z1948⟩,⟨Z2893,Z7312,Z2893,Z2893⟩⟩,⟨⟨Z455,(R Z4332 u100 100),Z455,Z455⟩,⟨Z1203,(R (R Z5373 u20 20) u100 100),Z1203,Z1203⟩,⟨(R Z2240 u99 99),(R Z6344 u80 80),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z3206 u128 128),Z7548,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z568,(R (R Z4670 u63 63) u127 127),Z568,Z568⟩,⟨Z1411,(R (R Z5597 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u109 Z2359 109),Z6684,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z784,(R (R Z5050 u63 63) u127 127),Z784,Z784⟩,⟨Z1606,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2612 113),Z7100,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4150 u100 100),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1070 93),Z5236,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2001,Z6150,Z2001,Z2001⟩,⟨Z2991,(R Z7406 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z497,Z4416,Z497,Z497⟩,⟨Z1309,Z5422,Z1309,Z1309⟩,⟨Z2260,Z6424,Z2260,Z2260⟩,⟨Z3339,(R Z7636 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z584,Z4912,Z584,Z584⟩,⟨Z1444,Z5633,Z1444,Z1444⟩,⟨(R u109 Z2421 109),Z6776,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3857,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z900,(R (R Z5078 u20 20) u100 100),Z900,Z900⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5954,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨Z2731,(R Z7196 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z316,Z4210,Z316,Z316⟩,⟨Z1116,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1116,Z1116⟩,⟨(R u109 Z2110 109),(R Z6235 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7436 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z519,(R Z4476 u100 100),Z519,Z519⟩,⟨Z1348,(R (R Z5480 u63 63) u127 127),Z1348,Z1348⟩,⟨(R u45 Z2303 45),(R Z6480 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3382,Z7709,Z3382,Z3382⟩⟩,⟨⟨(R Z612 u80 80),(R Z4941 u20 20),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1484 93),Z5678,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2490 49),(R Z6826 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4060 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z959 u20 20),Z5141,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u34 Z1829 34),Z6014,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨Z2787,Z7266,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z392 72),(R Z4272 u20 20),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1151,(R (R (R Z5326 u20 20) u63 63) u127 127),Z1151,Z1151⟩,⟨(R Z2183 u98 98),(R Z6300 u80 80),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u60 Z3067 60),(R Z7486 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z548,(R (R Z4558 u100 100) u103 103),Z548,Z548⟩,⟨Z1375,(R (R Z5541 u63 63) u127 127),Z1375,Z1375⟩,⟨(R u109 Z2325 109),Z6610,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3455,Z7821,Z3455,Z3455⟩⟩,⟨⟨Z685,Z4979,Z685,Z685⟩,⟨(R u29 Z1501 29),Z5719,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2517 113),Z6876,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z748,(R (R Z5011 u63 63) u127 127),Z748,Z748⟩,⟨(R u29 Z1554 29),(R Z5774 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2575,Z7028,Z2575,Z2575⟩⟩,⟨⟨(R Z191 u100 100),Z4124,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1029,(R Z5197 u20 20),Z1029,Z1029⟩,⟨(R Z1972 u98 98),Z6090,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2942,(R Z7341 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z466,(R Z4340 u103 103),Z466,Z466⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z5377 u20 20) u100 100),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2244,Z6369,Z2244,Z2244⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7561,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z572,(R (R Z4705 u63 63) u127 127),Z572,Z572⟩,⟨Z1416,Z5606,Z1416,Z1416⟩,⟨(R u109 Z2363 109),Z6748,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z793,Z5062,Z793,Z793⟩,⟨(R u64 Z1625 64),Z5841,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7152,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u72 Z277 72),Z4164,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1083 93),(R Z5248 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2035,Z6182,Z2035,Z2035⟩,⟨(R Z2996 u124 124),(R Z7415 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z501,Z4428,Z501,Z501⟩,⟨Z1322,(R (R Z5442 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2272,Z6434,Z2272,Z2272⟩,⟨Z3353,(R Z7662 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z590,Z4922,Z590,Z590⟩,⟨Z1451,Z5641,Z1451,Z1451⟩,⟨Z2450,(R Z6785 u80 80),Z2450,Z2450⟩,Z3570⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨(R Z907 u20 20),(R (R Z5101 u63 63) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u35 Z1770 35),Z5978,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R Z2757 u56 56),(R Z7200 u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z322 u8 8),Z4236,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1127,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1127,Z1127⟩,⟨(R u109 Z2122 109),(R Z6247 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3055 60),(R Z7442 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z532,(R Z4514 u100 100),Z532,Z532⟩,⟨Z1354,(R (R Z5502 u63 63) u127 127),Z1354,Z1354⟩,⟨(R u109 Z2313 109),Z6502,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3390,Z7716,Z3390,Z3390⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4952,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),Z5693,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6856,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z968,(R Z5150 u100 100),Z968,Z968⟩,⟨(R u34 Z1834 34),Z6030,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R (R Z2812 u56 56) u63 63),Z7281,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4286 u20 20),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1156,(R (R Z5342 u20 20) u100 100),Z1156,Z1156⟩,⟨(R Z2187 u98 98),(R Z6308 u80 80),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7504 u88 88),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z555,(R Z4572 u100 100),Z555,Z555⟩,⟨Z1388,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1388,Z1388⟩,⟨(R u45 Z2331 45),Z6632,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3462,Z7835,Z3462,Z3462⟩⟩,⟨⟨Z694,(R Z4983 u103 103),Z694,Z694⟩,⟨(R u29 Z1506 29),Z5732,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2522,Z6914,Z2522,Z2522⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z772 u80 80),(R (R (R Z5020 u63 63) u100 100) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1565 29),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 (R u35 Z2587 35) 49),(R Z7053 u80 80),(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4132,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1036 u88 88),Z5209,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1976 u98 98),Z6118,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u60 Z2959 60),Z7377,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z476,Z4378,Z476,Z476⟩,⟨(R u29 Z1255 29),(R (R (R (R Z5396 u20 20) u63 63) u103 103) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2249,Z6378,Z2249,Z2249⟩,⟨Z3319,(R Z7576 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z576,(R (R Z4732 u63 63) u127 127),Z576,Z576⟩,⟨Z1425,(R Z5612 u100 100),Z1425,Z1425⟩,⟨(R u45 Z2383 45),Z6757,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z803 u8 8),Z5068,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5852 u63 63) u127 127),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2681,Z7181,Z2681,Z2681⟩⟩,⟨⟨(R u72 Z286 72),Z4182,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1098,(R (R Z5257 u63 63) u127 127),Z1098,Z1098⟩,⟨(R (R Z2056 u8 8) u56 56),Z6190,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3015,(R (R Z7423 u80 80) u88 88),Z3015,Z3015⟩⟩,⟨⟨Z506,Z4436,Z506,Z506⟩,⟨Z1330,Z5455,Z1330,Z1330⟩,⟨(R Z2291 u124 124),(R Z6452 u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3363,(R Z7669 u88 88),Z3363,Z3363⟩⟩,⟨⟨Z595,Z4928,Z595,Z595⟩,⟨(R Z1463 u124 124),(R (R Z5652 u63 63) u127 127),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2457,(R Z6791 u80 80),Z2457,Z2457⟩,Z3578⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3878,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z926,(R Z5117 u100 100),Z926,Z926⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5986,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u120 Z2772 120),Z7224,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4254 u20 20),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1141,(R (R Z5302 u63 63) u127 127),Z1141,Z1141⟩,⟨(R u34 Z2145 34),Z6270,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7464 u80 80),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z538,Z4526,Z538,Z538⟩,⟨Z1358,(R (R Z5520 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u109 Z2317 109),Z6518,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3427,Z7801,Z3427,Z3427⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4957,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1492 93),(R Z5708 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2509 113),Z6860,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3635⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4080,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z979,(R (R (R Z5156 u63 63) u100 100) u127 127),Z979,Z979⟩,⟨(R Z1920 u103 103),Z6046,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2867 120),(R Z7294 u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4312 u20 20) u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1187,(R (R Z5353 u20 20) u100 100),Z1187,Z1187⟩,⟨(R u35 Z2198 35),(R Z6326 u80 80),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7515,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z560,(R Z4592 u103 103),Z560,Z560⟩,⟨Z1396,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1396,Z1396⟩,⟨(R u45 Z2335 45),Z6660,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3467⟩,⟨⟨(R Z718 u80 80),Z4991,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1510 29),(R (R Z5742 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2526 49),(R Z6938 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z778,Z5037,Z778,Z778⟩,⟨(R u93 Z1582 93),Z5805,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 (R u35 Z2591 35) 49),(R Z7080 u80 80),(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨Z244,Z4140,Z244,Z244⟩,⟨(R Z1040 u88 88),Z5223,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u35 Z1984 35),Z6138,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2978,(R (R Z7399 u80 80) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z488,Z4386,Z488,Z488⟩,⟨(R u93 Z1293 93),(R Z5406 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2255,(R Z6404 u88 88),Z2255,Z2255⟩,⟨Z3328,Z7613,Z3328,Z3328⟩⟩,⟨⟨Z580,Z4907,Z580,Z580⟩,⟨(R Z1434 u20 20),(R (R Z5624 u63 63) u127 127),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2395 45),(R Z6767 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3824,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5074 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5868 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2708 113),(R (R Z7190 u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z298,(R Z4192 u20 20),Z298,Z298⟩,⟨Z1107,Z5263,Z1107,Z1107⟩,⟨(R u120 (R u72 Z2076 72) 120),Z6214,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7429 u80 80) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z511,Z4462,Z511,Z511⟩,⟨Z1337,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1337,Z1337⟩,⟨(R u45 Z2297 45),(R Z6470 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3372,(R Z7679 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z605,(R (R Z4936 u63 63) u127 127),Z605,Z605⟩,⟨(R u29 Z1477 29),(R (R Z5662 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6810,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4052,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z933,(R (R Z5126 u63 63) u127 127),Z933,Z933⟩,⟨(R u35 (R u34 Z1822 34) 35),Z6004,(R u35 (R u34 Z1822 34) 35),(R u35 (R u34 Z1822 34) 35)⟩,⟨(R u120 Z2776 120),(R Z7235 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4261 u20 20),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1145 u88 88),(R (R Z5317 u20 20) u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2159,Z6280,Z2159,Z2159⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7472 u80 80),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z543,Z4548,Z543,Z543⟩,⟨Z1368,(R (R Z5531 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u109 Z2321 109),Z6602,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3437,Z7810,Z3437,Z3437⟩⟩,⟨⟨Z671,Z4968,Z671,Z671⟩,⟨(R u93 Z1496 93),(R Z5715 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2513 113),Z6865,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4094,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z986,Z5173,Z986,Z986⟩,⟨(R u34 Z1935 34),Z6058,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7300 u80 80),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4320,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1196 u88 88),(R Z5364 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2221,(R Z6336 u80 80),Z2221,Z2221⟩,⟨(R u64 Z3169 64),Z7542,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z564,(R (R Z4620 u63 63) u127 127),Z564,Z564⟩,⟨Z1407,(R (R Z5586 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u45 Z2339 45),Z6678,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3488⟩,⟨⟨Z722,Z4997,Z722,Z722⟩,⟨(R u93 Z1530 93),(R Z5756 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2531 49),Z6954,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z745,Z5006,Z745,Z745⟩,⟨(R u93 Z1535 93),(R Z5769 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2553 113),Z7013,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z4118 u63 63) u127 127),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1023,(R (R Z5192 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1960,Z6080,Z1960,Z1960⟩,⟨(R u113 Z2921 113),(R Z7320 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,Z4334,Z459,Z459⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R (R Z5374 u20 20) u100 100) u103 103),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R Z2241 u99 99),Z6350,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3207 u128 128),Z7554,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z569,(R (R Z4672 u63 63) u127 127),Z569,Z569⟩,⟨Z1412,(R Z5598 u100 100),Z1412,Z1412⟩,⟨(R u109 Z2360 109),Z6694,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z787,(R (R Z5056 u63 63) u127 127),Z787,Z787⟩,⟨Z1620,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1620,Z1620⟩,⟨(R u113 Z2614 113),(R Z7111 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4152 u100 100),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1076 93),Z5240,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2030,Z6154,Z2030,Z2030⟩,⟨(R Z2993 u124 124),(R Z7408 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z498,(R (R Z4418 u63 63) u127 127),Z498,Z498⟩,⟨Z1315,(R Z5423 u103 103),Z1315,Z1315⟩,⟨(R u60 Z2261 60),Z6426,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3341,(R Z7641 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z585,Z4916,Z585,Z585⟩,⟨Z1445,Z5636,Z1445,Z1445⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6779 u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z901,(R Z5081 u20 20),Z901,Z901⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5958,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨Z2734,(R Z7197 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z317,Z4212,Z317,Z317⟩,⟨Z1117,Z5283,Z1117,Z1117⟩,⟨(R u109 Z2115 109),Z6242,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3051 u127 127),(R Z7437 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z522,Z4494,Z522,Z522⟩,⟨Z1349,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1349,Z1349⟩,⟨(R u45 Z2307 45),(R Z6484 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3384,Z7710,Z3384,Z3384⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4942 u20 20) u100 100),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2494 49),(R Z6827 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4062,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z960 u20 20),Z5142,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u34 Z1830 34),Z6016,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2803,Z7269,Z2803,Z2803⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R (R Z4274 u20 20) u100 100),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1153,(R (R Z5330 u20 20) u100 100),Z1153,Z1153⟩,⟨(R Z2184 u98 98),(R (R Z6302 u80 80) u88 88),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u60 Z3068 60),Z7493,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z550,(R (R Z4560 u100 100) u103 103),Z550,Z550⟩,⟨Z1377,(R (R Z5543 u100 100) u103 103),Z1377,Z1377⟩,⟨(R u109 Z2326 109),Z6614,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,Z7823,Z3456,Z3456⟩⟩,⟨⟨Z686,Z4980,Z686,Z686⟩,⟨(R u29 Z1502 29),(R (R Z5724 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2518 113),(R Z6902 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z750,(R (R Z5013 u100 100) u103 103),Z750,Z750⟩,⟨(R u29 Z1555 29),(R Z5777 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2576 49),Z7029,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z194,(R Z4126 u20 20),Z194,Z194⟩,⟨Z1030,(R (R Z5198 u20 20) u100 100),Z1030,Z1030⟩,⟨(R Z1973 u98 98),Z6106,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2946,Z7351,Z2946,Z2946⟩⟩,⟨⟨Z471,Z4362,Z471,Z471⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z5380 u20 20) u100 100),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u60 Z2245 60),Z6370,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7567 u88 88),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z573,(R (R Z4706 u63 63) u127 127),Z573,Z573⟩,⟨(R u60 Z1417 60),(R (R Z5607 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2364 109),(R Z6749 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z796,(R Z5063 u100 100),Z796,Z796⟩,⟨(R u64 Z1626 64),(R (R Z5842 u63 63) u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u120 Z2661 120),Z7154,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z281,Z4166,Z281,Z281⟩,⟨Z1091,(R Z5250 u103 103),Z1091,Z1091⟩,⟨Z2041,Z6184,Z2041,Z2041⟩,⟨(R Z2998 u124 124),(R Z7416 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z502,(R Z4430 u100 100),Z502,Z502⟩,⟨Z1323,Z5445,Z1323,Z1323⟩,⟨Z2275,Z6436,Z2275,Z2275⟩,⟨Z3355,(R Z7664 u88 88),Z3355,Z3355⟩⟩,⟨⟨Z591,Z4923,Z591,Z591⟩,⟨Z1453,(R (R Z5642 u63 63) u127 127),Z1453,Z1453⟩,⟨Z2453,(R Z6786 u80 80),Z2453,Z2453⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z908,Z5113,Z908,Z908⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5980,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R Z2760 u56 56),Z7207,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z323 u8 8),Z4246,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1131,Z5296,Z1131,Z1131⟩,⟨(R u109 Z2128 109),(R Z6248 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3056 60),(R Z7461 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z533,(R Z4516 u100 100),Z533,Z533⟩,⟨Z1355,(R (R Z5508 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u109 Z2314 109),Z6508,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3410,Z7725,Z3410,Z3410⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4954,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),Z6857,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3620⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4072,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z969,(R Z5151 u100 100),Z969,Z969⟩,⟨(R u45 Z1873 45),Z6034,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2817 120),Z7284,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z4294 u20 20),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1158,(R Z5345 u20 20),Z1158,Z1158⟩,⟨(R Z2188 u98 98),(R Z6318 u80 80),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u60 Z3072 60),(R Z7505 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z556,(R Z4584 u100 100),Z556,Z556⟩,⟨Z1391,(R (R Z5558 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u45 Z2332 45),Z6654,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3463,Z7844,Z3463,Z3463⟩⟩,⟨⟨Z695,Z4984,Z695,Z695⟩,⟨(R u29 Z1507 29),Z5736,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2523 49),(R Z6932 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z773 u80 80),(R (R Z5028 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1567 29),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2588 49),(R (R Z7070 u80 80) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4134,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1037 u88 88),Z5213,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u35 Z1978 35),Z6120,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R u60 Z2961 60),Z7381,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z478,Z4380,Z478,Z478⟩,⟨(R u93 Z1281 93),(R Z5398 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u60 Z2252 60),Z6382,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3320,Z7581,Z3320,Z3320⟩⟩,⟨⟨Z577,Z4904,Z577,Z577⟩,⟨(R u60 Z1426 60),(R Z5615 u100 100),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2384 45),Z6761,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3816,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5071,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5855,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2682 49),Z7185,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4186 u63 63) u127 127),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1099,(R Z5258 u100 100),Z1099,Z1099⟩,⟨(R u120 Z2070 120),Z6202,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z3025 u63 63),(R (R Z7426 u80 80) u88 88),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z507,Z4442,Z507,Z507⟩,⟨Z1332,(R (R Z5463 u63 63) u127 127),Z1332,Z1332⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6462 u88 88),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3366,(R Z7670 u88 88),Z3366,Z3366⟩⟩,⟨⟨Z599,(R Z4929 u103 103),Z599,Z599⟩,⟨(R Z1464 u124 124),(R Z5653 u100 100),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2466,Z6798,Z2466,Z2466⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3879,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z930,Z5118,Z930,Z930⟩,⟨(R u35 (R u34 Z1819 34) 35),Z5988,(R u35 (R u34 Z1819 34) 35),(R u35 (R u34 Z1819 34) 35)⟩,⟨(R u120 Z2773 120),(R Z7230 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4256 u20 20),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1142 u88 88),(R (R Z5306 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u34 Z2151 34),Z6272,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u60 Z3060 60),(R Z7465 u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z539,Z4530,Z539,Z539⟩,⟨Z1359,(R Z5524 u103 103),Z1359,Z1359⟩,⟨(R u109 Z2318 109),Z6520,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3432,Z7805,Z3432,Z3432⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4965 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z5709 u100 100) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),Z6861,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4082 u100 100),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z983,Z5158,Z983,Z983⟩,⟨Z1924,Z6050,Z1924,Z1924⟩,⟨(R u120 Z2869 120),(R (R Z7295 u80 80) u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4314,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1192,(R (R Z5355 u20 20) u103 103),Z1192,Z1192⟩,⟨(R u35 Z2204 35),(R Z6328 u80 80),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7539,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z561,Z4596,Z561,Z561⟩,⟨Z1400,(R (R Z5571 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u45 Z2336 45),Z6664,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3469⟩,⟨⟨(R Z719 u80 80),(R Z4992 u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 (R u34 Z2528 34) 49),(R Z6941 u80 80),(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z780,(R (R Z5041 u63 63) u127 127),Z780,Z780⟩,⟨(R u93 Z1590 93),(R (R Z5806 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2602 113),Z7082,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z247,Z4142,Z247,Z247⟩,⟨(R Z1041 u88 88),(R Z5227 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u35 Z1989 35),Z6144,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨Z2979,(R Z7400 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z489,Z4388,Z489,Z489⟩,⟨(R u93 Z1299 93),(R (R (R Z5407 u20 20) u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 Z2256 60),Z6408,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3333,Z7614,Z3333,Z3333⟩⟩,⟨⟨Z581,Z4909,Z581,Z581⟩,⟨Z1440,(R Z5630 u103 103),Z1440,Z1440⟩,⟨(R u45 Z2397 45),Z6771,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5075 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5923,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2713 113),(R Z7191 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z4194,Z300,Z300⟩,⟨Z1108,(R (R Z5267 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u45 Z2084 45),Z6218,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7430 u80 80) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z512,(R (R Z4466 u63 63) u127 127),Z512,Z512⟩,⟨Z1344,Z5474,Z1344,Z1344⟩,⟨(R u45 Z2298 45),(R Z6472 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3373,(R Z7680 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z606,(R Z4937 u20 20),Z606,Z606⟩,⟨(R u29 Z1479 29),(R Z5666 u100 100),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6811,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3591⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z4054,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z934,Z5136,Z934,Z934⟩,⟨(R u35 Z1824 35),Z6006,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2778,Z7240,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z380 72),(R Z4262 u20 20),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1147 u88 88),(R Z5318 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2166,Z6288,Z2166,Z2166⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7477 u80 80),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z544,(R (R Z4550 u63 63) u127 127),Z544,Z544⟩,⟨Z1369,(R Z5532 u100 100),Z1369,Z1369⟩,⟨(R u109 Z2322 109),Z6604,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,Z7815,Z3451,Z3451⟩⟩,⟨⟨Z682,(R Z4969 u100 100),Z682,Z682⟩,⟨(R u93 Z1497 93),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2514 113),Z6866,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4098,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z988,Z5176,Z988,Z988⟩,⟨(R u34 Z1936 34),Z6070,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z7302 u80 80),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4322,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1197 u88 88),(R Z5366 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2225,(R Z6341 u80 80),Z2225,Z2225⟩,⟨Z3183,Z7543,Z3183,Z3183⟩⟩,⟨⟨Z565,(R Z4624 u103 103),Z565,Z565⟩,⟨Z1408,Z5587,Z1408,Z1408⟩,⟨(R u109 Z2356 109),Z6681,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3489⟩,⟨⟨Z724,(R (R Z5001 u63 63) u127 127),Z724,Z724⟩,⟨(R u93 Z1531 93),(R Z5759 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6956,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26647 ok26647)
