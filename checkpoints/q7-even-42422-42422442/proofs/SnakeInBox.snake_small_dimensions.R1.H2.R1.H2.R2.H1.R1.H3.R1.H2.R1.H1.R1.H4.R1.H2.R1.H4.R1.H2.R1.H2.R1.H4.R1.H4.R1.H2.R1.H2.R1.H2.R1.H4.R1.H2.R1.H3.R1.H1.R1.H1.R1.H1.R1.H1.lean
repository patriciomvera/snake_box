import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s29402 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 114361021808678) (lf 57349)) (node (lf 10478164998020038606860) (lf 1008911880586788928) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12684992669) (lf 963857187447865374) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 11812274184) (lf 1990885) (lf 1990885))) (node (node (lf 1122313) (lf 3277173) (lf 1122313) (lf 1122313)) (node (lf 57728185999399) (lf 8264925050528321617936) (lf 57728185999399) (lf 57728185999399)) (node (lf 127008023060679) (lf 810743596075876398) (lf 127008023060679) (lf 127008023060679)) (node (lf 1049465172316979368) (lf 118756651761676) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 25840603750411) (lf 878294296783290396) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709976289488437388) (lf 7084360455804573614104) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040730767) (lf 123151745450060) (lf 16040730767) (lf 16040730767)) (node (lf 17249001705) (lf 107762206408726) (lf 17249001705) (lf 17249001705))) (node (node (lf 702645114753925252) (lf 783720904101576748) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 134702322573477) (lf 109961632350236) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709622509721) (lf 13153894427) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326223) (lf 13960249412) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3391821) (lf 17181573296) (lf 1335435)) (node (lf 999886538786652302) (lf 117660831105108) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047702584) (lf 8264952085320225423400) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 8560027915313891016712) (lf 7047258181) (lf 7047258181))) (node (node (lf 84122371432581) (lf 3506559) (lf 84122371432581) (lf 84122371432581)) (node (lf 101716705222821) (lf 5829873772398985314328) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729259970569) (lf 963865983540953134) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 972891878117277708) (lf 15906676909) (lf 15906676909))) (node (node (lf 11745353871) (lf 900809546141335580) (lf 11745353871) (lf 11745353871)) (node (lf 131404458746023) (lf 8265006119719660945432) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839167571) (lf 1071941932593037320) (lf 5839167571) (lf 5839167571)) (node (lf 1153056760913527000) (lf 1153040261929697302) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 118208171532435) (lf 900815587817930787) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638497305) (lf 1008892084881096732) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827019) (lf 882795697320525860) (lf 1827019) (lf 1827019)) (node (lf 3473693) (lf 15570960488) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 1153051259327840312) (lf 9463472261)) (node (lf 88255274414894044227608610) (lf 5829873768000938803216) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 581699) (lf 6641611587432091074604) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 936856483759947784) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 89619862028304) (lf 9597722763) (lf 9597722763)) (node (lf 7181017131) (lf 86871619387416) (lf 7181017131) (lf 7181017131)) (node (lf 119310502109321) (lf 7896107282434980642868) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986913395) (lf 130851414065166) (lf 7986913395) (lf 7986913395))) (node (node (lf 792713258540826760) (lf 878297595452440606) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751766673) (lf 711654508668895260) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106488855) (lf 738675560569667598) (lf 48934106488855) (lf 48934106488855)) (node (lf 25636552814) (lf 101166210285606) (lf 25636552814) (lf 25636552814))) (node (node (lf 48929945329673) (lf 963877534721294388) (lf 48929945329673) (lf 48929945329673)) (node (lf 499763) (lf 774706002426953758) (lf 499763) (lf 499763)) (node (lf 15101321431) (lf 891820488761327684) (lf 15101321431) (lf 15101321431)) (node (lf 3227943) (lf 135255768875116) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543626759) (lf 3309923) (lf 8707836089169320017990) (lf 1543626759)) (node (lf 10846892702916925472774) (lf 6420223621556246741008) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 125357748953282) (lf 11543347244) (lf 125357748953282) (lf 125357748953282)) (node (lf 15638257863) (lf 1153040260990173192) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743115) (lf 864780748853870616) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068532865973856059404) (lf 6641602569237720039448) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1663115) (lf 15033172044) (lf 1663115) (lf 1663115)) (node (lf 1675403389523623988) (lf 118757188632596) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 29139004497941) (lf 963857187447791646) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579221) (lf 8264916049926136627228) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076770979996205891734) (lf 1044920335634071572) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293443) (lf 15570698344) (lf 3293443) (lf 3293443))) (node (node (lf 972861642219094152) (lf 14362894422) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1400987) (lf 7896017198347805163550) (lf 1400987) (lf 1400987)) (node (lf 141302345474265) (lf 1108016360619688046) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424565) (lf 7231952429390097743908) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 1153022670817132582) (lf 155659)) (node (lf 846763051944411276) (lf 109956800512067) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592303) (lf 8265105202209998159902) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 13959757832) (lf 1990887) (lf 1990887))) (node (node (lf 22541666230281) (lf 3252619) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112224777) (lf 810727103401459728) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503777927) (lf 11677564974) (lf 15503777927) (lf 15503777927)) (node (lf 15906726091) (lf 134149814779916) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365067) (lf 783715955829489692) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049777679) (lf 7896017195049270280216) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845455) (lf 698136016694919176) (lf 16040845455) (lf 16040845455)) (node (lf 16577798329) (lf 127553416003606) (lf 16577798329) (lf 16577798329))) (node (node (lf 810733705035423876) (lf 11544059948) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 134702591025317) (lf 123155772080156) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101272265) (lf 14496784472) (lf 15101272265) (lf 15101272265)) (node (lf 3522833) (lf 134153572876356) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 140753327489132) (lf 7158066364012550996100)) (node (lf 303139) (lf 1008923977362178134) (lf 303139) (lf 303139)) (node (lf 175926223011896) (lf 117659019165736) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315693605) (lf 792724803009429512) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187435657) (lf 711647910458277904) (lf 110511187435657) (lf 110511187435657)) (node (lf 128105521160357) (lf 6641530511643681980440) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614661) (lf 109963242962996) (lf 114912455614661) (lf 114912455614661)) (node (lf 909415) (lf 1153051256375050252) (lf 909415) (lf 909415))) (node (node (lf 149534722342924) (lf 107212853313564) (lf 149534722342924) (lf 149534722342924)) (node (lf 8781442908838841073806) (lf 963853888912982040) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1089988771729391762) (lf 738675560435449868) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153056760108089528) (lf 101166076067876) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 963857191877664914) (lf 963877534318641198) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 106115288703145) (lf 6641584558137745408030) (lf 106115288703145) (lf 106115288703145)) (node (lf 1663131) (lf 1071946881670430756) (lf 1663131) (lf 1663131)) (node (lf 3440927) (lf 16510484598) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 972891881875374148) (lf 10000375941)) (node (lf 99517413531813) (lf 85771570872336) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 783720898263105580) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 936857583271591944) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 702645109250031640) (lf 13624270987) (lf 13624270987)) (node (lf 15772000427) (lf 711652309645639704) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 963869282075836468) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443662515) (lf 936849887092736014) (lf 16443662515) (lf 16443662515))) (node (node (lf 936845489248256136) (lf 10603749406) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 797232803100295312) (lf 92369446043676) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12617969311018801217558) (lf 972862741193359374) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 210014640652350) (lf 118758396592166) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10330573028832560988180) (lf 12885450816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516139) (lf 95668115193886) (lf 516139) (lf 516139)) (node (lf 14967038111) (lf 1098986071620747332) (lf 14967038111) (lf 14967038111)) (node (lf 3309867) (lf 17181818990) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764917767) (lf 3260777) (lf 1098997070293794904) (lf 4764917767)) (node (lf 127005338443943) (lf 6420241635954756255760) (lf 127005338443943) (lf 127005338443943)) (node (lf 125357547602052) (lf 7379562415175108132908) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781959) (lf 1153055654153191432) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293082253) (lf 900827138058944536) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511141) (lf 774702704428941336) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124504285601153092) (lf 900825483691229248) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2007221) (lf 134150351650836) (lf 2007221) (lf 2007221))) (node (node (lf 46731190509573) (lf 878297596123529256) (lf 46731190509573) (lf 46731190509573)) (node (lf 33538930286629) (lf 7379481341585722294300) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348821) (lf 738675561106538518) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 16510222454) (lf 3449251) (lf 3449251))) (node (node (lf 972878684850651272) (lf 15033983072) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575917) (lf 10603823134) (lf 4362575917) (lf 4362575917)) (node (lf 1013431976714764496) (lf 6789068426640514777096) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277113) (lf 1153022670682914852) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 114361558761528) (lf 1204357)) (node (lf 8117414155484147122316) (lf 13086916684) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516143) (lf 8264916056523206393896) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 130851011411976) (lf 1925315) (lf 1925315))) (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 92919941079177) (lf 9664299024) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964805) (lf 864786791067549742) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 8707601870102859120652) (lf 1941613) (lf 1941613))) (node (node (lf 10671497359) (lf 878300893853155356) (lf 10671497359) (lf 10671497359)) (node (lf 97318524510351) (lf 10201169944) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978771065159822) (lf 738675560167014408) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17248985273) (lf 17181098006) (lf 17248985273) (lf 17248985273))) (node (node (lf 47830836371475) (lf 963864884028997667) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424759972) (lf 7896071240443822080028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761931) (lf 15973179502) (lf 761931) (lf 761931)) (node (lf 3277079) (lf 118760544075846) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 7969876246530466807864) (lf 2483101701)) (node (lf 1351843) (lf 6346364587667236257808) (lf 1351843) (lf 1351843)) (node (lf 869299194305118384) (lf 900812289551695912) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906709733) (lf 1153012773199069192) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379382255801213173892) (lf 783705503086960656) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 702645109854011416) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035271) (lf 123157382692916) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407344877742) (lf 91268994875406) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114908697059469) (lf 963856087935901724) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318524526761) (lf 8265105198911463276568) (lf 97318524526761) (lf 97318524526761)) (node (lf 64327403610133) (lf 114359612309516) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248919741) (lf 118758262374436) (lf 17248919741) (lf 17248919741))) (node (node (lf 1253401) (lf 12080930868) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 756691603917439006) (lf 12416622761) (lf 12416622761)) (node (lf 6510321741) (lf 972868789379727398) (lf 6510321741) (lf 6510321741)) (node (lf 3178789) (lf 134154915053656) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 8707836088069808390212) (lf 13221666949)) (node (lf 99517413499013) (lf 6346391609265000529936) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 98967589650476) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 1153030365385375752) (lf 7986864231) (lf 7986864231))) (node (node (lf 24740957921293) (lf 878296495538143256) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 6641584554839210524696) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 12885590080) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1108019665060905138) (lf 936831195797438484) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 12013707411) (lf 900827138461597726) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 6420241642551826022428) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 698140415546802196) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248821441) (lf 134151559610406) (lf 17248821441) (lf 17248821441))) (node (node (lf 119307280507029) (lf 13423370312) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548467) (lf 783713202218582046) (lf 1548467) (lf 1548467)) (node (lf 193520556802136) (lf 1044943975603830854) (lf 193520556802136) (lf 193520556802136)) (node (lf 3457325) (lf 792724804888477732) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 140753864622196) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 774698305845559312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504451858498) (lf 8265006130714777223212) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1908841) (lf 6789068428839538032652) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 83568521404440) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812916909) (lf 95667712540696) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124504285601103884) (lf 963875879145537600) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7986798679) (lf 1153011674492731412) (lf 7986798679) (lf 7986798679))) (node (node (lf 86321931657363) (lf 864783498371137576) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325524299797) (lf 8264925057125391384604) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332287348761) (lf 1071941933532561430) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 13960151096) (lf 3178761) (lf 3178761))) (node (node (lf 1286299) (lf 107215269232704) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 7379562407478526738462) (lf 4094009373) (lf 4094009373)) (node (lf 942181) (lf 8559955857719852957704) (lf 942181) (lf 942181)) (node (lf 3522875) (lf 1153030367264423972) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1062957276011003972) (lf 1204359)) (node (lf 1288063580369010702) (lf 123151745384515) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 12819226783) (lf 98967321215016) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 6125057697579801018376) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760605869320014209028) (lf 3359103) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128104984289447) (lf 864770298393133072) (lf 128104984289447) (lf 128104984289447)) (node (lf 48933166964745) (lf 900815588623450158) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693613) (lf 140749300662284) (lf 7315693613) (lf 7315693613))) (node (node (lf 11745222795) (lf 13087506460) (lf 11745222795) (lf 11745222795)) (node (lf 105015240155279) (lf 7379562404179991855128) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027399313) (lf 891797947497889800) (lf 14027399313) (lf 14027399313)) (node (lf 17248887001) (lf 972891878788366358) (lf 17248887001) (lf 17248887001))) (node (node (lf 118207768879251) (lf 878300895061114926) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 85767544733724) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810643) (lf 2097179) (lf 1810643) (lf 1810643)) (node (lf 3490073) (lf 134153707094086) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 1044949475108126776) (lf 4630618117)) (node (lf 1351717) (lf 7084234350616960499728) (lf 1351717) (lf 1351717)) (node (lf 1153027620231119024) (lf 1008898681950797864) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443613413) (lf 1044931879700856840) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793767399556) (lf 878307490117713936) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8560118009301034123400) (lf 6198817661073102192664) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147913) (lf 7896071253637961613364) (lf 128106595147913) (lf 128106595147913)) (node (lf 202317522370664) (lf 13959806990) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 97316510998665) (lf 756694358199435294) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318524493969) (lf 86871887822876) (lf 97318524493969) (lf 97318524493969)) (node (lf 102762974726248130400632852) (lf 1098963530625744908) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753864720572) (lf 134151425392676) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 31337759301641) (lf 107214463926324) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526425) (lf 6641602572536254922782) (lf 12953526425) (lf 12953526425)) (node (lf 6241755165) (lf 882806692436803640) (lf 6241755165) (lf 6241755165)) (node (lf 3309861) (lf 130857453863016) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1153055658179723332) (lf 1006706695)) (node (lf 8412490009117514285188) (lf 7084261372214724771856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 810742496564248620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 8560262102494514708488) (lf 7986798631) (lf 7986798631))) (node (node (lf 42333143932933) (lf 10200834072) (lf 42333143932933) (lf 42333143932933)) (node (lf 59926403915789) (lf 756688305919426584) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181279307) (lf 117661166649416) (lf 7181279307) (lf 7181279307)) (node (lf 1675403390463279156) (lf 101165002326036) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 7748434236364146507923) (lf 89620801552414) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308920467) (lf 7379472334386467536924) (lf 16308920467) (lf 16308920467)) (node (lf 135804116066455) (lf 96767426330644) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 13154779204) (lf 3219847) (lf 3219847))) (node (node (lf 101715094446217) (lf 1335380) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564843) (lf 7084360459103108497438) (lf 1564843) (lf 1564843)) (node (lf 123710025179345) (lf 1071975468972752984) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457327) (lf 828759099465728036) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 1153055659521900632) (lf 13355835527)) (node (lf 31338833174565) (lf 7084333429808762830864) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504384708614) (lf 1008900880974053420) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257833) (lf 11812306956) (lf 15638257833) (lf 15638257833))) (node (node (lf 1171471) (lf 734173611149213724) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486564) (lf 783709903683698712) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966988999) (lf 8265105220901695832128) (lf 14966988999) (lf 14966988999)) (node (lf 135805928259798) (lf 8707836061681529323540) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 99516339658901) (lf 92369916100648) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025196665124454420) (lf 810733700471226396) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972287513) (lf 11141341222) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326217) (lf 134152767569976) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 107215269298240) (lf 1286173) (lf 1286173)) (node (lf 1581245) (lf 8265006123018195828766) (lf 1581245) (lf 1581245)) (node (lf 942115) (lf 936831194992132104) (lf 942115) (lf 942115)) (node (lf 3440961) (lf 8707908128071660404772) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 1044931881714122790) (lf 90119)) (node (lf 85837127663780156267462668) (lf 109956263641155) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548461) (lf 1008893184392658974) (lf 1548461) (lf 1548461)) (node (lf 1876163) (lf 101164197019656) (lf 1876163) (lf 1876163))) (node (node (lf 13745036271623) (lf 3309941) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727112241161) (lf 98965710602256) (lf 57727112241161) (lf 57727112241161)) (node (lf 118210990497927) (lf 8264952088618760306734) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742795) (lf 127552744914956) (lf 7315742795) (lf 7315742795))) (node (node (lf 9961448974183116652550) (lf 774708756574732316) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1433647) (lf 7379508360984463310872) (lf 1433647) (lf 1433647)) (node (lf 13624729743) (lf 1008923970718318668) (lf 13624729743) (lf 13624729743)) (node (lf 17249001689) (lf 108861718052886) (lf 17249001689) (lf 17249001689))) (node (node (lf 810733705035423890) (lf 878297596391964716) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 134702322573461) (lf 10469605404) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564384969) (lf 13154607172) (lf 14564384969) (lf 14564384969)) (node (lf 3375377) (lf 118760409858116) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597579) (lf 3440973) (lf 1062968271127281752) (lf 1597579)) (node (lf 999903581552459926) (lf 123156241842260) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047702584) (lf 105564391079976) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 8707601867903835865096) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187370117) (lf 3539327) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318121808009) (lf 6198808653873847435288) (lf 97318121808009) (lf 97318121808009)) (node (lf 57730333745161) (lf 1008901980485746734) (lf 57730333745161) (lf 57730333745161)) (node (lf 130307833233580) (lf 140751448145932) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 6420178585566483398790) (lf 900805692213452828) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131404458745999) (lf 900803493995544600) (lf 131404458745999) (lf 131404458745999)) (node (lf 16309215443) (lf 1098963530357309448) (lf 16309215443) (lf 16309215443)) (node (lf 1153056760913526968) (lf 8707908120375079010326) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 118208171532423) (lf 95668450983982) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953443865) (lf 8265105201110486532124) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826971) (lf 891802896575283236) (lf 1826971) (lf 1826971)) (node (lf 3490077) (lf 15839395948) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 1153055657374416952) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 6346382602065745772560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 95669054717996) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 7969876220142187741192) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 107212048072720) (lf 11476770955) (lf 11476770955)) (node (lf 90068884478223274941366282) (lf 7084261376612771282968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 98961684267060) (lf 128106595131529) (lf 128106595131529)) (node (lf 13651122103080490516530) (lf 135249460641806) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 936828446616682632) (lf 810737553727979550) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 106114751733905) (lf 7895918118056491204636) (lf 106114751733905) (lf 106114751733905)) (node (lf 65426915254295) (lf 96767426281486) (lf 65426915254295) (lf 65426915254295)) (node (lf 210014640652350) (lf 107763280150566) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 48932092846101) (lf 1008905283517022260) (lf 48932092846101) (lf 48932092846101)) (node (lf 499755) (lf 774706002963824670) (lf 499755) (lf 499755)) (node (lf 1843423) (lf 114362363895876) (lf 1843423) (lf 1843423)) (node (lf 3260711) (lf 17181802604) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 1153040265150922822) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 92368640737296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 109964384813188) (lf 11543412780) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638257831) (lf 8707908112678497615880) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049483) (lf 864774695835664408) (lf 95118293049483) (lf 95118293049483)) (node (lf 11068532865973856010252) (lf 94568200896536) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928551710789) (lf 14362001492) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007283) (lf 127553281785876) (lf 2007283) (lf 2007283))) (node (node (lf 46731190542357) (lf 1008895937332641822) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140480991253) (lf 6641611578635998052380) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061472918) (lf 1098963531162615828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3318163) (lf 15839133804) (lf 3318163) (lf 3318163))) (node (node (lf 972878684850667668) (lf 15033172003) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 855787295240175770) (lf 8264952079822667284510) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 141302345474257) (lf 7969624018563054534664) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522869) (lf 7969822192339821985828) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 1153029267886997542) (lf 77978150488493595035746308)) (node (lf 990878240020267148) (lf 109964249694280) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 6420241649148895789096) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 118756383326216) (lf 1892547) (lf 1892547))) (node (node (lf 40133852274697) (lf 3277175) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999369) (lf 8264952072126085890064) (lf 57728185999369) (lf 57728185999369)) (node (lf 127008023044231) (lf 11677630510) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726059) (lf 135249326424076) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956875) (lf 878297595318222876) (lf 9731956875) (lf 9731956875)) (node (lf 11142328850567594852390) (lf 8264952076524132401176) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1071978771065159878) (lf 698139315229851656) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577667257) (lf 129752439291926) (lf 16577667257) (lf 16577667257))) (node (node (lf 1237015) (lf 13087637548) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 7379562406379015110684) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272217) (lf 15570526312) (lf 15101272217) (lf 15101272217)) (node (lf 3178773) (lf 135253084520516) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3391829) (lf 140753461706862) (lf 1089541)) (node (lf 319523) (lf 5756068777307456864272) (lf 319523) (lf 319523)) (node (lf 106115691389105) (lf 123156577386536) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852564549) (lf 6789149491433807593480) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261177481) (lf 878288798419763216) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447385737) (lf 85772107743256) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502125765) (lf 12080218164) (lf 119310502125765) (lf 119310502125765)) (node (lf 909359) (lf 81373390077966) (lf 909359) (lf 909359))) (node (node (lf 149534722342920) (lf 89620667334684) (lf 149534722342920) (lf 149534722342920)) (node (lf 8781505959783715651726) (lf 1008889885857775640) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327135158341) (lf 96767426265100) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153055660596461752) (lf 107763145932836) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 963853893275631750) (lf 1008901980485435427) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106115288703129) (lf 92369580261406) (lf 106115288703129) (lf 106115288703129)) (node (lf 999920077649821850) (lf 828753601303609382) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3473695) (lf 2097360) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 1044949475913433156) (lf 11074117765)) (node (lf 125905692598437) (lf 7084252365015470014480) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663171) (lf 783720898799976492) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 7969885227341442498568) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 878287699444989976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 7895918115857467949080) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 8265105214304626065460) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577880275) (lf 8707836058382994440206) (lf 16577880275) (lf 16577880275))) (node (node (lf 936845489248239752) (lf 13087522846) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 864788446912544912) (lf 756690504942682140) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104419557713788950) (lf 1044920335231418382) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2105569) (lf 127554489745446) (lf 2105569) (lf 2105569))) (node (node (lf 10330573028832560971784) (lf 13087801408) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 417835) (lf 7084333437505344225310) (lf 417835) (lf 417835)) (node (lf 1826975) (lf 1107993270875504708) (lf 1826975) (lf 1826975)) (node (lf 3375405) (lf 135256305746036) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 140751985573976) (lf 4765048839)) (node (lf 127005338427527) (lf 94567664025616) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630279) (lf 864785691555921964) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 78074720927756) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049477) (lf 83567984533528) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 7895981166252251250712) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249052438445024641036) (lf 900825484228100160) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16443547829) (lf 135249863294996) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801187861) (lf 810740302842593320) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 783712102170083356) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106603593) (lf 882790749182656534) (lf 48934106603593) (lf 48934106603593)) (node (lf 3482023) (lf 2097328) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 900825489529700416) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 10603888670) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942040) (lf 7231790284410349322248) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359035) (lf 7969876235535350530084) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 1044936280431722552) (lf 1335429)) (node (lf 1302559) (lf 117653516156995) (lf 1302559) (lf 1302559)) (node (lf 516127) (lf 95668786282536) (lf 516127) (lf 516127)) (node (lf 1925283) (lf 134149546344456) (lf 1925283) (lf 1925283))) (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 117657408552976) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 864786791604420654) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742797) (lf 6789149493632830849036) (lf 7315742797) (lf 7315742797))) (node (node (lf 11745239183) (lf 10469269532) (lf 11745239183) (lf 11745239183)) (node (lf 105015240155303) (lf 10201235480) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978771065127054) (lf 747682759421771784) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16443580633) (lf 140749300744214) (lf 16443580633) (lf 16443580633))) (node (node (lf 47830836371463) (lf 963877534184423468) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002857885867424759956) (lf 8265006121918684200988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 680011) (lf 16375832692) (lf 680011) (lf 680011)) (node (lf 3326231) (lf 127556637229126) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 1153029269094957112) (lf 4630585349)) (node (lf 1368227) (lf 6420151563962208682000) (lf 1368227) (lf 1368227)) (node (lf 9445602264933595545776) (lf 900812290088566824) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16443580645) (lf 828759097586679816) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454313395251101828) (lf 878297594512916496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 702645110390882328) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455614601) (lf 7379562419573154644020) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976937) (lf 11812323342) (lf 7449976937) (lf 7449976937))) (node (node (lf 97316511015049) (lf 963856087936163868) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783085) (lf 6346391615862070296604) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327135043605) (lf 972862741059141644) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443613373) (lf 127554355527716) (lf 16443613373) (lf 16443613373))) (node (node (lf 13745439023113) (lf 13087703092) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 756691604454309918) (lf 12416622745) (lf 12416622745)) (node (lf 6510321693) (lf 1044926383417786406) (lf 6510321693) (lf 6510321693)) (node (lf 3195173) (lf 135254426697816) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3473761) (lf 9002983993249698086980) (lf 13221798021)) (node (lf 125905692565637) (lf 6420178585559972954128) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042086981) (lf 7084360466799689891884) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927751) (lf 972891877848842248) (lf 7449927751) (lf 7449927751))) (node (node (lf 42333143965709) (lf 783709901133471768) (lf 42333143965709) (lf 42333143965709)) (node (lf 24741897609229) (lf 7084306412609045069848) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262138234951729288) (lf 117660629778496) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2007157) (lf 90169885884436) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 89620801486878) (lf 14161191059) (lf 14161191059)) (node (lf 11289920812058490978322) (lf 6641602571436743295004) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 119311441649815) (lf 10403086356) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 135251071254566) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462601) (lf 1335372) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548459) (lf 7895990176750040891422) (lf 1548459) (lf 1548459)) (node (lf 193520556802136) (lf 1071965573368102982) (lf 193520556802136) (lf 193520556802136)) (node (lf 3506477) (lf 6789149506826970382372) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 8707908156658962727000) (lf 13355786375)) (node (lf 1035920284480454790) (lf 774698306382430224) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12027664485213765386246) (lf 8265042159511796252716) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047028777) (lf 8781316788803793485836) (lf 7047028777) (lf 7047028777))) (node (node (lf 774704907479523466) (lf 107212584943640) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 130304007577741) (lf 7084333434206809341976) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027415751) (lf 1008911876090331200) (lf 14027415751) (lf 14027415751)) (node (lf 1684411689229664342) (lf 936849887495389204) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 99516071190675) (lf 900812295390167080) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987297813) (lf 98966515908636) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106505241) (lf 1098963531296833558) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211529) (lf 118759604551736) (lf 3211529) (lf 3211529))) (node (node (lf 1302683) (lf 105558753935395) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 864777994974527518) (lf 12953559221) (lf 12953559221)) (node (lf 827427) (lf 8707529810309797806088) (lf 827427) (lf 827427)) (node (lf 3350935) (lf 8707836070477622345764) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 140750643134532) (lf 1335431)) (node (lf 10551816850382935736334) (lf 117653516222499) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105565935485086) (lf 7379508369780556333096) (lf 105565935485086) (lf 105565935485086)) (node (lf 1876069) (lf 792723703497785352) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716168335497) (lf 864770298930003984) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 95663149383726) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315497005) (lf 936849886958518284) (lf 7315497005) (lf 7315497005))) (node (node (lf 96217938911367) (lf 864776894657355804) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458762415) (lf 864774696439644184) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101206673) (lf 972852292208517128) (lf 15101206673) (lf 15101206673)) (node (lf 17248886969) (lf 1044949472826425366) (lf 17248886969) (lf 17248886969))) (node (node (lf 87421443301511) (lf 11678277678) (lf 87421443301511) (lf 87421443301511)) (node (lf 1515577) (lf 963856087936237596) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 2097307) (lf 1810635) (lf 1810635)) (node (lf 3375389) (lf 135253218738246) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3293529) (lf 140751448506424) (lf 2483200005)) (node (lf 29140078370853) (lf 7379382255796850196496) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620096901296) (lf 963862685006069800) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906676933) (lf 936849886690082824) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 900809545336029200) (lf 1138699) (lf 1138699)) (node (lf 8560118009301034107016) (lf 6346391613663047041048) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119311039013061) (lf 8265006135112823734324) (lf 119311039013061) (lf 119311039013061)) (node (lf 24696963180) (lf 118756785979406) (lf 24696963180) (lf 24696963180))) (node (node (lf 114908697043081) (lf 774708756708950046) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751783057) (lf 7084261378811794538524) (lf 106114751783057) (lf 106114751783057)) (node (lf 102762974726246480931749908) (lf 1107970729880502284) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753327849660) (lf 135250937036836) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 48929945346057) (lf 98966985932852) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416524441) (lf 94568603549726) (lf 12416524441) (lf 12416524441)) (node (lf 1843421) (lf 972878684984377400) (lf 1843421) (lf 1843421)) (node (lf 3326245) (lf 135255500439656) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543577607) (lf 3162467) (lf 972891882009591878) (lf 1543577607)) (node (lf 8412526037914533249156) (lf 7379409277394614468624) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 8264952087519248678956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 8707836055084459556872) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217674757) (lf 10939990040) (lf 42334217674757) (lf 42334217674757)) (node (lf 11068316684945203691532) (lf 7895963151853741735960) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5167996939) (lf 123158724870216) (lf 5167996939) (lf 5167996939)) (node (lf 1675403390463148084) (lf 107762072190996) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 1220629) (lf 86867056287774) (lf 1220629) (lf 1220629)) (node (lf 1089970077883973778) (lf 774704902915325980) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9076798002144061571270) (lf 828747553519894548) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 13288996934) (lf 3227907) (lf 3227907))) (node (node (lf 119307280490633) (lf 688195) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564827) (lf 7379508364282998194206) (lf 1564827) (lf 1564827)) (node (lf 141302345490649) (lf 1098997066737025112) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506479) (lf 972874287541846052) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208417415) (lf 3539315) (lf 9003074085033454960744) (lf 11208417415)) (node (lf 22542605918217) (lf 7379481334988652527632) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430052551) (lf 963864884029325356) (lf 14430052551) (lf 14430052551)) (node (lf 15638241481) (lf 101164465455116) (lf 15638241481) (lf 15638241481))) (node (node (lf 17043571204107) (lf 711654507528044572) (lf 17043571204107) (lf 17043571204107)) (node (lf 8707655931444491223180) (lf 7895990173451506008088) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730823) (lf 963880277192048712) (lf 16040730823) (lf 16040730823)) (node (lf 17249001717) (lf 8707908119275567382548) (lf 17249001717) (lf 17249001717))) (node (node (lf 99516071190661) (lf 92369916166184) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593222676) (lf 7896017197248293535772) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332287234073) (lf 1441819) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162383) (lf 135252279214136) (lf 3162383) (lf 3162383))) (node (node (lf 10478020865789331144716) (lf 963875879145439267) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685058221) (lf 900806791993557022) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 1153003977105915912) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473729) (lf 1153049058962374692) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286727) (lf 3195205) (lf 936849888703348774) (lf 286727)) (node (lf 103914386137229) (lf 109964249628744) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548445) (lf 963857187447930910) (lf 1548445) (lf 1548445)) (node (lf 1876131) (lf 107761266884616) (lf 1876131) (lf 1876131))) (node (node (lf 22541129293831) (lf 3342709) (lf 22541129293831) (lf 22541129293831)) (node (lf 31338833158153) (lf 7084360451406527102992) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503909063) (lf 105564793733166) (lf 15503909063) (lf 15503909063)) (node (lf 7449960523) (lf 129751768203276) (lf 7449960523) (lf 7449960523))) (node (node (lf 9961448981879765196806) (lf 878296495806578716) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 25841409253391) (lf 810731500911099928) (lf 25841409253391) (lf 25841409253391)) (node (lf 14966907023) (lf 1008923970718318676) (lf 14966907023) (lf 14966907023)) (node (lf 17249001657) (lf 13959872534) (lf 17249001657) (lf 17249001657))) (node (node (lf 810731505810817156) (lf 878300894926897196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447589) (lf 10469670940) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441666201) (lf 13288824902) (lf 119311441666201) (lf 119311441666201)) (node (lf 3408145) (lf 127556503011396) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335443) (lf 3457357) (lf 1098997068146311256) (lf 1335443)) (node (lf 999903581552459918) (lf 123151745450051) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 175926223028284) (lf 109962437656616) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852630117) (lf 8781388844198808289288) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261111941) (lf 117660831105059) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104984289445) (lf 6346382606463792283672) (lf 128104984289445) (lf 128104984289445)) (node (lf 12101460469257547055112) (lf 8265105211006091182126) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1957999) (lf 8707836057283482812428) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 900827138327379996) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 7896107267041817853976) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 1107970729612066824) (lf 14430134419) (lf 14430134419)) (node (lf 1153056760913395896) (lf 91270471270436) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 711652314142883974) (lf 107214061273134) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1405154423310975000) (lf 6346436652957855711262) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1728715) (lf 972867689868099620) (lf 1728715) (lf 1728715)) (node (lf 3359007) (lf 15973613678) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 936857587298123844) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 6420169578360718196752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 7084333445201925619756) (lf 680003) (lf 680003)) (node (lf 9003074085041038983332) (lf 8707745983091911983112) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624254603) (lf 1008895936393117712) (lf 13624254603) (lf 13624254603)) (node (lf 11745468587) (lf 7379409281792660979736) (lf 11745468587) (lf 11745468587)) (node (lf 128107668971721) (lf 963869282075770932) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577896691) (lf 17181032462) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638247921714299016) (lf 878300893987373086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7084346957107568115856) (lf 8264852999531353325596) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 65426781003799) (lf 828747553117241358) (lf 65426781003799) (lf 65426781003799)) (node (lf 25636552766) (lf 108862791794726) (lf 25636552766) (lf 25636552766))) (node (node (lf 48932092846089) (lf 12885426211) (lf 48932092846089) (lf 48932092846089)) (node (lf 499739) (lf 8264916051025648255006) (lf 499739) (lf 499739)) (node (lf 15101321375) (lf 972885282054144068) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 134156391448686) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764852231) (lf 3178857) (lf 1153055658313941062) (lf 4764852231)) (node (lf 10847144904496058220550) (lf 756683907336044560) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1026930679425286276) (lf 117659287601196) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577847527) (lf 1153049057083326472) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321394720901) (lf 878307490654584856) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577771) (lf 7084324427007554584600) (lf 130304007577771) (lf 130304007577771)) (node (lf 42336231399437) (lf 15033172052) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662517) (lf 129752305074196) (lf 16443662517) (lf 16443662517))) (node (node (lf 46732801155093) (lf 774711505823563816) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412517) (lf 95667980976156) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798001593970114710) (lf 1107970730417373204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326211) (lf 15973351534) (lf 3326211) (lf 3326211))) (node (node (lf 7969822186296669536392) (lf 15033720928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548349) (lf 105563719991326) (lf 1548349) (lf 1548349)) (node (lf 141302345441489) (lf 81372987424776) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178809) (lf 8560118002699601379364) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1153040263003439142) (lf 1106053)) (node (lf 990895282651873428) (lf 963880284506996808) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 532543) (lf 94569274638376) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 127552476479496) (lf 1892515) (lf 1892515))) (node (node (lf 40134926016521) (lf 3309943) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318121824421) (lf 105562780467216) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466154191170060422) (lf 117659421818926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 17181016076) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365063) (lf 810737553593761820) (lf 87420906365063) (lf 87420906365063)) (node (lf 11142328850567594852366) (lf 105563317338136) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999913480043151502) (lf 698140414741495816) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17248985321) (lf 134150485868566) (lf 17248985321) (lf 17248985321))) (node (node (lf 17044108140563) (lf 864785697394393132) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702322458773) (lf 864776895462899740) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564270233) (lf 15838961772) (lf 14564270233) (lf 14564270233)) (node (lf 3277077) (lf 17181474884) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3424597) (lf 140753864360052) (lf 872488965)) (node (lf 352291) (lf 5829855753602429288464) (lf 352291) (lf 352291)) (node (lf 141300197744817) (lf 7379562412976084877352) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564517) (lf 936839991085285384) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261243017) (lf 756694357259911184) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222793) (lf 7084252369413516525592) (lf 101716705222793) (lf 101716705222793)) (node (lf 110514274869385) (lf 12080283700) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943791) (lf 82472901722126) (lf 16040943791) (lf 16040943791))) (node (node (lf 149534722326536) (lf 85767544659996) (lf 149534722326536) (lf 149534722326536)) (node (lf 8781505959783715618958) (lf 963853888913047576) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327403610181) (lf 828747552983023628) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248985325) (lf 108862657576996) (lf 17248985325) (lf 17248985325))) (node (node (lf 963857191877664902) (lf 1008901984982138926) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12953526453) (lf 7084306415907579953182) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 882796796832153638) (lf 1810525) (lf 1810525)) (node (lf 3490079) (lf 127557845188696) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 1062963874422947908) (lf 13221601413)) (node (lf 125906229469349) (lf 702640712344371216) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 7895990184446622285868) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 8560181037701221892104) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 711652308504789016) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 8264852997332330070040) (lf 15772016811) (lf 15772016811)) (node (lf 8560262142083443769540) (lf 109964048269376) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577880243) (lf 8707908115977032499214) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 864780749256523806) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912512144) (lf 7895963154052764991516) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 119311441748167) (lf 1071941932995690510) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105537) (lf 129753513033766) (lf 2105537) (lf 2105537))) (node (node (lf 84122774184073) (lf 13422362659) (lf 84122774184073) (lf 84122774184073)) (node (lf 11584834534455200006170) (lf 7379481342685233922078) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1843297) (lf 140750642249755) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 17181868148) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597689991) (lf 3342697) (lf 1062977069367787624) (lf 9597689991)) (node (lf 783718705347707014) (lf 7084324422609508073488) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 56630687899719) (lf 864785692092792876) (lf 56630687899719) (lf 56630687899719)) (node (lf 15503777959) (lf 81373255860236) (lf 15503777959) (lf 15503777959))) (node (node (lf 6346382602072256233604) (lf 107212584878104) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 8264916047727113371672) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124496039062568972) (lf 7896107289032050409536) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023543) (lf 17181081620) (lf 2023543) (lf 2023543))) (node (node (lf 46732801122309) (lf 11275624488) (lf 46732801122309) (lf 46732801122309)) (node (lf 64325255864357) (lf 783712102706954268) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106603545) (lf 972862741730230294) (lf 48934106603545) (lf 48934106603545)) (node (lf 3514795) (lf 107764488110136) (lf 3514795) (lf 3514795))) (node (node (lf 237595) (lf 900827140743299136) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 117658348077086) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942032) (lf 7305577260705321746440) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391803) (lf 8707745998485074772004) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 140749837828152) (lf 1597573)) (node (lf 34636696838159) (lf 117660831105100) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575599) (lf 783718699776720936) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 135249057988616) (lf 1990851) (lf 1990851))) (node (node (lf 79791760605869319544422404) (lf 3219847) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716705222823) (lf 123154966773776) (lf 101716705222823) (lf 101716705222823)) (node (lf 40136939708425) (lf 7896071250339426730030) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930564993069) (lf 114361021595660) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 96217938911371) (lf 10940022812) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524477583) (lf 117657945423896) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978770662473870) (lf 828747552714588168) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443580601) (lf 936849887629606934) (lf 16443580601) (lf 16443580601))) (node (node (lf 10256777027746147745798) (lf 1008900885470511148) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002839869819446395028) (lf 900805693018800156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558296054108602394) (lf 16509747227) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3375385) (lf 129755660517446) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 7969885253729721565240) (lf 1409392645)) (node (lf 1400995) (lf 6641512492847125954576) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 7896107275837910876200) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 114361021562888) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454317793297612932) (lf 810737552788455440) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8560081976655523119240) (lf 7895909108658213191704) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906183) (lf 864790089602433076) (lf 128107668906183) (lf 128107668906183)) (node (lf 202317522370664) (lf 107761669537806) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 114908697059465) (lf 963877533110681628) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318524526737) (lf 6420178592157042720796) (lf 97318524526737) (lf 97318524526737)) (node (lf 102762974726248130400632900) (lf 1044920335097200652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140753864851676) (lf 129753378816036) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 31337759301653) (lf 864790095440904244) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288604825) (lf 8264898036627138740254) (lf 106115288604825) (lf 106115288604825)) (node (lf 6241820749) (lf 108863463579718) (lf 6241820749) (lf 6241820749)) (node (lf 3227941) (lf 17181638744) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 1153040265016705092) (lf 7231862348606289805445)) (node (lf 6641602578041397330052) (lf 6641539514444890226704) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412128261) (lf 7379508371979579588652) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927719) (lf 1044949471886901256) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217707533) (lf 878297595049787416) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403964965) (lf 7379454317788934766616) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 123158187999296) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 64329148440629) (lf 91269397528596) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12013723795) (lf 86866519416862) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 94568469331996) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 738675560972320788) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 17181229094) (lf 3187075) (lf 3187075))) (node (node (lf 119307280507017) (lf 622659) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548443) (lf 8264925058224903012382) (lf 1548443) (lf 1548443)) (node (lf 23623114844) (lf 17181573275) (lf 23623114844) (lf 23623114844)) (node (lf 3359023) (lf 8560036937906308562980) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134610055) (lf 3408241) (lf 9003074076237361938520) (lf 10134610055)) (node (lf 1035923583015338118) (lf 6641611572038928285712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736542807803314182) (lf 94563637755948) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282128667113555558440) (lf 90169349013516) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 774704907278172292) (lf 963853888912908312) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130303739076749) (lf 7379481339386699038744) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730827) (lf 963875879145603136) (lf 16040730827) (lf 16040730827)) (node (lf 16577880279) (lf 1044949472692207636) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626131) (lf 900812289283219496) (lf 99516339626131) (lf 99516339626131)) (node (lf 93089501971846011145191444) (lf 7084360458003596869660) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287332425) (lf 1107970730551590934) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 127555697705016) (lf 3260681) (lf 3260681))) (node (node (lf 1269907) (lf 105564055699520) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 864777995511398430) (lf 12953559213) (lf 12953559213)) (node (lf 942183) (lf 9002677715489687502856) (lf 942183) (lf 942183)) (node (lf 3375425) (lf 9002983975657512042532) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 118761215885400) (lf 1597575)) (node (lf 105014031999119) (lf 117658683621460) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581121) (lf 810740297540993064) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 6789140484234552836104) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001325703) (lf 3408255) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160359) (lf 900799095949033488) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745221) (lf 963865983540887598) (lf 57730333745221) (lf 57730333745221)) (node (lf 13429720636300764741676) (lf 1153022669072302092) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671480967) (lf 864780749122306076) (lf 10671480967) (lf 10671480967)) (node (lf 131403519221903) (lf 864774696976515096) (lf 131403519221903) (lf 131403519221903)) (node (lf 123159329702032) (lf 972862740790706184) (lf 123159329702032) (lf 123159329702032)) (node (lf 17248755897) (lf 140751448227862) (lf 17248755897) (lf 17248755897))) (node (node (lf 118208171548823) (lf 864786790262095907) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542185) (lf 1008892084881031196) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810587) (lf 747687708499165220) (lf 1810587) (lf 1810587)) (node (lf 3391773) (lf 17181491270) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3342681) (lf 1153040264211398712) (lf 4630683653)) (node (lf 29140078338053) (lf 684626313297985552) (lf 29140078338053) (lf 29140078338053)) (node (lf 1597507) (lf 1008898681950863400) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 8560117987306438590472) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 900827137522073616) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 6420178589958019465240) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 900818886621462580) (lf 128107132035269) (lf 128107132035269)) (node (lf 24696963176) (lf 127552879132686) (lf 24696963176) (lf 24696963176))) (node (node (lf 114910844559501) (lf 878296495940796446) (lf 114910844559501) (lf 114910844559501)) (node (lf 106114751766697) (lf 7379409283991684235292) (lf 106114751766697) (lf 106114751766697)) (node (lf 1761367) (lf 698139315632504846) (lf 1761367) (lf 1761367)) (node (lf 134156258083004) (lf 17181212708) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 48932092846103) (lf 963869287243235380) (lf 48932092846103) (lf 48932092846103)) (node (lf 864792845361676440) (lf 7084324430306089467934) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101304989) (lf 1044936279022436408) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 17181769832) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 1044949476047650886) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 711647911062257680) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 105564659515436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 9002983960264349253640) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217805837) (lf 10201096216) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532865973856059428) (lf 8264898033328603856920) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12175328511995280900106) (lf 688204) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 13724904574675183108148) (lf 108861583835156) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 29139004465171) (lf 107212987596830) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 774704903452196892) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 882790749048438804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260675) (lf 1704112) (lf 3260675) (lf 3260675))) (node (node (lf 119309428007049) (lf 1597524) (lf 119309428007049) (lf 119309428007049)) (node (lf 1466539) (lf 810734799445983262) (lf 1466539) (lf 1466539)) (node (lf 141302345490641) (lf 1071984265065775208) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277107) (lf 1044931881579905060) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355901063) (lf 3178869) (lf 1153055660864077932) (lf 13355901063)) (node (lf 57727112241189) (lf 783705505100316688) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 1008900880974118956) (lf 15503794375) (lf 15503794375)) (node (lf 15638241449) (lf 108861046964236) (lf 15638241449) (lf 15638241449))) (node (node (lf 17043571204103) (lf 878288799225069596) (lf 17043571204103) (lf 17043571204103)) (node (lf 8707709976289488486540) (lf 8264925054926368129048) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027382927) (lf 1008916274136907848) (lf 14027382927) (lf 14027382927)) (node (lf 16577896681) (lf 11812388886) (lf 16577896681) (lf 16577896681))) (node (node (lf 99516339626117) (lf 1008898686447255592) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740197) (lf 8264952078723155656732) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691760790363645214744) (lf 1441947) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3211535) (lf 17181376568) (lf 3211535) (lf 3211535))) (node (node (lf 10478164980977407000588) (lf 963875879145463872) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058205) (lf 7896107270340352737310) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 90169080578056) (lf 1892581) (lf 1892581)) (node (lf 3506497) (lf 1153051257985663012) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 548871) (lf 3227973) (lf 8560118003799113007142) (lf 548871)) (node (lf 121506572181645) (lf 109962102210632) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 1008893184392724510) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 108860778528776) (lf 1925351) (lf 1925351))) (node (node (lf 40133315338247) (lf 3162487) (lf 40133315338247) (lf 40133315338247)) (node (lf 57728185999397) (lf 810727102864588816) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430036103) (lf 109962840309806) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 130851279847436) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448981879698046982) (lf 783712100156727324) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 34637770711055) (lf 810731501447970840) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040648847) (lf 698134917183275016) (lf 16040648847) (lf 16040648847)) (node (lf 16577798361) (lf 118757322850326) (lf 16577798361) (lf 16577798361))) (node (node (lf 810733704834072708) (lf 11543085091) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973625493) (lf 117658213859356) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384921) (lf 1704091) (lf 14564384921) (lf 14564384921)) (node (lf 3457297) (lf 129755526299716) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597587) (lf 3539277) (lf 140751985311832) (lf 1597587)) (node (lf 8191210140077751713934) (lf 123158389325908) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028280) (lf 11274911784) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315693637) (lf 1153011673687425032) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001391241) (lf 878285499884830736) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168319113) (lf 6420169582758764707864) (lf 101716168319113) (lf 101716168319113)) (node (lf 12101532535098123534344) (lf 105565196386356) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 909419) (lf 8707908114877520871436) (lf 909419) (lf 909419))) (node (node (lf 9346855575561) (lf 85767007789084) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715651750) (lf 83568521478168) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16309182611) (lf 10403020812) (lf 16309182611) (lf 16309182611)) (node (lf 1108019664322756792) (lf 11812503588) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 7895918115861830975622) (lf 107214061338670) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1405158271937216536) (lf 6420223629252828135454) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1728667) (lf 1044925283906158628) (lf 1728667) (lf 1728667)) (node (lf 3408159) (lf 16376266868) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 7969885260326791331908) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 6641530507245635469328) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 7379481350381815316524) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1153029265873731592) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 734172511369134104) (lf 11476787339) (lf 11476787339)) (node (lf 11611234443) (lf 711652309108768792) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013001) (lf 1008905279020564532) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443662547) (lf 114361021612046) (lf 16443662547) (lf 16443662547))) (node (node (lf 936845489248256140) (lf 10940039198) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 864788446912544936) (lf 6641584557038233780252) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 65426780905495) (lf 882790748645785614) (lf 65426780905495) (lf 65426780905495)) (node (lf 25636487230) (lf 13960003622) (lf 25636487230) (lf 25636487230))) (node (node (lf 10330428896601853558792) (lf 12886237248) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516147) (lf 6641611579735509680158) (lf 516147) (lf 516147)) (node (lf 1827031) (lf 1044942876092203076) (lf 1827031) (lf 1827031)) (node (lf 3326247) (lf 135255903092846) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617434119) (lf 3211625) (lf 1062968273274765400) (lf 2617434119)) (node (lf 96218610196615) (lf 756683907872915472) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026930679425286276) (lf 123156845821996) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 9003074032256896827400) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743109) (lf 900809545872900120) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125901) (lf 774702703892070424) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 123159664394326) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007269) (lf 130851816718356) (lf 2007269) (lf 2007269))) (node (node (lf 29139004465157) (lf 783718705078321192) (lf 29139004465157) (lf 29139004465157)) (node (lf 64324987412501) (lf 7084333436405832597532) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 10403102742) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 16376004724) (lf 3350935) (lf 3350935))) (node (node (lf 972878684850667656) (lf 15033172035) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575925) (lf 109961766567966) (lf 4362575925) (lf 4362575925)) (node (lf 9445746397716005191888) (lf 6051198663690790535176) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211577) (lf 9002839860469435924516) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1153049059096592422) (lf 1138821)) (node (lf 990895282651873420) (lf 5637767235) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228243487) (lf 7379472340983537303592) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 129751499767816) (lf 1990891) (lf 1990891))) (node (node (lf 79790579942186610048679940) (lf 3342711) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335525) (lf 109960827043856) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 123156980039726) (lf 1646665) (lf 1646665)) (node (lf 1071986469458493610) (lf 8560027917512914272268) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 96217938927759) (lf 810733699330375708) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524510375) (lf 109961363914776) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071971074081079438) (lf 10402988040) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17248985305) (lf 135249997512726) (lf 17248985305) (lf 17248985305))) (node (node (lf 47830836387863) (lf 94568939356204) (lf 47830836387863) (lf 47830836387863)) (node (lf 6936804533563976614036) (lf 864776895999770652) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008925627905540248) (lf 15972810779) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162391) (lf 13960265798) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 936856486981173304) (lf 1409359877)) (node (lf 417827) (lf 6198790635077291409424) (lf 417827) (lf 417827)) (node (lf 141300197695665) (lf 8265006128515753967656) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778560549) (lf 8560036922513145774088) (lf 6778560549) (lf 6778560549))) (node (node (lf 6198790635083801870468) (lf 878296495001272336) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289417) (lf 7379400274593406222360) (lf 128104984289417) (lf 128104984289417)) (node (lf 119311039013063) (lf 117659824472116) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911023) (lf 90169483231246) (lf 16040911023) (lf 16040911023))) (node (node (lf 97316511015053) (lf 107212853379100) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959233624260750) (lf 1008889885857841176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 882790748511567884) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248919773) (lf 13959987236) (lf 17248919773) (lf 17248919773))) (node (node (lf 963857191810515078) (lf 12080021539) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101716973658265) (lf 7379454321087469649950) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321749) (lf 891803996086911014) (lf 6510321749) (lf 6510321749)) (node (lf 3522847) (lf 129756868477016) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 140751448604740) (lf 11074183301)) (node (lf 125905424130181) (lf 6198817656675055681552) (lf 125905424130181) (lf 125905424130181)) (node (lf 1613893) (lf 8264925065921484406828) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 9002902895471056437256) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932939) (lf 878288798956634136) (lf 42333143932939) (lf 42333143932939)) (node (lf 8633859947400709554314) (lf 6420223625954293252120) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7969930299079227113608) (lf 12885524544) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16309182643) (lf 82473304375316) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 878307491057238046) (lf 10134659219) (lf 10134659219)) (node (lf 864788446778294416) (lf 8264898035527627112476) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 119311441748119) (lf 1098963530759962638) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248821441) (lf 130853024677926) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715094462613) (lf 13422362691) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564861) (lf 783713201681711134) (lf 1564861) (lf 1564861)) (node (lf 193520556802136) (lf 972886381565771846) (lf 193520556802136) (lf 193520556802136)) (node (lf 3440941) (lf 17181884534) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10134560903) (lf 3244397) (lf 140753327751276) (lf 10134560903)) (node (lf 1035923583082487970) (lf 7379472327789397770256) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 47833655336967) (lf 7896071249239915102252) (lf 47833655336967) (lf 47833655336967)) (node (lf 9076870068535266164902) (lf 6051198665889813790732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 702640716170477700) (lf 89620398899224) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103915728511117) (lf 6641611576436974796824) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124504285601153036) (lf 105558754033728) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986896983) (lf 8707601874500905631764) (lf 7986896983) (lf 7986896983))) (node (node (lf 83418980840614172431630340) (lf 13087604776) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 7895990175650529263644) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348809) (lf 1044920335768289302) (lf 53332287348809) (lf 53332287348809)) (node (lf 3547567) (lf 108863999754296) (lf 3547567) (lf 3547567))) (node (node (lf 253979) (lf 105564055633984) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 123155906297886) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 936830095480487944) (lf 843877) (lf 843877)) (node (lf 3473723) (lf 1153029267752779812) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 891820490170613828) (lf 1138823)) (node (lf 1288063580369010710) (lf 123156241842252) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 12953575583) (lf 8264925063722461151272) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 17180983304) (lf 1990819) (lf 1990819))) (node (node (lf 79791760605869320014209030) (lf 3416479) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318121824393) (lf 7379562399781945344016) (lf 97318121824393) (lf 97318121824393)) (node (lf 57730333745223) (lf 8265006131814288850990) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693645) (lf 972874285931233292) (lf 7315693645) (lf 7315693645))) (node (node (lf 10671480971) (lf 10469531676) (lf 10671480971) (lf 10671480971)) (node (lf 131403519221927) (lf 123155503644696) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101206729) (lf 882790748243132424) (lf 15101206729) (lf 15101206729)) (node (lf 16443449529) (lf 936856484699471894) (lf 16443449529) (lf 16443449529))) (node (node (lf 87421443301523) (lf 1008913530458210348) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857884217955877012) (lf 7896107269240841109532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 16510050422) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 130855172161606) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3211609) (lf 1153030368606601272) (lf 2483134469)) (node (lf 1466531) (lf 83572547584016) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151792) (lf 92364614500392) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638241445) (lf 972874285662797832) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454317793767399558) (lf 10939924496) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8560118005452542083208) (lf 8264843990133075312664) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502125705) (lf 864790090139303988) (lf 119310502125705) (lf 119310502125705)) (node (lf 202317522370664) (lf 108861181181966) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 114910844559503) (lf 1008895937198424092) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751783081) (lf 6641539521041959993372) (lf 106114751783081) (lf 106114751783081)) (node (lf 102762089264516544363790356) (lf 1071941932861472780) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140753864851644) (lf 130852890460196) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 48929945346069) (lf 900818892459933748) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526441) (lf 6420241643651337650206) (lf 12953526441) (lf 12953526441)) (node (lf 6241820701) (lf 118759068229720) (lf 6241820701) (lf 6241820701)) (node (lf 3260709) (lf 129757942218856) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1153051260133146692) (lf 1105927)) (node (lf 8412526040113757855906) (lf 86871082516496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55530505150469) (lf 810742496027377708) (lf 55530505150469) (lf 55530505150469)) (node (lf 7986798663) (lf 140751448113160) (lf 7986798663) (lf 7986798663))) (node (node (lf 24740957888517) (lf 810737553325326360) (lf 24740957888517) (lf 24740957888517)) (node (lf 59927477723173) (lf 756688305382555672) (lf 59927477723173) (lf 59927477723173)) (node (lf 1663051) (lf 13422395464) (lf 1663051) (lf 1663051)) (node (lf 1675403390463279188) (lf 11812372500) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 14161207443) (lf 107212987531294) (lf 14161207443) (lf 14161207443)) (node (lf 16308936883) (lf 7084324429206577840156) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164759) (lf 747682760227078164) (lf 135804116164759) (lf 135804116164759)) (node (lf 3195139) (lf 12349472824) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007063) (lf 1597516) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564851) (lf 98966650126366) (lf 1564851) (lf 1564851)) (node (lf 23623114840) (lf 1044953871208480856) (lf 23623114840) (lf 23623114840)) (node (lf 3408175) (lf 1153012775078117412) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 1153051261475323992) (lf 11208351879)) (node (lf 1384489) (lf 95667175669776) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 963864884029259820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 91268860657676) (lf 15638257865) (lf 15638257865))) (node (node (lf 774704907479523460) (lf 963877532842246168) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 6936768500368374268044) (lf 783709903146827800) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027415695) (lf 1008911876090396736) (lf 14027415695) (lf 14027415695)) (node (lf 16577781975) (lf 140751448211476) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657349) (lf 900827139132686376) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593337364) (lf 7379508363183486566428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287332377) (lf 11007123492) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293449) (lf 130854232637496) (lf 3293449) (lf 3293449))) (node (node (lf 1269899) (lf 105558753960000) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 7896071241543333707806) (lf 12953559197) (lf 12953559197)) (node (lf 942187) (lf 82472499068936) (lf 942187) (lf 942187)) (node (lf 3408193) (lf 1153040262869221412) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204363) (lf 3375437) (lf 127557308907624) (lf 1204363)) (node (lf 855771350710796430) (lf 117653516222531) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187619047702584) (lf 7896017203845363302440) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 7969732104954111623176) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370119) (lf 3473791) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447402121) (lf 79170474967056) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166948361) (lf 1008901980485681198) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726061) (lf 8707745985290935238668) (lf 15906726061) (lf 15906726061))) (node (node (lf 11745222791) (lf 878307490923020316) (lf 11745222791) (lf 11745222791)) (node (lf 105015105872015) (lf 7896071238244798824472) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 1044920334828765192) (lf 1728595) (lf 1728595)) (node (lf 15638143161) (lf 8707836062781040951318) (lf 15638143161) (lf 15638143161))) (node (node (lf 118207768879239) (lf 864786796906020910) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542169) (lf 963856087936303132) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827027) (lf 828752501791981604) (lf 1827027) (lf 1827027)) (node (lf 3440925) (lf 14497218648) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 1153049060304551992) (lf 4630814725)) (node (lf 55528894341157) (lf 684626313834856464) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 8265105207707556298792) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 1153022668803866632) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033287691) (lf 107212048007184) (lf 5033287691) (lf 5033287691)) (node (lf 3154485291) (lf 6641539518842936737816) (lf 3154485291) (lf 3154485291)) (node (lf 114912455598217) (lf 900818887158333492) (lf 114912455598217) (lf 114912455598217)) (node (lf 24696946792) (lf 129751902421006) (lf 24696946792) (lf 24696946792))) (node (node (lf 114910844559497) (lf 783715955963707422) (lf 114910844559497) (lf 114910844559497)) (node (lf 97318390276241) (lf 711654508132024348) (lf 97318390276241) (lf 97318390276241)) (node (lf 65426915254343) (lf 10403037198) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986864191) (lf 11812519974) (lf 7986864191) (lf 7986864191))) (node (node (lf 31337759285257) (lf 963869282075697204) (lf 31337759285257) (lf 31337759285257)) (node (lf 516157) (lf 7379472335485979164702) (lf 516157) (lf 516157)) (node (lf 1810589) (lf 1071957876786708536) (lf 1810589) (lf 1810589)) (node (lf 3211559) (lf 130857722298476) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3260771) (lf 140751448621126) (lf 4764803079)) (node (lf 1368103) (lf 711647911599128592) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 109962706092076) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577798375) (lf 9076770936559321677832) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720907) (lf 13087473688) (lf 86321394720907) (lf 86321394720907)) (node (lf 11068532857727317475340) (lf 6420241640352802766872) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1925323) (lf 14362001484) (lf 1925323) (lf 1925323)) (node (lf 13724904574675183108148) (lf 13959856148) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46731190509587) (lf 963857187447529502) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638579237) (lf 7895981168451274506268) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571222) (lf 972862741596012564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3285391) (lf 14496956504) (lf 3285391) (lf 3285391))) (node (node (lf 828746454143238280) (lf 14362632278) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466523) (lf 810734799982854174) (lf 1466523) (lf 1466523)) (node (lf 123709890961617) (lf 1108013062084804712) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391797) (lf 140749300858916) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13356032135) (lf 3195253) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174537) (lf 783705505637187600) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512007) (lf 98967723868206) (lf 13490512007) (lf 13490512007)) (node (lf 15638012073) (lf 13959790604) (lf 15638012073) (lf 15638012073))) (node (node (lf 25840603766799) (lf 756694358065217564) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707709974640019669132) (lf 98966247473176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845521) (lf 117653516222540) (lf 16040845521) (lf 16040845521)) (node (lf 16577896633) (lf 101165136543766) (lf 16577896633) (lf 16577896633))) (node (node (lf 6641530511650192507012) (lf 783720896249823267) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 105563585773596) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272279) (lf 12349300792) (lf 15101272279) (lf 15101272279)) (node (lf 3244303) (lf 108864805060676) (lf 3244303) (lf 3244303))) (node (node (lf 10478164998020038606868) (lf 963877535526600768) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548469) (lf 86867056361502) (lf 1548469) (lf 1548469)) (node (lf 1925349) (lf 91268592222216) (lf 1925349) (lf 1925349)) (node (lf 3522881) (lf 828759099599945766) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p29402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ba851c447214546168b4805f230721ac8c0c0950eef212c3bb511983aa01bc05a4889845244621e8c22b07a11f063e0877f91121dfa8bfc6150c1245f62a9848ca2f7004400681a48f2300340d343d18c9e019c132439990e21e421cac39907a20e528bcc5c708f6156a869c07f21a545de0ce85c90abd45d62e185eca2e706b476c81c11ee506b60df81c51dc106a60d68019035145c68b891731e660a147ba517385120a2c79451719c1a380c1438dfca2df379470983731bf945b6118804b04a945ae20590bc8fa321e43e840c98a26142c0648122a2d3193433a51678c8609728b2c6870d61458e08b8028a2c31a942854275883209d28afc5fd0bfe1ac284cd0990619457606a8b9ca2b71fcc43647558eaa2192121c229006e0b641215159829e06128abc0c10245455606080f0a15b07cc85685aaa2a708cc335827489e3105427851518b2e166c285514f867a0edc05c514d91461fc61e688010fe1089620c8224841f07c4107514b876e10c28a4c6d710ce21fe44a887ea28f08d41638028a267017c8995145882a10c2407c7710eab1d544078474a287006c30c51418cb611d6220847486370c6c358513f888201ac23b46df8dbe44f63db888190e2220289dc1d51d7944e611986670c31153e0ab854f0a511ece3d99137912a1dca89ad09f10c944ce2208475012644c640788930ee120b6448882ca25f111c260912d808e119a895c00b0f62224c3a95129845243341234459887e1162893c44108e14496449880ea2473c9c7b0827d1e7d44861148242a23f01bc058511d80fe143288dc2e507c517a62e185e88d8f1b1c2d5511986d6188c01d8244a22f188424e8674a22b0e943de88930fc9441e16280c7024543160a7818081ef06742e4822681e703cc00780f6a17b3c142e94f458baa3c16212859190aa215c3fe422383e6088a278c2c506660caa276c4ed0b2213c221dc5af0aea173a21cc7690f51062639c873b0d8a18e430c4183830600440c442a7846201143208389054e096a05cc43b079e10e205bc0b9001a02da75ec06f016d3ae602884629d6b1dcc3acc00b0eb21d5a758c5d51d5f1d1c756d08b10991fa619990bc8f7721443cbc8910f2d0a7631a8460810f18dc1498680810b08cc14e8272800f43943ba400580ba017c02c8125010e020c04280071d6e3d6c7a28057062a08cc3dd8647000a09b21d3c6230485001602b91131f260014000828d052a3cb41d38f6e8f77015c876400780b601640038f0509fa3ab23afc2330f75001e02f8059000e1d7c75c90e31f491d7e003805909fa13ec760400780ba016402b80071eba3ae47a3831521bd0e9e311867510ce21a43ac875f0f661fa412183a705a210741a5400780ba016402b9107000e3ac4757911309fa3af2757c2330cda0c5475e829904e5001e02e8059000e3ac402b90de800f441c042808700ba01647588057046619b400387bb852a09ca003c3150cda08cc338844900ae001c24685530ab209cc18a828d06623abc62f82d90e521c9c3968ebe800f08cc25784a91d763ad43dd90c5000e3abc2738eab051a3afc02782ed0c7a0962889c2330cc60a641385111889212c4330848ca21f01440c2510da1f61f9a885c89310c920e63af88390af944260a781aa9d6313f4758510780be01648705105888e08c40298028a20718ec23050ffa1fe19d23b1c7631105440627984f90aaa16aa6a6cd4d0b5543fe87d886688cb190c0298464a1fb212c40550fb912a1eca87cc53d0af943de2978b22a1eb05441f147bb8c9218840028001218a19d406a886d04861d9e3b387ba819707dc06540078a5e001a187c313061e0f8a003c0070002188432486752186116a872c87110711dbe3d785d50ede21623d2d0e50f4943ce352832aa1e321342ea50ef8cd609ca876c23304e943ae0aa81a4a1d3053c0d250e7858a0cc419550e591362132871c5010a0e3e3a870cf5d1d6613f47ad42258b9607cc0908224a1bf08cc3368274a1bb0fdc21b50c58c92431286dc6210c4e1afa867c1f1219d43660b790d790121e36438878c90df222443747e38ede1f8a86ac8951009434e33682729063226c41850c18f3a213a3e6c8970f9920d60f990c08ed31da441a50d183e24302867c3f7041d4336405884b0f71432e2be8805112a20da864c7e111221e7a860c5bf2181431e1db867f0e51431600380010c42116433a90c3900a225443350c1880a083a85dc337217542fe35d88999132226c43948778d761dae3b58876a17b0fd421850bb876a10c2844c3ab211142e61ee832ea16f08d411b83e2a16b0b1417e50b384fa3cea858c7f70f3b225c3ce50af84920fec17b50ad82ae088a3efc8970fbd42ae225844d0b5542a616283fb07c5429e1fe817904194296107820b07fa0612851c63f08cd42863d8909f91261ef284ed087084d426e45184210fff1dbc3ff485b8eaa216c2fd50998e8e227c3ecc8790fb11f5644d87d4a12f053c014509583e60892849c1ef0816109410c90918fea423e44d87a4a11b22843d6c8570f59422e44d8898a1130fcc21850879132226c3fa47a388120fac0f6842501a21ff4100876d8eda1e8a3c2c1ed01a2080409484298f3a225c3c2420d83e20832213c429077e109a842c1ed0b660fac0ff508383de102c10b5081815a07a283fc4df0a15) (ReplayFast.packedGroup 6 0x88a90cc78d0f6d485e1cd81e2a42b188c33a51f78c9e47da8f5c03f23d60912909c64f0506098a908c05d05064722907c5970a15471603491c4a41b1b0489686f310862022167c68b059d482e3e883cca413174c3e4884e90d31bcc4218868a40f0b3430c52058b3e169428852038b4616a42865193a3260c427fac72d1fe948062c680ae859f030c16751ff882e10da8fec42f069d47ee2dd8734a187010486151f9a24a45028c6c64d08ea18848c651f78c4219d2346c5ab0d1a1ac28fac61f0ce947ce315845a90db33640c78be68f031e04436475b8eb6040a88ac047222947c61fb820c9fb3105c10f488b86aa05623bfc88b1fb11d6e3bf875aa3a30a5c0388878a3871714110518580e6217a88ac63508cd442e2e58220a14b18c434047c180de06aa082c2630f820412362c72b0d8a1ca244dc59f0b4a143244bc0df005122562e29094912716f4105489182061f04131488b9fba0a047e8487b8bd2170c8c44879862e199c13848718f1a002a431c5cb21292186336848c90bf198424647338c721cca42bd0ab23a11e4e0db879290ab126c8c2484b83e242923c2c3f10f09212602e9114908f01b444a4845892e470a2f7c0670bdd0e9e11483a683ff07b40ff421983de0862120c2290481091e1148246848b08a4122420183da0802101c1ed040507ee0f681fa83fb07b40fe445d887e117210dc1ef0435085e0f7821684c308ac1304477888211da131c22b04c511e622084789003127488547af90021eba3c4c8010f111f7642b87dc8fe7215c42a479990ae1e623b2c7f30ec91e063f987808ef31fcc3bc44dd909613723b0c84b0ec120564258814904b21e4412481b90f2206a3c3c8790f0d1f8644887e08f93225c3e4475d912e1d72410c89710411fb644d87ec86a721c41a9484390e2222a3a9c8930ea51b0e43d86c28bf7218c2fd484190c217ea41fc85f0bf516564248594903b210c2ca47ef908a16523f6c83f0b291f7642385948f9321042ca44dd903a13721e6c7ef07991d763f683cc86a71f741a942c38f920b0a005c75d00151d6e3ad800a8ea71d4c00547618ec2002a3b2c76500150c460328310a2ff01f48bf519b80d6466a447c499111d09d61198274a2cf08c48b342438c52090a2a7c44d0a9d4506035914081ef07cc07b4889850e222275cc4471d711fa620a87e8a207111c881429d888e0a72043c663010d05660fa8158859f08d41674271846609c2137c23304dd08260f88208841707c4105421183e2084212ec23104b9096e118825a84af08c412b425984620962136c23304d9118e223846288d3111c234448d889212321adc23706b514a6226852884ab08c412a422183e60882113c1f3044d087e0f9821e88c3111c230466980f643ba2acc6690ab1021603d8084818f08d4063511380ee444a86fc07f21bd1196223846488e31934220918d08e13af614b81331d7947be0cb8028a18704e40574301893a430a132c64f045644d413242fb85f60f4c18051898b36144244ac2ad026602ba443c49d23111d5e09991948bf3219c432889511261d5c443800b0bf21bca885c03d23111ef632687bd221645a28f6c155035547ae1ae8184a3d3213c2e847c78fe61f1a3dec22b0f7a09928f3c047098244628f2c68720fd1d563268754a18700f488b90c323110f4614083d0a26b44d433a51e38eb220428f0c5a50ac9477e1818102a3bb08cc335826ea1df08cc87751db8a6a4766427882b912e20aa8c4c43f0c4246228ebc29510b9475602e867522b647228e9d0b1083d471622091c4a3a31b1c2d581570a51116e21f845aa39f08ac13240c78d16031a407c64d101d024e0938092a39b01ec8a951cb8c9a11d28e4c02f038202528e3c119005147162a08476a387187c8b4515ba2b61de28e0d137012946ee0ec91baa2fb01f48be45058a0a16aa2acc44900fa1564246483b855e1a02004c0090205144e13f805d1075143e28785a10a2546fe31585330db9445613f911501311dee449877aa37b076c8ddc04301691fae44d87eb079946e60a681b70a5e00f40b751b7838214c42be51b3a36602428dac631012d46ce3bc87f3102e11ce2208472a1a70ffc1c74805887e070c402488d83b6010c058485d8466434a41dc65901321b04379885d0f8d20de0e680b4900b14bc01e857d106e20ec44a884b100a223422d85f10de520f63b186dc8f27053429781950afa1e4c3f9883c88cf111c23351ab8b4a16842ad478f900a225403591aa8be7224c3c745ef8be617bc13251918b4a156a04cc22b013145f63308449096a45f2889c3152225446e305860d0051194e8c888148623194c23a40c786220b9406382ce911f017c8cc485d8fe6223a405c89510ba17ea399c6a30e66446a139c23304e51d8e3b1880aa363224c44351afa34218628d6d137012146ae4089140a353007c07a40998cb2099204bc6870d45000604b80010131469e21f803308b546960e79108a3471e743d351a189be1a3a89bd1371009467e1028186a33b00cc896519b8456196c13240858cc602128ccc4410cae14fc23b5197862e444a8cac1dd055a02da1e8c36f222a0f428c9d0d51021464642587c4a31f183c358461d8c3a19d28c6c67523174494432512d887e18ac296845a8ac71124256912c8ac315842cf8562a31314bc22d51878c7e)) (q (ReplayFast.packedGroup 6 0x1c5438486d0a76300b40198d2e907314bc41c53afa3e646746af538d87aa0f7c948938d009e0e4a9d6c71b27571c5439c53a9a752126424a8dc4a753370424f8dce9a5300c40168d28871b013c1c644778a7a11da9d3c0dd14d14e9625d846088ef017c23b51398d0e44e29d1c1f503e206029d0c1f503e6154c0d3539f8c9619d29cdc05f050a4e6a9cec27f2737071404a539986da26c288dc1f503ee446a9cbc3d50b3a1c4c38c8738a7234e44121539580b606cc04753939b0a124c6c553918f721ddc000538fa71e014c0238d10a71f345c0228da0a71b07d40fb82590462180c0144dc38816108a698cd3109ce370a41cc53f107246621c4c38904ad4e2e06e8200a71316cc9585387a1a201249a853858342068c014538383da16cc3e4438d871a4d729c0c08902594dfe2e4819d04414df62e4819d04454dee2d9904aa6f316cc8259377a182174a9bac5b320964dce86085d4a6e31e2442c536f8b4a16842af536d84320b8e3d285d285bf0b8c1e182dea6d7422c84784132666086435280f90a2941762e391e10a29412e1f880d1040139568258e55092a41720a4c33902914da62028738a6cf14842b68538a6cb1a44989c5bf26254d462df9350a6c70eec19c9358a6c305e41ca535f87d24c529aec64104b94d6e2df90a6a6b3099c158432d8da614e2194c32d07b20ca29abc5c70332161c2af532f87fa4cba10dc18b01f2086a9aac74b0e754d4e0cf81e6a6a31014106534f8d224cf29a6c52502b14d2e20a8348a6930ee49a3c74d086942ee20a90baa68b010c05953438b1617aa9a0c75125554cfe1dc931ea67b0fe439d52bb8b760fe495d533b8e9e16ec2f5533980ee09b299bc85d0a1d4cd6355933388261d1a998c4e1019510c620a833b08614cbe0bc8208a65b18f412c5089882a4222995c5510a29463e304918e8d971b2c29450f381f243ca994c7eb0f960b72993c6e907211f6e3ed830ca64b16f496b529f876e4a7a991cfdf20524c8631e82568fb71eb43ed531f87ee10d298ec6410c7a1cf298dc337086d4c6638b92c4a62f0fe43a692a8a1130cec8445315857e0b82989c4050e754c3e3a585ea878f0fa498787f708420f241e382e106ee1f843e7530f8f9a1f7c9875311819a4342987c2e107960dda986c74b26171ba439c410b89c2042a984c76110814c1e2068744a60b16f42c5874b25894c0e1a0930187724b8a97fc74d07ea4b9496c52fd87ea1d3497252f981ce4be297dc6ab0e8d4be607080288217042c06552f7867e092415852f582b60dea979c63b08cd4bc6201874b0b761ce2977c74b25a54bb62de92c4a5d7199c13752e984f6400a973c63d04b54b1e2de92c6a5cb43442df82f30e754b8e3a680b8a5c3092496f872d05f14b7e1248390a54f0fd419992a6a5bb03a486852db81d2082296cc3b901714b5e28d9174a5ab1d442c592d38b764b12968c5bb255516062c085e8a59f01dc01452cd8d5642fa965c09d05754b262de8751258f162c962c5c30bd54b0e3a892c18b86146c2dd85eca57f0eb405c52bd822613c295dc7510e7542fe85f8746a5731d4421b52b781721c5c39c52b587f24aa2950c41925414ace2098745211a0862958c16103fd4abe1ee82f8a55b1f74450529981ba4a62955c5c10afe17aa954c33b254f105421b52a38b7a47c294cc45125464a6427645058a0a13a2952d29909d54a8e1f685b501ba05ac10152a1821e22521dac3b5253f0d0c05c529d821e0caa94dc66304dd4a6641287a0a52f190412b529581d2083a949c04f04a94a4631b8256a51f16f4867528d8b7a083a945c7870f55432e0e1852f007a432c22d52898c6e011412c518589724612943d26106da4432942c14f03a201240c25283807e4984866912ca50301240c381f1040e16aa84bc075212d472632d8262800b05441ad4001812a001400051378c6e1a02443c02f239244dc44351f38a6647ca93fc77710d649f63278674a22f193c88b527b805e127c91c42a9809e0aa28f5c62f23d549e62e49094a4ef449423946c98d920d6a8cfc049233d49d60278641071a096a939c04d08c549c601781bf10a949be321805308d149b60198094a4d716ac0a98528a4bb0c5492e4093805a016404952698aa612ac430526785420e2412d45518aa215342d55219a4320912932c0512145141641287ee85270a4c91a45038a061412154c2a90c6e0e1c12d526186da4982931c62f08b149863168244a4bf1984340525d826e0d2292dc245221b44341d25219a43205ba92cc14f0445495e32a8262a4ab04f41a7525385d21d7c2fe825b24a30df4187826c85d30ba41c282548cdb19b4138524f80b20c44898d1310121493603880b4a23f075488f524b807a0dac1225119899601141559118a493019c8e7481d905a2072923c64104b548ee01f849324760912900d201016549162cb855ea48706640ac524180de074c05a523f80e248d291ec63704b148ee87d886722d1203601f862f24720dac4068767048948e6297845aa46f47e43d852358cc609ca919c64304b548c61758258a45f06dc916d1c50a8220e641c8812a3c7053405e803523c548ae03781d3015d478e22091e3238948a60228254a44f193c912c8890c4643fa911c03d087e053443891b8a44301c414b80aea43f171c2ad521d80e612e4059521b8b96) (ReplayFast.packedGroup 6 0x3594310927b03d7435c8dc400783d607c40f98007045a08bc4c8893112be0fc410a9328800f1d8c6b280071a751d8e3b18d611ac635749e1864b24191d8e0038d351a7234bc9e1919d0d821d8a003c1bb00b2049c05e92231b8e37249e191b7000e02423a9c5a30b4e157c015938f1a3a342c6838d0d1a12349421f91b90a5e053405e80610a861e2c50d87528013002492f45ffa79601dc6a240098f26367c6968009001a01dc6a0877b024a049c2ff8d348ef709dc21787931b3e356c6b48d2d1bae002403f8dd10a8212646d380310376016c8d9400984ee10bc3c98d9f1ab635a46968da70062375c0dd805b0b46169c8778ddf0abe356400487710122123c24c88611ba100262a181bb00b609dc892877b0be6223c6e8866d06060c546a08009032935663c98d9f1a5a07c40928d591a82049c69a8d9385e603ca6adc1f50b46169c0f9807b0cd221742ad81ae9a8b04dc6ac4d2d851235da688c7931a2234b46d7911a9a5b34546d88d1e9a231e4c6d9842f04ee36b4176804f00960034015805310f2344492e8d0f0f2636cc13b8d451b3a01646968dd71b7a34d46e3849f038a02f40938091249e1dc46e8877b23be19b2696c05927860a2c6ad8d2d1b7236ec0e08801024e46b2688cdb304ee003443c8da0885f1e4c13b83d507be364c2178d110c7a36b4176804f04ae0e4c3898db3279636aa6d9cdb51a3e344c1408d149b5716a46c98d1104ee36b400685a3279d36766df828b1bb935166a5828b1a8934462178d930f2609dc2d485a3108e4f2c6ce8d151b62344468f4d9d9b2609dc3c9842f108e4f2c2d485a31b3a344488d4d9d9b2609dc3c9842f108e4f2c2d485a31b5e34466d284b50a19211e6ce8d111a2609e468a442f9b261e4c2178dab0e3e211a6d5c27707aa167431e82ed071247f439c484784ee16a42d18d9f27964f3c2d185a9223a367a2ffc1f103ee211a217c71f1b560bcc13b842f001a36b46c987930bfe367a6d5c277085e00346d68d930f2607c40fb80f50bfe1c7c6cf45ff80ee050a217cd930f2609dc1ea859d0bfe36ac6d682ed00960e2439c842f068e044c0a14dab8e3e09dc3c98d9f10f2364c6d0c5a30b524f2c28845ff8f2609dc2fe85ff0c6218f46cf82710e3a0cd46d04d9f9b6636dc68f4d939b8214646d5925f1b8204f413b8d9f0c7a36b4176804f1b261c7c389938c9b2709dc12b835d03ee07d488293b11b06362c6a98283051612846bc8d7f21de0e246cb8d930d8247cc3b1c763237d367e92f923524be09dc6cf4daba4be09dc0068dad1b55367e38f8d9e9a83352c1448d409ad335bc1448d68a4bf1e4c6874dc18f26343c13b925f0c7a36b4176804f04ae0d3c1d683d507be0e4c3898d7f0516362a6dacdb51b81497e13b8daba46a1c7c2628d9f9b4a36766cf828504fe36726cfcdab04f6367a91acd770512362a88dcdbd0512367a6d7c28b1b5d36ce88d8db304f6369a88dc283051236726e0cdbd050636aa6dbcd1304fa34426dac28b04fe36ca6d8c287051634426d7cd1f050a369a6d2c663214935660fb81f3062a048a4f0c1cd015d211e17980ec907318f417a82588f2709dc4238793247e35e23c9c7931afe09dc13c883893bf07d40fb89df13c200a26a1cd43050e0a046ce4d439b3e09f46d548478f2609dc6bf8d8b050e20e66bb8d431af91e4e13b85a30b4e211c0d881d903ba074c6d78d59046643bc9dc855f246a1e4c4308dc11ace36146c48d531b06365c03488388f2708cc9dc81d303ba07640fa81f7091e028c01484491ace36146a980691b0636242a087929ab336946ac4daf80da01c40398daf1ab309dc6be8d591a8635da6d7c5a30b52373c28a4da587aa16749d64847908e07d40f98d671b4701bc0d24d43808a36b2423c8471afa010c02382771b0e04fc05b84c70966350a6abc63124bd350e2d185a7031615746c28d431b1134ae3748396908f09dc1ea859d1aae35f442380af1a56368c3518335275a09dc88d82711ab235da6d1c1f503ee4f1a6d0c3d50b3a1a8c31c87389a5707d40fb86110c2600a2423c0731afa211c69592029ab335e413e8d8a9aaf09dc6d68d7c9a5734ac09f8d7c9aab1c6c39c4d439aa64f646c14d2ba78a062c13b85a30b4e02dc057848f098e1324259805700da01c42ae93a31aae355431e8dad04b20bd46958dc71ac237449ec8dd69a5708ac3278d431a5636dc6da91e31ab135562d385a3031615746aa8da11b464f646d2827d1bad368e6e8827d1b4536866d0827d1b8d35566b0827d1aa936b6176932c9aaf169c2d1818b0aba36c46d78dad1aae4f662a0852f036e2cb2933c64124cd4866316837324314f5e31b82a50d014f563d9888888eb125423a53d382764f4602080b2a79f21e428853cb862a01dc43c93caa79b01cc02393b9095a181423348918612195444853cb8b52168c336850aa793424421153c38942128c6e2466d80fe19b29d9c7d10ff5373e00d801d0cba4eca438c87102dd37066e093c3092612746e74dc19b82371c24b8dc4a7874f0c6e853c78c06181401453c58c76011c25f8466a7274e4c6c153c38922375a9e0c74d086d4efe30186a2a77b112428553bb89721a029dcc1f503ee111c0238028a76307d40fb8d29220a4ec26b8c0851ae14ede3718738a76b1b8c36853b38c620f7c2d386870c32))) (q (q (ReplayFast.packedGroup 6 0x452906c25102f60e52903c2b300e20aea8fec7d10f4147ce5c48d1319c147ae5b88d13193d477e8ab800d22a909c603d8270a39305d40be8028a37342c421251b7a12210928d9c40908162f528d6c67f247936f62c18dbca3530f741e98390822b0454014519f8236099c197519d962e339c0c78beea31b0d5c368518187220e4c0278258932f26544cb86188f331e643fe5167858a048468590e70cd20cba8a1c355005144561fd90a9216e0d5c30c4327864e445419551319f423cbc13e8f46a25b42dc90383e2a23b102c5f7511b809648f288bc409191d445603b8272a20b083c106804922a943e68588426a1ef0d5c1f150ef81fe086286bcba11a2634026e4cdc9072d433622593bc987330e46898b4e9bc301342344ddf80e209b26eec34b1ed5376e1a78f6a9bb342848e74dd78f3a344a6e9c34d1ed537460c581e29b9f012c9184dcb8746109a6e4c3dd05fd371e17d82ff058a0d326e2c249057537062e385109b7f03549c04dbd88f615826ddc41125990a3e147925282df00ec0b746538cb6194a2f9c49f0be5224603188909b7301749ce4db789324e6a01bc0372721221e24e88869b6b18bc91d4db3892646326d8c63f08c136be20892fa9b57187c9cf49318c5a24c223ac05f08e936a629293569b4f0fe49a44da5805e4e526d0c40325c9367e1f792b0800300b40004d9d8502445a6c9c3fb25bd3616251921086a708bc1a942c3845a0b0a26ec44309b90f460da83d09aeb0fc46ab4d2987fe34a250dc073143535ce01f92629ae301ac8e44d6f80fa4e826b6c49f233935ae01e91f29ad3100494a42e985420ba26b2c07d24d1352e20b88949a17172c6a54d078c7a342a1c1c3831a0d264631f89909ac716fc9b44d6185564a22261c4c32229218603f88609abf014c8b34d5b8826423c8458d5a9abb105c9be4d5b9aa2085c376818b0abd35662d885d49aaf16e49c54d55841e4e1c0784d5188261d126a7c3e9083d35362db904a9a2716e46894d4b883204841134d2386aa348a6a4c0e9265d351e42685d29a8b422c3a34d4184324a2c0954871817a00d44384d3d831e085a69dc111028534e62ea8eb1109a1a9484784f101f2086269bc5cb1a6b044484a4d338ba634be75687449a5b10349664d298dd21cda692c3f9082e4d22691c327065603049674d2187f60ec412492af25bd347e0948783211e086268ac07722a5344e06982009a2301c414b80b29a1b01141518dac9a17012c17a825c84eb09d41114d098062188c42a416f8a620dcc0b74205809208148d4919e9a0f05443644a4780ba484a50dc4b327a5277e87d91ea932301442344973807e18bc22d496980de053c0e681aa8ca74714329924892bf349c0938d3e92630dcc122488f8c764e92423cd831b1212446c2483d83ea07dc4bb897300511d8e317803f0ec520e601f862f224120160fa81f712ce25a4014477b803a450a3b1c459219a44822ffc5a9037e46043dc45f3838243da2d4c62f2495168e2d18a3502c6291a2d1c16b02ca28aa1f0c7b10be606521c4c66522c9085625492f2800f001c6be41eb88fe133a004c04b1071001e6c68793000e00240f588470e2a00240f58793108e1c6c2ce83d50e7107ae004827707aa16746d6804f042a35540f542158c620bb43748256801309dc2d485a30bfe369440280090ea60e22004c277100a0f8400486ed0e121bf410a8dad05da00349c6438987c209dc4028dd30f2610bc6d283891bb216a42ff859d0b46169c6a6848f00121d8c6948da90ef60a140dd8d711b7d2016331878b862e09ba3bdc0591a6e3784093913123311d8e3318dad001a09ca1f0c5a30d4a09dc6d285ff0b520f843a9c4b10a210f8613b85ff07c10e260f881f705e60e2409e84cf009a03d21f0c5a90b461a9428a438983e2364a10acda91bc20a143848dbe801309dc00486630bfe16a42d1885d04de0c5c28a40098f2610bc68e82771a26085468680091a1606dc1c48d15108e079413c8dad271e14bc58943899a1a342c68e81b70b46169c384855f1a4a150c0f08b1480131e4c10a8d0d1a2610bc68e827707c2168c1ed85a70ec6211c384855f1a4a19642a1800913be373c69086ab191a047c19740098f261c24692842f1a3a00ac0288d1700121d4a10ac79304ee08541c488470ec7013c6d64389885e1c240e783888ea71c549068d228713168c2d381f321d206a403e855a842b1e4c13b83d50b3a08541c493ad108d0e260298dac842b1e4c685842f1a3a09dc68b8009042a1c544238dad001a1bf468a8d1303ea07cc69281af0cb214f4402421580121e4c2178d1d1a1614bc01e8d230c5644b4404888103d61c2469286c10dad07ae3c9827707aa0f7c423839305da4a42004c793085e347413b848f0922355c68c40079b1a10bc3c9827703ea07cc00482390c7a36b4176804f001a00ac12b835d000e07ac9c78d1f1a3a342c310849d247214bc404878d21ca46e468681a5035e06c487c41eb9b160a0c6bc40079b1a002431e827705da095c1ae8d11071210bc6d68053009e00ac006804b04721e4c2d185a71ab617fc877855f0ea608540038d4b1a9234f46a78d47278607ac8ce42159ade35ac6a88d6d1aea35cc310927b0a5e1b0441e400780b2001c6eb8dc51a66357c6ed93c3024e06cc8d693ae800f001c2a18ddf1b96) (ReplayFast.packedGroup 6 0x35ec73c4aed85ce0f340928ec7068a4b943748f6706ba4f0c38e87050e363d7c7b48f610d82187c36c887d10fe449443393e31c022bb457e84a324c602246d553e3816e4f8c247805700e646647ad53c3871603ca57ed3c315f935ee6bd8b6101a631e21c5c38b1ac52bb65768089182150ae58b808918553b1e1d683cc9d2b38d476381271d294a5694a9428a4c71044a15515d856a19c435f4e2f8d221cda6bdc0d122b91d2629285aa879b0b9c71783cd07fa0494374834b191e43446bd80cd0822319c15f874907d250a493187f68e931d24679542b96425066a0c94289a8b35143fa532d8b9642ac996542987d21092717c74d1c5d347e06a8d1ea84f0a241225425885a3aca320c38f0c820e4aa11c6ed0ac94d262e59348a84301f40d5527b904220ac27585930a69498e3e6927b0eb938be1e686e91ac51f6e07f87db21dd2e761c8863d23011e8e2c984e8859f0b3c1f143cd85ce0f345b08b71173a1d2634d8dba879b0ffc37481ed0e92498ca1083f101a20afc71783510f461cf434882e10fa2335420483cc8f4716b43d18cd4a8431d24173926318e2507e1f5941d8812506e2129419a5d61fd2931c749192e0fac93187f71a9b103421247498e9a0b9c64783ff0dd21cdc39c86910b5a353463c80d305ce31f420886ab282e2f146928aed02c64fdc3cd87a121161dac3a4541781fe347a931c2e70f3a498a6a6c3f101a20afc6a691fd05c135162088d44a81301d40d24e2f87e20e441c9823902b638baa03c2bf05b549ee1a8927b05b538be71781faa7f71044355830ca787022460b486381f2218a6a6c3f11a9a435a975d08b1b5d3ad675a80949c5f47f416d4e2b850e400a70cce2b1c320a1c71752078f421f4416f51eb8822445684790ee9a474f0c7018f4105063dd232ec1e903be161c0d742e785ce0ec41fd93fb05ce47ac2df86e90e7a1a7c3508d9313d20d541eb8237058a0cc497583fb04920bdc0f892071a46197488a53fb87f647ac37493fb0b7e1cf434894070d225022a08cdaf191d481e07182f3240e00a2a04cd2d191d501e6dd8c96a80b1e1c09653fd9b423daa1c5c38b26a147ae5c491eb05ce0cc41fd82c504920bdc3749407076209246c9839506aa4ff28f5d40907d6445c8f553fd80920602974c51d1f552cae162833105f10b9e173940527fa2e24a0293fb05ce4ff41d992e928221fdc3ce8b2aa8234fec173940527fa0e6c1d9842725d32e4c67985b925d14ff61fd935107165052974cc2f16422e4c67b8cf30112058c06993f7085310a409652cf8b6e5042595c3eb165616dc86b42e7a80a0fec1ae92cf0b7e4d44868838b0e7a3d9c35082d105ce0bd4a008f271eb218b401f82470f6e220436c86e10d8214b47b4870b1ebd4b3e9fd92e927fa50141cd92cea73b01049ce53fd824a30bc5908b930112380467980d319ee39e40b193e300824ff476b52e9876650127eec85d0a293f460cd910a9c37386c7ee92e91c71386e70d828305123f42a02d3fb280a501c9af940907f61ba4a0a92cfa59e109a595c3eb21ae07fc6898163165550562df90d105e61cf29afd35f19a9504e2db83eb2823058c0ff540f84fa3d02a06c26b065d502e3578273064950269fd8cd4a80f4fec972d2e519a90e061ee838105f150169fd94051ead423660b908d1769501666a92e526bd500e17a8210a7f70eb49fd4e1b9c3609f4714540188d249bc02682f6a5d70fec12892eaa75b0fec12893aca7ff105c21a47498dd234a434886b90ce21d2439153fd803206029fdc74d25c60fec21a83d707f61ba469482ed07214fe61798736a7ef034c0fe47538ea614522d0c5a127eb038c06553f3a2c6442a372c5230dea1b948c65239882648e499948778d2221da9f8c5870ac14fbe2498e48a7db114482453eb844601d484a53e987f605f40758208a7cf02bc9f1804304114f9679f8eb306123d929f1c041015d4f868b1821ea7bf165c2cd8514a7bb11ec2e3850aa7b70104058538ba71638c29ecc00f02454f4e8bd806f015d4f3e29485aa90e314c443853cb881e42329e3d3c7050a09fc79253c79bfe09e46fe53c3a7860a0413f8e0ca7873d2c1458dfea77b161c9c653b9a01238c41428fd6a7630a1c79253af8e1a0ada9d6c04105ed1d263768748a74b01ec43c53a380ea441a9d0c07104e54e7600b80eea737123c33a508d8d5643bc8469332a72b14b481953918d221afa99cc57903954bae07582f6a3bb477497590df04da4ce403d905ca71f226c2ae538da3ba437c136807b0ac14e2e713827d1cc94da67aa8ddf1c2d4d7e58b83a318554bee97d8424a5cb4d6c97247db8d561f6a9abc3eb07d22d829a4c3d706aa4cb68b19094a6531a4469651eb884a1fd43fb908b0f3a36bc8f552e5a5ca4bee1f58b88a5cb103421292cf8fee1e748f9cb8907d647ca958c5c710c14abe39581db22e10b3616691a0a52b4ecc9af528ba372344a944c0d11cf149ee11c8390a4d3319c6a68ce4a4c7313c92fcd4d194549761f58d1283af075c111525388f6143a925c19f0906158291dc45109d9348e1eb83dd1a4548e6846821683cb16340f25143846e450a879d33321e6086291ac19d1a1548c616483e2a3df066c8f7522380da02ca909cb4501fe2dc28b1c11d22c5471e08f91c6a42307d41aa90a8823716140f341158236)) (q (ReplayFast.packedGroup 6 0x4c84617834f18e208ec9b29322a6430f1c05d83f726424a5c79e823b18cd4c861e38c2a85cf0f1c05d812503f64c841a78c7105ce08eca19532198ce0f1c0fd80bb04760fe479e9297a52e4c8439b4e2f8da638ba1e3c277078d0dde1f38376a85f03e46e043c7a88207eca2f83c727fa02ec658812503f607c42df84051ac64c4c37386e3081a510c5f783e7073e319c212909313d227943fa87f70ff603e407e80fb1d8e423c3e688210f0e1dac10b942f0c0f181c351542f93ca278c4f389e903f64c4c3488d630dc61b9c092861919c21a2406a942f1b821afc27682df0062339c25081911d690f1e0fd945f28823dac05d8cb11ac64c4c19886d30d2243449a880cd02b60f1c6335443883242dca2147438b8e356a32cc3e707d2316a32ac6550cb21d0aa33c2f30695517ea2081fb083a0494a2f8f6aa8cb1bd4291855a9fa3458c7e88028a8c70afc1f6875ca8c30fdc8ff545b898e2232a20d45b28823352a2fcda1069551060fd914f080a1f5ca2f4dc18b8e51046e0545f991e2fbc3ed82bf18cd51761e58bef0fb6323aa2dc1fb059e3352a2ad351270e06129dbc5830a390b3e9898d63080a07c420b90d126a210dc1c18337067a0b3a87cc39f21f2367a975c403276d4a2e20183e2a23b0fbc88e940ea19303fc69f4c398042006c0914c21a192367a5dacc9f081e300a1b0c6cf0a4a0d6a0fdd2eb06c207ec6178225176a104c94541fb844a2ed40fd80bb18422d3c1f782c50666105461c90f30f354baea2a92eb0176506c5be8be31976104c1f5842501761fdc3ce8d13198d506e66a83e728b61e743fb941aa8b72e24a2cd40f19c946262cb91888da312cc05845278a4e1b42681cd0301a62e8aa0dcd4d19a94bae1128360a1e7423c84590f2a11b04842784c178a3a14321b0c36125d6305c208908ca5d70d840fd80bb25d62df45b88b45082243bc84787f528362e4ca28c3e708494bae1b080bb25d62f8ca288c82a8af0fac2125451881e43bc3d3879d0176331c68983c30fb54bae0fd836107de5144a2a92eb192d5156a0d81faa8a30fbc208941b28a251548dbd1b721dd5156a0d841128a20fbc21287f70f3a503c603545197f243bc3d3879d281e33daa0dc33d076e4b8a86bc3ef281e435a945cb4f07d602ec61084250fee1e74a078c3ca4d30fac945436186c2323a6a2c3e71a8a10921b0c36128a649a298dc79d281d2e860b28ba096c30594776436196c202ec5c98cbb19ee0d84a0752eb9a9a1fdc3ce940f194549a605d925f16fa0faca0d525f88220f9ca0d520b873e474c6cf51f3846208cc1594b6196c230aa88ec16b23e5010602080ee96c307ec19e841707ea452a0fdcc67171207ec5b08cd507e2447421287f70f3a49a263ed08f211650d499980f918f947f60798e8c9aaf05ac7364c7d8d4a0cba0fdc74d03f530460798e7883f707ec1fc87d718552d8611281fa8faf105498d41fb8fae07ec5e293cb189d07ee3eb81fb168a2d845b841fb8fae02ec0fd8be319062d8615f87db881e1f6a0fdc1fb191d1f5e6088c4f0fae31c420480bb18b62d841f784250fee1e74a078c7c98231f5c05d8c1116fa32ec64183f1283930463eb83ed18222dc4a0e8b9298230fb40fd8c97081a10943fb879d24bd07ee06882bf082207ea1b0d2eb0f3507ee0fd889d1b5d0b6e1b5836124160b6a3e8c3ed0fa12cbe0b0816b165d218e98a91fd1aad1f5e3eb945118211f5e3eb9451169d1f5e20b80bb01a251446108c17057e104435581fb0fae218aa29c411191d51461db945090c7218c18654518e9a0fe49ff41fb87e207b43ce87cd0eba07ec1b182daa89f19fc15c544b857e323a3e8c79b0f421fac3e8944aa89b097c185544b87960d7c16d54478c6e096aa19ce9922da3f7aa13d1a32869503e1f785b702d607fa879c41321e54f8e3ce81fea467014c919530b99620e8458b52fb99620e7466a51f3a1920dda68fc2fd05f2012c92346db8042004c07745f9a81e3dd21a2c3ff261502ee1a2822501750b9e63880d1172502ee05d90d105ce44748f9879d25f50b9ea258cd481770b9ca2594470dd20ffc2df873d0d224f8c9c38277019a1b6c09280f10176335488e8c6713ce2c5c6728bef19c250a468f87f50fee1fec85f80fd211e422c3e688210ed61aa469e82171aa20b7c27686bf031a114c01f84510bf219d29f1d44b0db60b9c09294470b7e0ffc1ae86e91ac61cf4004834f28663c9c7b3871b0e3a1c143168f611ebe3da436086d910fa2214892876727c638040189426a8970d14a22c4150dc14d1e58b8ce528562e24972c1631bc91b861ff83ad268d1b6ea2292e48be31b842f886daa89314743528dc0a88f049417380f2a88b0d14764c4151b4d3a6e74d8e3b024e3b22a21c1211a16172c8558ec70d461a2428888572883145423d851ca87f1a2428a543d801a0602a1dc393009e0e42a1cc017001a03c2126c24d0d4550de2098216a86b104c10c46418c8201141c75433a6be0d3c7ab52fb8fee4bea7eecfdd065d50c61408e30a85f0354096542d8c6e18cc1ca538f8b8e4e3aa05c6a5278703e41945337a66e0ca2931c2cb266119061c7864104b13b1e35686af0c3135ee0908d0b15db2bb403d832495fb0124025839495db502c19543cd9c1a37fc13e8dfc868b0f341d88ec705ce04941a28aed21a2) (ReplayFast.packedGroup 6 0x50f67fb82852079418e00c943c9ca306c405b8e51038a127c8194e519c8e38fc24881bd1ca215646fd4f21892a06e483185591e4141de83b852d20ad524e1f994410869524689e85f0a91f4ddc0fe4ff19fe212447f7548d87a60f3c33e84f309fa13e47ee548b87f21cdaa44c5af26ce521e8ec85d0a90b1d2c6b154838e9e1ce2a40d1a3042d4ae61fc92b88bd3145c2f4547f87361c9a99ec74d267951f6374944aa8f71aec3b58852a8f316cc2d78a4ca29b0afc8a68daea82b0fbc0ff53f7882234ca9c4c4032829498e2dc93f6a33f10648cf51678832459a684c2891a1136de0188db68d73100c35c4931807624c2356c3ef2711149e08c926286b30d6429342cd8d5a0b32a3bc0311e5d1ef603587bc9a73104c69c52e187f64b828f1c06523c551d6a3a8ceb0aee2c62a3ac57b0aea2c72800c3eb20013abe75785d295ab2b542bd857718652b5656c857515a951ce1f88200a8e351b45068569141551be2c68587091951b62b78575144151ae6ba8c5ca003474c1004fd382e63f4a71ace3504f64002877c0ff21dd51a62058d3c9c4b171c2ae459f8b3e38929a3c07d091946be00b800d01d90d5e11b83dd06ae46ba431d34710c5517e5338577145d30de2d885af186d30d6a2f8c330ad230d2a2fc5750ade30ea6e4cdc908c551761f58f44a8b317f4246545387e207faa25c3ff0e79510e8b688a09a5f34bc2ea544187ae0f3c1c85191a3221452a19c40d1e8950ae2eb8591084d506e00f801101e1505e2738e7ea08f08c482354098b7e1cf29fcc58d09a94f662068eb0a28b0fcc8a24e019c023d841418f3e947711f4337486390c628ea9e7c2f526c14e768e4820ca6cb0fac1005047846a0be2721d0471c86124c725504789361284823534f8b6216bc677534b8b6216bc64d53478af615d451f45139ece3d5c70085131e7d4c8e02f8db2a28728e42bb8a9a82b30ff48e4914302b13f4e2928fd2a61716c42d78a9ea5f716fc88252f5a5ea2c742b88cf4a5eb15dc2b48b1ea55f16cc94dc5b10b5e2e626e4c0531b910e061fd8380a52716c42d78a10a48728b42bb8a5ea4370d541ab93cea00f0ff48a18393072208c48e4500383163872335d00314a109d633591cd04e90ac611882b0a00729046ba8a5c9fcb034c5994fd5977a35d459d4fd386aa490a2fcc5f91e51003e007800d02450ac611982b09c7b1e746ba4d319a62363271ccfad0c9a3e426f0c63b1bc1388603980450165387617182169c33388471c8e1d04fa0a2470c4e399c420a2c1408e189c3b38741418fd29c43388471c8279050a386271cd00704f638f2710cfe51faa09fc7104e3382f605cc8b14dc987f601340288dc89c5338cc7ff9003051638a2719d21b1c720a04719521b850609fc8095213891a18242945207833a16142ae51eb84f23c9a8b6c7f30ba9445620587a58baa1e9410c50ef881e4db20acc211005216640ac4e2f88164db2712c5a50a292a763f985d690c715dc54e414b867e029c0a0850102951f86088937e8f97006400681868edb35d485894288293029c0a4437b81ba1a6c9038d748687037434d8862840732c410183f7068607ec3b6837b15291db610183f7068645b495494530f9602e41cd876d18551f2e1fb9115255230ac64786ab0eda38bc6338ce104760fb434d82dd0f961f54185931321a209fc14081391c4a46d471047cf8c721a8a3b6ce2f18ce338411d83ed0d360b743e787e11ac64d4436992f486f703a41a0820921ba0f6417b82fd009e4b9a101ccb11712080c96c8b17040605840c18ed684072e248b6833b191e0d0c8b6834106760dec61583f9252e319c1f7945304760afc1dc8fe919ca16dc10180dd19c10dee8778b891856323c63383ef04760afc58b837b0d220b743e9876d28b1001e2ce934f000d3086242856486f70fe40b083ef0e6e4cf436985ad18420dea8b6c1fb15290d0e1db83429a6b172c20b8d34868702e40fd83431529447611d8cbaa22b45b49498208a1df4c2c61545ff806617fa3bdcc390ef6186286bc06d27b202c2861c07b21d919e633c87289d2714742874e718fa25022717d44b18cd376e97d8c2a9a8303ac0bb8208976b39e470081271d652cbe923825b0c7a1cda55bc045015d1f4600f801902451dee3bd802302451b36283850109991ae635086e70e6d10a60aa82db8d9a0d6a08fc11f0651080e0f687d105b6080a0fdc1fb26450b9e209941683f70b9c9fe81fb28350f1e6d0946086f3105c90d41fb83f60de496c83c728560f1c17383f501760494700945500324f9a1bcc2e71b4207ee0fd92d90176060c55b8ed683f70b9c19983f503f60f1c59783b91a4a10a4a2e8b8907de435c6ed879b0f421e7c3ea876b0fc21ae4142827f05160de464746b99bb62ed486186b90da64fe473846b982b607ec1f790d721861e7c36987e10e6e0dd417982ed04f64abc94d8e928853350486b8bb508510de6355841106160f2c1bc8e2f0d712ed686b80d30f362ed464f91151805376e86b816b1bb535065b88b45242610446a050c3a1ae44746edc79b194647ac6034ba1882243ba597c0bb03062adc9a38125165e39b467080d317112cbe9ce90c2956f2e845978ab6974305845d042e785ce0f1c092841d1bb50b9e1739323817632c2990c23b1e7930be9a5843485cf0f1c05d812505ce)))) (q (q (q (ReplayFast.packedGroup 6 0x116631384588a8339847cf453f8a7e3c0c2a18f9a8a7f150429f8f0e9d233a4476d852d1dd13a46298852f1f1139a60a6912a9cc33e8424b8f8e9ca33d841438f569c8f407c14390109c4300fc22d4c338b7630ca4f0c06f13c136ce259813f1c41116601c845880cb01946d94e378a4220749b34e31837a48b2713c865224a11d632684749c3f017c01781bf01291e3e3c78d6a9bf71c5c21a4de3827e02da67ec05b037231e23aac755108932f68e091a688b3139c22c4c79894249b2639d18b10fd315637b855a98670fe4a414c3180e2011414880b2985b177c2a8487f8c42124c8b4420987ee0822437c52d0c561b7241dc53f0cae1bca41bc3cd05120a0c79247e78d563ac23f2c40b1e891ede1ff85bb26191cd62e284170445197e3179128848f00ec31682468ca709e432945ef80de010c41b42418e021edc12085ef053e3d522f7c7010e0e20ec12087b70bde197c14c900d093e38c232fc7b70e0220ec12087070bde1cd470b45f5a1f649822f7d00b0532406a1d2c7b324c10906380883b1f1a1c0438386fd04821edc41d85ef091e12441d285591f390e9638087070dfa09043db883b0bde127c2fa83a50556385a2fac7010e0e1bf412087b7107617bc24f8e69055e40b21d2c7010e0e1bf412087b7107617bc296849f04ee17d41b683a51bf60abc78945f58e021edc71382af1fbd17be13b848f0cbe415483c85ef1cc200cc7908735250e4f5c7fb45ef855e409a1d2c1bd074a1f942fa909f0bdd17d63f387e510fe427c2fa483b891e0a723dbc48f040a197c34047b5a77209fc13c8e268e6b127c813467d80da02c2152c2a50cf91a760dd85410af919f6175911a8bef132441d437b8cb644fa120c7010e123df2102c7090e0218d410285f70e6a090481b84912065090637e861b0cf618dc31a867d29160dec616869d0e6a1c0438482050bee3fc43da813f069e3944168824109221eda120d05906da443412047b5a09e124482f47358bee0dec31a86370cf61bf438085590e6a413c797803f0f6a3c7483881bd250d1ed6380870920761cd634e8c2d291619f409f834d0e6a0d3a34ec37b0c6a18c431b87090dfa1c0434e87e721f61ed48208ffd20ae31e483e47b58cfa30b438086fd0e12186c31b8635040a0dec2fb869d0fce43ec43787b5203521be7f8901b092200fc81b926120c91a7634e85f706f6081431a86370e121bf43808ff11f1a124481b87b7986641923dacfdf007e090c1228e991436525234ec67b0ab217dc1bd86370e121bf43808f13202a3f7c81681bd06da0e922fac6dd0bea49222fbc7010e0e1bf4384861b0cf618dc31886350cfa0814616905518aa1ed443787b7110217dc34e813f1f3d1a7638087070c6e18c433e948b185a081437e87090c3619ec31a905518aa1ed443787b7110230c42fbd023204a40547ed836d203a17c436c84510bee1a7416882d91d2e04ec98991ae98ab1c0438386fd0e1218dc31a837b20aa31546394c79807e4982639cfdb007e4054930902498ab30b41bd86310c6e1c1c62a813f02723cbc83382431d413156380867d291630c635c834e985b18d43838701185a415438087070e1219ec3188205185a40f41bd86370dfa31cc61890691ca63cbca3b849520b6156462a8f1898e73fcc72d90750062125483085591e3e31560dc928698631c043838709040a30b481e837b291619f431b861b0dfa30c472e8e1f06da00fc1228e370f6a1edc43788810be21b6422885f70d3a0b4416c92551bc530c638087070e1219ec1028c2d207a0dec31b86fd00663fdc790928720f130b61bd82050c6a18dc38486fd0e0230b46188e691c4e38fc619c03f0a5a0db4a48926098631c0437e87090c6e18d4102837b1c8e30b624f8fef20b240cc0e28031250d303e89e8244900f3ca47a0827b1c051cd6162867d0c6218dc50d84fb291a0bfa36bc03f048d0dee102948b0cfa18d431886370cf61c2437e87070e024c4c69486b90e6a16ec1bd86d7100e303c616839d1fc130b65be8cc701ba114434d8e9f209a495480c4c0f8aea41dc83590271fee50f416c92550a3a04fc6f14807900e2de466180dd0d363aa483792552051201e1ce823b1fd11b5e36b8c59073a3df236bc6d718f2315c2ba839d20791b5e22886d7073a316c2ba90548daf1144819437b86f6314c6368c7118d615d4228905320620db47f5437b8dae32dc6778b8f04760dea36bc6d70d3632d4679823b0aea3fda36bc6d708a232d4679823b0aea3fca36bd0511fda15d488e4205a91619f431886370cf61bf438086d7185a4c4c69486b90e6e2e2c6598ceb18d233a40b5823b01ba1a6c77782051d211b5e33e86350c6219ec37e87070e021b5c35c8c33181e526461846d78e021c1c37e87090cf618dc318863518aa186c1ce86d7100e32f411d86b90e6a16ec63948078e021c1c37e87090c3619ec31b86310c6a315436b87350b7633f236bc39d0b9a40f4821903320823fa480a9395007e08ec22d8807101221bc44086d70bee1a7427394951d3a04f428e4fe1847632f67f38fe10a5a3f8a62acd290d7232fc62a8cbd29331a6c83b5497a37242129cad3952085510ea219306a91718c437e8701291538b613c8e2ca7a317547568d50a0ef41dc83e53458f964d128d7d1af27a144a6894845ca92b3cbc838836d2075) (ReplayFast.packedGroup 6 0x34c2bb886e8a13043c42344ff881650a2226c611277d10ce7c094171f4510bea3d85d6863b104c7574147885e1eb40a387191f55051e0a3842f1fdd05260ad80cd03f9051e2178fab0c22182c18e85c313d21eb42cb8433089a3c843588509085e28442b386a509fe0cd40a380cd0ba60524427815b0f3a07f448c4149866a051c20189e9089a3c842b3874d0e321c3c38e873d0ba60bd44268f2f072a422c7288683029216344bb4683a6661a0a27fc611063a170c4f487ad0b2e10cc2268f210a1210bc2b38603002a008c35180f50286174ca3e884f0f3a261448c89d1281e1ab405488f2889b1844301840525ba1a8c39e870f0e7510ce18e85970b8627a421787ad00463ff42028d551f561c3c9c48f5c863b182c30886b1085e1124225850d1a2e0c740898d7d215616ec7fe89e8885f182c30886b10f5a180c224801d002a111c27f84330bca145c2ef90ab07aa35f49cb873b085e025c198844c907b058c931444da72620f2219c9e9086613fc68b8ffc8867184430584ff0d621eb4352851b13d2089421985671fda175c426844908963ac49b5840d129d10ce30586110d620cec20a87ad09fe089428c851b1b4e1124013801d089a0fe42c7874d08661c2c72e4dd79bae213a1a1c3f106852856224844b26d624f2508c4490896172c090850c8f5b1a94308860b0d62089432f89e9201622843d687f31ab2197c4f48449089a255c20982170316389450a8a11114b16bc452500ba666252a7fec6110c161ac411286a51e423ac42ea83bf0826213c45588fd1bae255a7a0c5b31e813fc6a3490911b853fbe22484471f023e3c2498fa09fdb16b479081f121553fae2d98fe787d61f927f1d377281d390624d8e409fc3209442942e38ae20b8ca344e3d9c7a213a4dcd0c1259d26164dc89851aea24427ccc23b120a1ab44684f8992161ab44cc4f418ba243043564f218b6616c44944eef804e51521c5d3130c22180c3518da125b24c4c30886030d46368401380b907165152756c6e90e9a358a68ed2dd1a39397e2e58d169cbb06942b24e598d464cf2729c58d1e41393e20694289c9b009c00a81869c97468ca074e498dd24602721c4170dc1347635193129a371ba41ff83929a3317249034d1783e216fc8554c1da16207fa514c3b104920e52513d0c10bad25764658935031e23f24a2ce1704f63d52467c18b0dda158245ecfb51f1a14bc7764807a78e201a452c5690ba521be0b1948e8d6b3ab42e7465f80061ad450285c30cbe1a162de930e8cbf1ad400189250d0a22f42e180150046034c0778d270cbd1ad62dd85e88d0b170c308860b0892112c28d850d1dde210a341c95711fa25744a2894f119e16d487c452b8b76112c22681f30a55197e2dd90aa8bbb105c93c45418756451223cc5c5087b16f42f540038a8211e400185dd0cbe112421e849d1f25197e2238491092e3e122eec60b0c06111c2fb85dd09223d622eec4491eb514ae2e285aa8933165c106447988f23eb40018499055e3d7a23cc4dd088e11e226ec4491f2112662248f91091e182c3018681088e3eb423cc4931f05000e60e80030932347221ec449088e3dfa120c03f0cbd000e60e800310de17742248491093a393437e8c0f144d000e2ee80030a7a289c60e40039a2e397468c8a2110de14ac22885dd145216bc45284470892390c72c862b1c96346c21e82410876397c42688530cae1b043f6876b00061a1434186b48007202c420881109ba000c23c4d199a2e111c2248e431cb2112422685c70482156a68bc44910de1244727886f0a5a2772513d46d145215ac5134c0f8892113490f486f888e38122eec86f1a32124424c8447181e345c2ee4d1990de303c2248e491a321772724c86f1a3b111c224849f1efd307622484471f063e4424a8e0a90df21bc60e85dd8bba4b4a60ece530892111c824849520b521be224844727523472423c4192129210e2e190cc8f87170c2d545e18892111c2f08ea9108d17863e1844b089a17742a085db0bc216aa2a0c449055615022eec44b089a17742f185aa8f8730742248f9d09223aa47da42ab891e182c30184490f86210c7ce86810e1a09dc12087190e363e647cd8f911ede1b0424f8e0705563cb41b6886e90871f0c247860b0c06125424888431f6a385c389871f1f9a1a047be827705560a7c79e8f55007e466c850926090871f0c2488495091e182c30182410e1a1c6438d8e0b1f623ecc7b986570d0209dc155829f1e623d2401f806b1bb249823e1c48f0c16180c22484471f1a3dfc340870d04ee090438c8f891f163e0c36086570932381414f8f4300d61f0c8e7483b82c63b823e1c7c3108620ea607cc0f0892111c7244f2989424fba724ce4109223922607c49f181d1d76116822f0eb93aa67548d871e3e3eaa78cc5191e313c9606992a49e4311242238d838cfe02b42694c1d9e42307422385dd0bc6360c8554f21888e3e0278fc5e10bb642aa78cc4490896172c78c479f8f3e20b429b4f1982221432789c40d08453bbe08986b09d5317946cd85d90bbe42aa60ec4471f19303e22484470932411222ec53308b9181e2fe860690df18b401f8c0f10dd2d2e0b2816116952d1e60e8b4702c62b42750c07123753a7e093808e9d3b016c01881b9050a025274bc2b112e139862998d6b06de4362313c5c50bd5)) (q (ReplayFast.packedGroup 6 0x24623bdc02713d2000c2b385d710b21ffc011840d2852262a1edc3db12951ad61ed894b0046103401389e90006159c24785d7109a423c10c80f9028e1124749465f925e15a449a43db87b6397c7908023081a517448c460b858a1422223c82d1045008e01189ca803b00741edc9e9004f3aa432f401d803a009c1ed88cb0aee24ba1edceef004e159c22383db07fa16fc68b873d0d22163c2ea85af11e615c42e38a208b1f2134429885921161dac3ff93070d7e109c376867128fd111e3748eee87b7009c01188e50aee27e2013c0270046007448f8d170bae213484785c70b96163a1c5c5af2179009e2068027071650a454e87fc8717007448288d11a2e0e2c206908f0b8e172c4c98d3d1279009e206801d004e0f6c2eb884f10a62164410876b0ffe10941f389190b7e237c21383a312de0b142248331136651f412490af0d2203344eb86bf09da3d6c6da8f2687b700744858d170bae213484585cb0c160f6a013c40d25261aac757401d804600740fc80270f5a22e2013c1f9004e00540c084470ef6159c35a88f31d2215a445e86fb181e23da35ac5b30baa213c3ce86b48ef70fac2d985e08d6b0fac96789dc8c2b043c20c8611858a0cd4195452b87ce14aa2ffd08f2116420c46793068b1f008c472894f1c5627fa295c39f0845142620c929c88971ad46d7401d803a009ca2a85bf25ba17fa155c5c90a11007629589e90556007424780030b1e159c79085d3109a422c0a38449089636bc48585c702261452155c1f9003a008c2248027002a111c0c0861111ca27e40b18edb1dba124c1558ee28c230fac295801d000627a42d985670bc3103485e452b8bc20076013801d0c2227a432f85890afe23a4506852b12a2069c0c78d671e3e3c42308c0230c2227b478c8023129e104c47281470892112c28c93dd0a1e27fc94980f90ae24db2308c4490896184430a88e912a228142d88d5905c6213450685c726d5185622481470a32143c08980f925261754426908f211650d41ed46118b9607cc78c88e91a2e42ac49285ad07d6257450589b90ba517fe30886030d4651f20ebc3eb1e2503c614285fe804703c401183412602075a278c0f927c90f6e6d7894083af13c41ed89e903ae1754426908b004603c40a386151b5e4af44a0461589e20f6c4f485d5109a422c30a8daf0c15185627883db13d234e4078460ba11e112422588d508264dac69e85c7135113c601180f107b627a42d685b30b6235a449443278a8e3d6a0ebcd3500470f6c4f48327117e16c401180f1028e1754426908b1b5e4234459412383ae4ffa011c3db13d20c9c45f85b1115603c400e802309e234e409144f187b627a419388bf0b6203c40a384f11166103c3f3438b909a175a193c32707b627a445788ed07163c842ea884f0f3a051c308860b0c06112430a877b27be1d3499e83450d2236ec4234327864e03c2476c8af11da0f6c4f4898313321aac4d28d59109e1e741c5890b24c6058c4d3499993060f6c4f485cb1fda3ac420889a513e20e2c485498381e2051c84648ed87b627a4078814711da3564426908b1b5e423446a48fd8e9a0f1a457cd2501e222bc193c3330e9a0c9a457c3db13d20e2c0a386110c16180c22486150ef623f448585b30baa1d34426884f27be269c845879d068a503c45748fd87160f6c4f493cb11fa24462d988a687171d341c549018d2216fc99e48c3811204aa457cdaf1331229e20887e68bb73d4c7e383091d85113607482f6864f03c41fa81470c16105416287d7064d03c61ed89e91c9a3c8472688af07b627a407885db114e0fe43018027002a3964426884f21161e74226825d02fe24446d789830e9a1f5c497890102ca3e64778444d889a3942457c3db13d203c472685db114e16cc72c884f0f3a285445783f1259e230a50ac3db13d203c472685db114e16cc72c884f0f3a2134847904b142a171c2e589931c5624f26fdc15b03fd28561ed89e90b663964427879d209621346fd81470892112c50a81210a2939661ed89858baa27a2453c8d111964dd4453497787e24b3a4aec567000625da2edcd3507b627a47268f2126e6176a356c84f0ba9176e30886030d460f6c4f48e4d1e4203c42ed84130baa2134847908b286a085c07c895d0d5a2614728c74d1a5125766a886ed0316051c224905d12b91ab6356940f11e5393630886030b7e3962715c4131a7930be9c5827b0512403a4a2c9451e7928468f683e28eff1dfc50882791c5519767438f3705b23efa078c3b901e219741fc874d108730bc05c40f19086197400a802301e24342421c8430cba0f6c4f481470c22182c3018449089618547298d251e421dec28a85c728e21744426884f21161e746d789839166260c825890a9c9310448a64e3587f2452a6fdc5d5109a213c845879d26f636bc4c14957a1e643c2421c3f92175197632e874d076919764219301027a04fc3018027003a0fe486883b91b4e34941eb865d1c923932421c843089a3e8a421c691028e11248a8933c8bb7255c47e8d7512790f6e0a384490896197c1ed85db0bca142a1edc1470cbe112422583db0bbe483a1edc147108630cc1fc865f0bb242ac1ed8dfa9baf38d47974a119ffe09f480949f19d6217541df8dd692ef282c2bb88e890df061410848479f1223523d6cf21123e27c44fc88e50d07) (ReplayFast.packedGroup 6 0x10544cd44f189e21e7446b490da81e288a46bc02513621d3496c89d9281e515448a44f18a96101c119889d0f4e086420387470d4a13c22a5c235046e0fe42a548c7802600940ec817e9093043c192483b846a08dc1fa854b9afa0f8a1edc1f3082e352a0d6c1ad07b620ec2a583bb106f231c46b454b835a0f6c41d86050466004c11882b70cfe119c41b8e911242152c7bc85331ed9152e0d3823306d6235c48689c3136e07a40ef85b70b0e062c4de85210ba22134418854b127a212424a8f4292433ce42998f2a907708cc1188921100e08c411983cd0e3e20ec79c85311e6120ee119883b1ea209ec709492192d605ac47f483b846608c41b9853112d60f3438f8f4904f6382a1edc23304623b54490896d046208cc76a89211bca3b4c0188ee9250e3b641dd88da835b08cc3b18ed50ec625441ed823304623b4c6f28ee90062017441d839b035a498415b87b10e0e427c04c8eea9077069c41d857713c920ee3b18ed912b23b821edc763034e08c44be896b11fe15dc41d83db12b31c747764951846224841198ed492433b4c13d8de4918f05ac46348e782c224aa41bc2311c0a37948b78e130a6626ea1e6c837079a3d2c13d8f32918308c47b58f571e4e1c349cc8f66917744048c842b1814e0ac20d3c1a7116b1d2c960476382c6059448641a7a5de1814009858908ce00942c58185003608c405894550db6069c47389511176248476d8e6d1bca3b4c06980d101121d8a0d3d2ef0b160094a2a85890026006c05881a70c1a15fc246860508ce061411888b511ae231c0b588c0916b08c445a81651183230476e84951db523066f68deb1bce124c6f8871f0e2637a41b68df4916b22d4486808b25c9069e97780250afe004c2c581850b121d2c2dd801b046223bc4dd8a07034e256450889f5073e4b5c05888c1011645bc38b8e02834f2874477801b004a16ec109818f034e4b5c50388ef0026006c05888c1011637da72fc08b26710e761ce89c69cbb1d2c9684e598b86145c2f34e5387de482a726c013004a08dc1188181071d38ce1b5888903864432710c237046a07c420283e2983b30747ab4db3846608c473a8e7704f239ea6a5c3f9216d345e7b18c3d85b23c9a61dcd7705b2363260ec233046247ac79f4c0f92ca034447f4b4b8b361a3a590cb211bf23c540df8ed096432c846f781b91de52c860da81b31c752b7600b800d01dd284620b85c527d61cd46a581f307f24aec95c80c714212b669e4821685230a449d04a2189d628562c98536941b10243b64a0b881646da502c5b10fc927fe0c785711c3927e6088910a93e31064087821e93db4e3c287818b0d4a48e24f4c4511f19277e3a5932493bb170498749d7852a4772095d371025527462b885d293530fdc2de928d135208324e5c5250342157a4e0c01f0032247a4dcc0cd215d26ce3e08011223d26a639a80031a95269e23d8e24934b15a429085d123b214e2011c2c5064a42d401182f682330b140718119266126661d981e293270fac60e81d69317423c84147cf8b7e4c4c6b1894f0f9d26162068d32918b07ec46248af86d622ba04fc0a3013e00a222dc89b22f100e601c845a9307188402e828324fe31e2001c0c10092000a4b7d09512bb0f3c1074951936e058449048958b761714202820d251a4e1c44a82230182000a4a7c40325d61ae439d869f0c310626332873b0d0e06224a5c62f0a5e3882016c059005a3a7a4a0c5af0ba524f62908548926b0fe49e0492f812a456c6d5478b8cce1e2a098c13122a9002613b828900123f6a494c04d1bc211a431f873c8007000c84b492580064e7248fc003200d0d5e001835682b3000c0ac4919800638ca485c003239124160018fd091ef000c8f748f380064fca476c0031d8d23a600193e091cb000c9a448df8006471a46ac00322c50456001811491a3000c89648cf80064e12465c00325f122fe00191468313000c0c4461980061862014c003005122f6327805d050a473c3278623050a44d209ac13524450a36146885c91730a8c6d948b3808e118a0e6c14f039a010c4ef429f80e20a7c8de48af836a2bfa455c1392329225e1568de2827704ec9ed484782a642b41e7820c8f5b102c1f585b30f2346e4100477b82c607f235ac48520b9197e1ee83d3071d137611d82de81cb000c072889688933bfc70181b31db10f6e5a58ed31dd20db476c4027804e0f6c61e857118750f6e2bb856d187d009e56c8add0ad22b6a00ad2f50029008e001863d227100760088790802b33dc67c856d1641000e01389e92526000c42680271309000e0018023081a009c4f4801d0892423c84593070dda0f6c841818b27e200542d983eb09ba28342a190bc89bb009c4f48023002a16cc00e908f07b6420c0c5858d0baa213c42c879d0ffe42140eb815b242d005600189d108920074011802713d2422c98386ed211e0f6c841818b27e2163400a865f126a151c7c84015803a394c2248023004e27a484593070dda423c1ed908303164fc494985d510b21ffc00a85430a8e137200ac0150046103400e8425084e0f9c1cd86031381137600e858d09b9180e3749360802b10142df801d0c06005412d825902f21ba4a01944a828f08a4317803f2611000e35a83db0ef6008c206802713d2000c2b385d7109a423c10c80f9028e11249ef8d691fd6))) (q (q (ReplayFast.packedGroup 6 0x3f1245bc64f00c63762439c0ab05ae03fc7e481ad1b1e08c479b86db080e0f3c4c688730e5a3f1445b8f77118e25c419c899f057e1fac1b283b11369231e38d8dea90e703fc0558fc9035a1b6c4c688c71f7d0b5e07f8fc9035a1b6c20387f510e60b5c212898d0d76231e34d89ee916f08dc118839b06da0e444da42d784623cdc36d86130c0a22dc4c682d70d463efa45bc0ff05624344451c13d1f491956309860d04660c6c7a742b187d20fac48141a7891a143a082c23704624c9a055cf6b116e1b6c07f86130c1a02ac42486b10caa3d5c49581a712cd02ae7b588b70db603fc08289710156069e11982310e361c4438e8705076226dc15a88a3118d02ae36d897101fe3a5c15880ab034e26f447089eb140215ec7af41059ed622dc36d80ff020a19564b6839b046a08dc46082b125c2235a082c94104663cfc45b840701fe001c21387f52116245449f81130caa3acc0318104922b069c21387f70f3a1fd4845908f1eae3dac4a088b701fe08cc11887110e3a1c144db88a302b6245484288ef1359250618186130c1a1ac4495c6ab1ec924362168013004a08dc11881811dda34ac3b148b79ed608c411988b7183923161198231116f1c6c89148a38b7e4b744a046db8e9a03fc95a86130c1a1ac436d47ad834e25f236dcfc90d56266a2c7c2331ea910b607f86130c0a34720fed09d266903fe45b8007800e271c07f8e21080e069c0fe80bb13860f9c21287fb0ed61e1c86880cd080a08c42168f270db6163c09646db8176270c4ca823b118225f2216c1a70db6049446280ff1c4210142df8021085a355236dc125034e231407f8e21080e001c4bd458f810208cc1188f271e7e411c13d869122ba25f21edd0b31ea507f607f84051c42069c11b823103fa1b6c9fe842d208e1a4439683db12a616c4a198d5907ce163c4a1871d07210f6e07f84050db64ff471081fd034e10b48238691080e08cc1ed89d3217e16c435293c322291b6e07f8405004204942df8d5487b707f407f8e21000e106a0fec0ff1c42228c4ec40ff81fe089448a81fd07b61b6c3d6890c8db707f41ed80d31fd6254a0fec007123a07f406989ee83fb001c1ed891d26ea263420185b30baa213c3ce8237046208040fe83ef02b634ac4da40ff87b6001c36d80ff133e24744a685b30edf1dbc5d040ff8db60f6c503840907b61b6c0d38007140e03fc47c926912a503fe0928c39046a08dc07f8a0b1a7e3acc76283e507c610b41a5490d921223e236dc6db03e60f6c003890d080e103485b89ef08063512486c5b312121f9c4cf49098b6620ee1f594328db707cc1ed8235046e242436d892b07c51b6e003812508060d2c4c443db834e001c49b8a0107d602ec4e1840d084a1fdc3ce890c81db0fa4a194007800e1d3486881250c26181470c93fd0d45001e1ed86db09e20cdc0928013004203b41fc8415216e349c607874d000d1b6e20a833310750f6e1ed81a70db626b49e589628db70f6c36d84071336251c1ed86db1336049461c80ff284a3b1236dc74d0db520166bc8d3f0612364236dc3f9216e04941ed8c390026006c36d8007086e10d44af8d0f055a201486489389c9b0faca4b4e19a6261b6a6fac5b11be30f9c7a2497b883225ec4d64d45923a26349bd8c378f3a213c6ac49b187de344a1cec39d136127d611b823121a5116e23d845a93cb1aac4cf49bb865e0d2a0d3c7b7034d25ee3a58a0101761aac6a289c29147388420387e70b5e388420b89f50b7e10244bd85af1b5e36ec45186910ffe51f421283e71375276620c899a9257101c3f385b30b5e24aa4a3c8f90b661f9a216c42d083610b40d689e50662271c4a38013003625b449e80af1fd624549ad89d3136225661f38a04835b184c306831b085a0f3c11a8231067e0cd44ac89d905fe03a409c813d0e960f3c1198231035a30dc70c871123121cf261bc97112ce25f461b897b8d564f620d6c23300260094118871b0e1a51040c38807035a25ea6f6c6ab121137ae11982311e9e3cdc13e8fb89bd325c449c88ff1fd625f24ecc9d9066a10b420d4de783a607742af4d4b8ec63b7a61ec3eb0b7207fa511c5691c3928764d68a0792123fac49f49d985e61a444ac8335067e184c306831b085a271c4ec813f1a5a24f44b349d9a216183400d80250286143c4ec81ab015212324ecc0130036067423d80b492b30cfc21683cf026604bc11a823105fe4b7407c811112b224f447f495992b216cc49e8971222a24e249ec233046224f24acc23304621cb4978897d127b0f3438d88068a9b153429448c184ee1814009801b004224f40d883bb056247cc33f88c106ba119c4ac891f1313004c01080ed122a22dc944898892b308c43868fdf202a406c317803f24b5230649e83bb118247ca49ec959127926f638e871923e524f649e8025002605fc3b18ed6936f3c9c7b38f691ebe3b5c31686c10a620dcc36f893092b324f41d883ff1c99254668b89511d0924f6009801b004224f41d886e9123d254661e8e789283184c30284050d461cf249ec02528a924861f591d3282523bea1a940b2665239e999895291b7062c2a44849846608d420c8848906f15dc4a047638ec620dc47747638ec6239c4dd420b8b7e082a46bc9b1138e0e7c46d44f18a9613c41e7823704620eb499344f18a96105c4a3854b09e2) (ReplayFast.packedGroup 6 0x16e09f8fa880a7014c0268f7b12f63eec02d8f53042a22f202dc04d1ef63bac4bd8fbb11121ee43bb8287026a12ac6cb8d6510c23c3c6d281251f5213cc616851c80a701347bd81351ed225ec7dd8eeb0c9a193c3248f9b1ea63f1c255828d1aca21848e88f3b1e1e14f470a888900b606cc0a683e0809b3da44bd8fbb009a19344078f9a809b04d47b4897b1f763bac6cb804d1ea60a541218e15012600bc79d80530c860a341478dcf1f3601dc03d8e8b09363b0c787878b024e06cc4cd40939ed201347a98295026a090c70a897b1f760a240494243808e13040ee924c812704d404987171f95024e7b4804d1ea60a5409a897b1f76024c12182a11c29090e24d91d71f35024e775893121f6219c4bd92151f7501364bd8fbb1dd608ac1328f3b04fa090c1318e15111e013474588ab1f9624c43d887b90eee024c7d48ec323f2258a455c7170269223e1328f3b12f63eec13e82430c463bac4478fcb21fe24c2447c63f08d1098e775803b026a3da402384c1230e0ab43ab81dd23ce02d445589751f963b0c78780571d1624c405e8e688487099479d81351ed2085470a82ad05410856247897b1f7609f412f805d09363e6c7d48215009a13ec74582430f62427c4de8262848704d4121888f1f81085610a8fc113820b649398e8a938325ec7dd827d1dd600ec12f83a70f62427c13184fb137b13f42ed426584ca123c23242a1891e158a132c643026a25ec7dd8265050644bc70a42659ed2014c15092671f9604d44bd8fbb04ca3854260856383ba125e6f18fa884cb187c02e8264826b3da44bd8fbb1dd63ecc09a8e150946125c7cd85631ef6203c4de8f3b00a6499c1468fcb1ea6187c14191d4937b25ec7dd8f69092e3e6c2b18f7b101e3ecc09a8e1509463bac3118289137a47547a949bd9ed2125c7cd856323ae3dea42ac4a91f51203e32786491ea63f1c03f829510f1158e4bd8fbb1f6604d470a8eeb0516158c7198f3a8ac725ec7dd8fb3026a385414584971f36128c7b48eeb051a3d4c3278d850eee21ac8fa861d1f963f043968fce892f3bac7d981351c2a25ec7dd84a300be125c7bd828b095b203c70f449792f63eec3268eeb1f6604d470a81c1094600bc7b48d97092e3cec02992671f96187c2988855245e0a0c7878f5300f60a3a24bc1c11a1104d67d981351e7612b47cd897b1f76193424b86231ed23bac2b186eb1ef626f440a886b0cea09f47a991d11f8e1acc7d493c51f8126f64bd8fbb0c9a011c8e28f0f248226de25f8fa88dd70a1c912456384ee0ab44db44ad9f6604d479d84971ed225ec7dd8eeb095a09dc14b82ad1ea6489c7bd44ad9f6604d479d8eeb12f63eec7b48047092e12b44de89c11ef60a1c1b58c1b0e4e1bac2b149c180e602cc09c8e8b02663b0c05e80b50c4600ec11492411e1e053403089c104fa3d4c8e892b110c248146f349c192ea1d6442e886724fa3d4a4dec073027e13ec0598fc704ee0ab432489b7a44a3dea24bc97b1f76125c7cd8fa9278a13ec7e089b58d663f1a09acfb31ed225ec7dd8135092e3e6c45c8fa8826b3ecc09a8f9b095a119209acfa912f63eec32686431ed20a8c6e78e8b008e3bac25f813f026a30c40598ec31ea601bc11591e31e1d266e9278fc6932b1c647e74989a2263da24becf9b09fa3ea24bdc6351f5212f4230496389fa3e6a4afc71f1ef5257627d8fc690ff49843dfc7131f95073632d806b039a1efc8e743878aa63eca18acfb304ee19c42478f8b10fe3e6c266813f070e3d4c8e88fc7062a3dec1438f3b1a1a1acc7e04315a3a23f1c326895d00863bac4008803224a0c4476183151bbd2576910922b03620764787922d0a5e3baa1c3c64d04ee09f41408f3b1ef6011468682a724563f047e58f0f0a5a47149168811036e43547758459070e3a2c175922890ff12cc7d4406780ce0c06326887f060221947759125118e471478740678c420ab415182971ef63cec7a98067101a36747878eeb039a219a4a6c00d002213f40d591c2928f1014a0449438442087c2cb895c9283016c0dd9183273d24ae0198cbc924b0dbc0df8ad0922b004400681aa832b05340da8194921b391c797490387d642f2472c3b31a3523861f587f50fee423c3ce9083036e07fa3eac28b24e1019e03387d48ef716dc3bd445d807a117246bc28b19f90e761ce896c820b0ffc08248c78086278245bc5c9139522567108894914700444e0429f89960a7a14dc29b1d411b5e31786d6848f0dcc123487383e64cb23eac28104c91ade20492948cab440c6e4462987fa2492226c3df24350f0620c8d7a86cb08dc472430d9afa08d411b80ab25150c16200844c85a7184c30680ab06360b4a16bc0a912190b4e07f80ab05a6384409f8fa485a703fc05588a301fe02ac7e481ad0db6033486882d3131a21cc1f8891c85a7033486880ff015619541188f371f9206b4186827b05a60b5c6c7840706090c3605580ff1d8204dc7d24305860a0ac43f5430584623cdc01880ab0caa09ec7e4830505ae1f5407f81ad080e0f2c1e084250ff61dac3148ec1061a0c6409789811d0e0b641b286b70f62427c523462981fe18a4451c8a31d0d18a67e482311e6e22dc182c6290c5a231c7df42d385a60c144b28339130122de1188f37006209ec7e48365116e1af21b2c243048a3efc1b288c78e5a)) (q (ReplayFast.packedGroup 6 0x3eec02691f71f15014e30786a2807b01347c580371f7609f463980371f7601ac8e5403983aa26ca01bc05f1c2a014c7b4803d1dd600dc0ec849700be04d470a4037807a3bac01c8f3b011e017c70a80371ea601347c58f7b04f202147d980f109723e6c32981cd1e1d03c601c8f3b006e3d4c7bd8279011e014c612408580723cec01b8f531ef609e402f8e15011e014c2658c24807b00dc7a980391e76023c029805f1c2a01347c5803d1ef609e42d4880d0f623ecc89284cb010a03c201ec08f00723cec0268f8b0e3e3ecc4a58809110214bc38a8fcb06e617c201cc0391f661c7c01e4093a3263f1a01ec05f1c2a00e47d991191e1e024c775814d009a3e2c01e808f1ef606d473087be8127017c70a80391f66132c6b0808f00a60aa40ed8f7b016e2c3c61283a3199a0d047b4403980be385402980931f363584118808f006e3d4c0268f8b0ace08ac77582a924ea05bc7e5853d0ac218ac296837b00de053c46388111196435401c422b84c6023c0268f8b04563dec7e5862b219614f4120422b80be385402980931f36023c01b8f53009a3e2c153822a807300e4745424180be385401b8f5300a6024c7cd808f009a3e2c0b78eeb04c608ae3c78fca82df3dec01b8f5300be385402980931f36196c047804d1f1649d47e5852d1c6225a478740938c6e19849dd408f80a601347c5848f132a3ecc2488f9b0cc2023c89b8f3a811f014c02f8e15009a3e2c4ca8fb309223e6c7d48a1b1d16123c33090a51f82139c16c8f69027e17dc90e863300863f2c7488eeb06e60902029c05f00a502160268f8b007e00dc7a9827900be3854039917d237a1c4c7878eeb1f9606d40a685332431017e02f80371ea601740268f8b006609fc042808f0f8a1ddc40a8db9012a3ecc0dc8f0f22fa03c2042c0851e7601347c5848f092a3e6c330828c811f023c7cd80371ea609fc02e8093012213ec7d4409392fa023e01b8f5304fe466a042c0371ea609fc02e804d1f1600cc3178085011e1dcc3b890d521f6449441c824524c20d7c1b48fa9012613f4078d1411f35024e7e5863305a201347c58d7312e6449484f80371ea618bc115843f1b2a3b0c04880971f820b5434a84fb1f36196c6b8837b10b60c1c29087f10d8502467a98fc70bb6495a047c0371ea601347c5808504fe00cc6dc8e9d1f663c3c8be8f9b006e3d4c91b887e810b00dc7a9827f00ba01347c58033092a127c7cd8fb31f5213f43898fcb24c21ec484f826109f6176a01bc03705323da201bc663009a3e2c01b8eeb247e38540478f3b1ed2444c7618059010a3dec0788285091e125424f86811f363ecc319942d00fe3f2ca378924810b023c79d8093247e385401b8eeb010a0a8438f87151e1e20247d98fcb029a1e340b7408f9ed2023c91f8e1522260a9476181271d15023e7d48093247e38540268f8b006e3bac01e86631ed2444c7618059011e1dcc3ba90d521f643941508f7b01223cec9eb848f098a12c47d98f9b0a5e1a749278f0f274a3f1a048c2850b51023e0268f8b0122023c247849f27ae3ecc79d871f050a3dea10ac58d03d1024e91f8e15006e3bac0df81b31ef602147874037806e3ea202fc2951ef500de10a8663009a3e2c14f8e15006600dc24784c509623ecc7cd853f00be021403d82711ef6090c0e280950ee244947b49113232e3b0c1888fc6806f0a7c70a82150a7a198c0268f8b10c23e6c24a80371f661c4c7e580931e1e0a3c0268f8b0066257c74e82850749024e33180371f661c4c7e5829f1c2a01347c582150a7a21847cd8495214a021403d82710e323dec14982431e760db46948c1a806f0a7c70a804d1f16085429e88611f36125433190a51f8208cc29f808500f609c47bd829304ca090c0e28f3b1d8600dc049429f842a14f414f84c9230a3ecc2f7853e854301347c5871f0e2a3ecc6b68fca842b085414ac71b1f9d08564c48ec3042a48fc70a866304ca09ba147cf3b051b4f5c7b442659ef6090c132885d1f350996331804d1f1600cc24a8f69062e4f5c7e386811e760c4431988110bea3f2a10ad23f1c2a3dec24782151f3612d403f866d1f660a4c1218f3b009a3e2c9418fcb04c71c347e74215842a3ea2121cd97050a3cec7b4804f247a511c189837f2151085691f8e1500be123c7bd804d1f1613147d984731022205c86a87791ada36dc7e592751e7504d62648fa880a738541578f68809b014c02689b71c29013602681351f7618d40288fa9097a119a09ac04d00a6123c10a8f53026a3e6c32689911f963ea425d8fb324de3cec1448d09108a07140dd88651ef63c3c892807b08ee469210ac05d0506014c247804d1f5212ec2548fb31f3626443aa8fca826b2154029409380063a2a029ceb9009b25ec7dd804d1ef6098c02982870429014e0298f9b04c6024c7878243009a3dec7b4897b1f763bac09a8fcb0faa0f4470a8f53008e016c688413584c6014c7cd804d1ef604d44bd8fbb1dd6461c70a84650936387c9ea8f3a84c7014c7cd804d1ef604d44bd8fbb1dd6123c2608e150516017c25640938126090e4bd8fbb0c460852049c04d1ef625ec7dd8eeb00a63e6c09a8f690faa3854023809280a704d42558053042b119479d4053826a12ac0268f7b1ed225ec7dd8eeb00760a1c0298e15008e461c7e580931e1e06d49434093a23e) (ReplayFast.packedGroup 6 0xce44b8897912ca23fc08fc40d0ed902d604780910e9602d2082c98d0686267a05ac10513ca0ac405a4105820a254c4f7898f11ce421c27f41058c2618343588021002603d474381c50b62075420687e7143902d64f28ded081a10940ed87f50fee422c3ce80b51aea4cd44a940b5a66a24ea048c02501fe184c3068233046a08dc11881ad066a0cfc945840312ce0bfc09786b11009009607f86130c0a08d411b86a3068206b419a833f2516047c4b3897111fe07cc20483eb127210943fa908b2669006e07f86130c1a181401286a325ba0cd419f86b10035009607f8139026604fc11a8231004a0f5490193cd05fe34c46938c3b131d009607f8235046e090407f81390c261834009802521a202d485b831b00360ab40538105030227d200dc6db01fe04cc09f808f0122006c6f4410581fe04e4868813f020902d607f813921a204fc04783ff016a02f4082c0a7002600940bf8d4a817b25e434d8964816b03fc0478139026604fc09286130c1a08cc7428f4d1d7e02f44488fa50d620ce44bc896501ba23fa047c6db03ba05bc0478233046202d42ce83d51a861e4c39e870d1b1502d607f808f02de077412182370c1a181430b8277068e02d446881390e620f9411a823302660cbc35290d1012204fc1188db303aa103421287f52116239c21984c3226102d607f813304ee090c09f86130c1a18141198231079e0c6c8c486a30e7a041438681cc8037143c8c4860d0026006c43d84b7016a1604246424381fe08d411b8241835a4a2a0eec08f02de1c6c07f8231046604fc898416f927a023a048c0ff044a34dc0d68346811f03fc119823103ba023c09c82ef05e604d411587150e6d023e0ee808f05e209dc3068605046608c40b7868101222512115c7b520123fa413d8e3e81230b5c07f408f83ba023c118823505fe0fec04880ff04ee08cc118822b04823cf2115c60d0c0a004c0128681015208aa0eec27701fe184c3068605002600940ee813902de1a0405486a321a234a4115c1810ec63bb20b7c16f045509067de827d1ea908ae1188f3c83bb08c4119894482df05bc2c741db93021db44d141d98812102c49f41d5931a247406e89ee839b0e742fc41c58c26183430286171402265c50b89ad141a24da0b7c27d1f7904d6617938b1fae0a0c7fd411f83e2100485b40f18b1217a2059c18b2845024e2a785aa812308cc118893d1289023e11a823108020bfa042c419251501fe1258b2a80d7380438d8f6a80c7099c08f405f86660b141e0405d8e9647ea02dc061017a1d6a026c04d1f1600dc7dd803d092612847cd8fa91c2a016c7b4805f11720f6a02dc0371f7601347c5803d094238547d484931f36016c79d88b91ed1016e02d8f7b007a01347c580371f763ea42498f9b00ba12747d984a11c2a018c0ea81db1e1e3bac44487b1213e49247a9805f1ed1018e02d8f7b007a123c0268f8b006e3eec7d484931f3601742508e1500e612747d98f6900be04fc7a9888d01623bac00888890f62427c9248f0f0aa606aa02dc0371f7601347c5803d094238547d4849d1f66123c0ee88971ed100f67d480631c2a016c0268f8b006e3eec310803d0ee21ddc892886b08ea01aa01ec0631c2a016c01e80371f7601347c5807f095e13f423d847f1f663b0c02c888718f23bac0d881bb22123c3a03fc04d1f16018c70a805b006e023c7dd4077a8365152033c4990445018e7b480371f7601347c5805b007a3ea4263813f09663ecc0338f9a80b700f401b8fbb009a016c7e080631c2a01dc7b4406380c63d4c13b80371f76365c14582891ed23dec0428f3a80c700dc7dd828304fa38540318f3a80b73da401e804d006e3eec02d8f530506385403bc315098e3ea202dc0371f76016c79d82891c2a47444da405b84ee00dc7dd805b10f226d202dc277006e3eec0268f8b1b2e003403b807100fe3b0c70a8f9b05163dec02d82eb1d161e2c049845880b70ba412a825906fa17f4187826e807b00f470a805b1b2e09dc01b8fbb1ed20a2c7bd82831ea60a2479d80851f821acc3c58fc6810b18f41768dad04ae00341c2925080b701347c580371f76188404280b31f36016c33a880f1ed1016e7d4803d1c2a219484f80b31f3602147b4805b09fa13ec8eb8090816701347c5803d1c2a00dc9918fba811f4c8c7cd40859f523dec0268f8b007a385401b8fbb010a21944358e27213e3e6c3bb88d71e1e13ec27e8ec300b231e404881c5070e2182042c04d1f1600dc7dd862122d201ae33a8f9b00bb00dc7dd864912b9016e02e91d71ea500f67b4808f00d63e6c01e8f53052e02147d980371f7601347c5805b0601021601b8fbb007a3d4c0358f9b010a3cec14b864d00e246f477580b30dd63dea059c03d1ea6474414b806b03ba1d5c6f1850e811f00dc7dd8277011e3cec1438f691ef602cc2b18fb2816700f47a980371f76023c79d82871ef60a6c7758f6923a23f1c0358f9b0c9a01347c58801100644948e283111e1e3b0c0e98ebc811f00f47a98f69010b016c618406b9ed200f47a9805f852e217201ec03d1e76017c7e080639a1a3da202fc03d1e76011401b8fbb009a3e2c7b48fa9054622e409f8f9b0166017c86a84591d160baca1c405f80d620448e5403d807a3e6c01b8fbb04fa017c432909f1f52097c27d84fd1d86018c048405f806e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x110c0f792ad08260a621a3c9610ad2256a18dc9fd0ad227da18bc1791fa64cbc072819f01360782010c2bf00410c5620092da8527014493292f3128d0546149891726a2056c4ed843f088a0542149c91703da28949a890d102b603341498a1886274c4c3878946862337844a3430f8b92177420b90d126a2000c111430d8b7e0444110896f270e037c05a4309a7d203d2183c525034205d444543018fe6174a178d35121a2037c177d38705a90a6e0f6810d0536289216cc10912850b4e0bf89f8821b16bc1694109821a042400942cf883202f410f41518b5e521c29b40c7a8c2105c1fb81f126260b3c1e380c706920f8c0a880bc85a716c450742a9880a16fc494820b00a22644234863b128d0a8638b871d0e710a6e2da8a18852f14dc0ad820a852710fc222844305dd07b6150829705e20a4c0f685b705a60a6c2b582a903161cd44a4429b8536273a169c29b139e0a4c20982f1052e16dc0f682710f4e34f4169882910320a8421f8445088215ac25282a90a6e02040c5815b11ba0ee40ef429385260bc41508297053610fc222844325761a4488182d90ad6280c6c0850485b30a8461986d325761a4414b843f088a11042218535105220bc41882d3104a15240f784e903161cd44aa429385e20b6415082970b5a16d42e185eb124e07644aa84130526162c47542f1852e39741788933060216d450943019cba0a840ec896103de4a3c066843f088a110c3f7882509d6284a178ce5d052e16dc0f682a1087e11142218c330f6e1b4c4df816b103a14ea16cc75105410b4e22284430fd90a8615089c88527397414d818f042e1ea43b482930ace10f416c4297852e4b54178429785e2397414d8a1f141223c416982971422256a14bc413052e34f2178c2a113ed0bbe2da84eb088e14da175c5c10d090aa6222844105510ba63a585e685b324cc2b9892285330a6416bc5431aa10a8615089d485a70b4c2bc8573143d0b4e478856b11e90a9e2de85c50b1643449a893870e961edc9428185054e470c27b825e8563118c230800d28b10a8616985b525de162c2b382a111e20ac42bf8a1e85a710fc2218445054207bc3f6881f09d21a443fa85bb081610941f2935485630a4c21c9468854316ec15882a105a61d2c3db8241121e24b4464818316c10b4e1588895083216ec2e2841d05360b4c16b88b5270e4d44868840503e610fc220834b2872506c6aa816f221213842d585551252405a16bd38726a2434420281f3087e11040b882d5125205bc00b80df09c206741a585ab2426405a169c43f05a50b560b881ac85a7434420285bb0e963684494901a8563170c15088fb080a16f414d843f088608340ad874b255652142f5895b1b622584369858b0b6a373471b88cc85430a8415888b511510ac62dd874b04820a6c21f84411f1a3eac7ce92ab129a118a156c5b702c61e7ca0942a984e220cc2a442a78b8a16f42f642a58e9617b2150c43f088649742dc8f24853f1a444a3429b8b7603c214cc1ef088a110c2ca87af042d0a5e3d487690525050e0548142852b11ec4f64293888a11040c78548851f02241d081ca844f02f4113428d8bae4dc49c0427fa07e399413f900e850f034c173427d9ab243044d84271888611143e442658d7a2264999426382e20392130c61f0fa9097e0f888470b55096620292fa84ab0eb40c1420f8802083a125c3d72171090e96e8607262509062c58626846f4e444a34235846a08dc557816b164508de0b08165172908d65bb8b0302c632fa119c687287d08c61b986df0489001e31c86890051000e0038002813f001c04f4189800e06220eec007129d076e00387ce83b3001c4d440e5800e03920eac0070c5105660038158839b001c48c41c5800e242a0d6c007120905fe00388f682df001c4794133800e23b208ac00711d10416003887281ff001c46f40f5800e235205ec007022902d600388ce8157001c4654029800e1862009c029000f02ac00980b5118a001a05ac0131ed502ae0098c1d000d02463d98930811f16c4012c3e7286500862089098800f001c009830d1181001e010800711590086009802111fe02ac7104021804225c404780131092259c204802503da0c344b282bf28521fd43fb87eb0f3a02442d987ac812308c4009830d1e4e3dac4b28237040207fc68b815b06c61cc4396839712d500860098021011f004c04784f112e1023e49c8007115a00942058013046610943fa908f211623bc3a386ab12cd0096009823504620fa41f58965060a23fa010c4170a95006e15f93fa802708cc00d8f551b361b6c04780ff085a009485b840705a64b04009811108323b144f28ded0612076c19f8966802710b407f8013067e37a2009c42d04623cf4309860d0c0a004c30b80210d4603d47e1873b1d1a16b42dd81d505b2265c15887e51275009600d842d04623cf436d808f01fe184c302801300420f3c2018d370d4603d47e18e8d017a0b6419c898f004a4b040e2401b8db6006a012c5b1004a0ac40ec87e512761db447c4025820a247200dc08f004a006c048894712da08cc1188711275d02460478091004a02d4112813302de24744cf89ef068626320b7c2b11a9904ce010801301ea1fd4845816f026636bc4d1416f9b5e2602099c7f70f3a184c30686b1046235d46f6865c816b023c04880ff016a) (ReplayFast.packedGroup 6 0x1d2c1e383d10f6e0cac2068425017a49a43fa87f70ff60904410876b1686107c02e873b059a1b9c37183cf07a6100c0148c7d21e609a41a7441f972e2e7c228869122061afc276901b0ce611dc1988b4c87a30f4420684ea87a31edc206926916f62e5c20f8b9e868f12a44a342a78b8616ec3a587b7054e4c4c154840d0d220f1c9a183d116522b2c5848b25165a0f9c22884252126406c3fd80f90ed60d1c35f83310ce62b6a1e8c5bb0e960f1c20687b707a2331467f841f19f50f463db874b054e10342dd83c7098a0aa41e883e7073e2b64436841f19c50f466648cc108a215e41e8904e898b2f846028bfd083f0f9c1cf8165083e1e6472f449789ce334c24b8c9d08122a4c01984eb1652090426244eb8f6e33145cd8e530b6e33fa24bca930066334c273874b0b761edc195840d092e49a4212840316de1fec39d86ab10ed125e1a5849689cf00cc2dd84050e961cec86894671ed5131e3448510868f1d2c2e185bb03e2521498986e70dc6181c351800702660d1c11944bb8b6215d422885d109673f84276445987d61e421cbc0f308ee3a32019c03319cd0e1e0758012859f089464a4033806612ec167432b87d60f9c5bd42cf99e200cc5c885b30baa213c3ce8a9326ea31bc1c3839704fa344c9318cb9077e056c75886a5058a100c37483b3241a0e541c9824907ae0d5407f832f0656217417693df28f900ce5498397059e131c2598c6f006633c211fc699047e0b7a11ec23d047e110a019c9fb036216c406a869b1ab221344278853211e1f34410882b0f0e1dac11282df09de13b4094812d0d7e2fdc2c984db21b6128401980fd0512104c9e88217128224ac22c892f029a14e2263c39719a60e1426384cb8b5e16c467f44c7881a3d141f38cae846f19c43868236870b16fc0bc86e9076651f49e7820a859f2a4c26382cf070a0fa41e4941d1939131e549839706f60f8626285b107c1131660093cb19390f862ea884d211e0f841bf437ba6a205dc1bd90d089870d6ca0d820a87330e640054397872e339a083c1070d521e0433a44c18b6650ca259c40d19c616bc7a283e918c90e5e54983970966334a1c2c3850b5e31ea259cc6507d20f24a1985af19fd0f266ac83e9109e21643e687ff074a0f24a1443a581aa1a6c170439795260e5c1d284c1166233e405d8ccb174630241cf840b096513061cb8cd3097712e42068f4507d62e1a1d2c225074912e62d985b117350e961d2839715262cc467c8ca50176332c5d18409073e12ce4908d04874b0e941cb8a93096632744888b9a896710342d8926908e90e961cb8b910b660e1a1cbca9309660e5c5988cf90176332c1cf84270ff61e1c1d290d1019a04b40448c3f066206a48ce8efc874b0e5c67c8a93017612cc1d28b30872f12cc549839721a20334669847f09722b2c5948959161112e620684b9198a30041f3839f0a562b64a1587fb0376501225cc5b11ab23d14426885310b20f9c84787870ffe2f84841812d0372109a23fd0d101c64d442df82d106ba1ba4a3e81c527120bd415480571eba3c9c7ac851d0dae123c23f87b124ee3d6a1cbccd308320b141cb8b290b6250cc9ec83e70d4a048468584b716110e5e2df81f1072e0e960f882c508324a2c2df85cb0242342c0aa81ab0f821b241ad807b128e1b3c192832f0b560cc417984f5077a0e9474d439788320b14201947d21ee1a8434f802908320b140908d0b026650341cb44b7865e01ec1cb44b58d421a7c01444b3952612cc67c8ca50176497c66544b3991a337c257c5b1114d0b3e1c385b119e102f655a92691651019e20c82c50802127403382cf017a05fc2d0909480cf065c0b88066895b1a6c35d44ab87de0802254c6d30a7512762008d4089330ee43f44497952603cc23b8e9889230ccc2a044438866110a23cc28b286111de23b80d501a62d7a23bcc7701a22e6a23acba3114e2dba21cc69b0d6d043636e88810871016e086805a828f04340a34459821a3ad2223c10d10e1002e086800a888b04343b24443821a2102220c10d101510fe08685fa8873043441f4433821a1d82216c10d0eb10f865d08c8c87b7022c09643d19f1a17947c143c78b1239621d2c3a3073e307a1cec4e127e90e5e90881aa870f229c64a4385914e31321bfc8a717a509062dd874b04810df605c8c330e2e4bb2001d351000643421bdc0e305a90da6008852886c71d2c153c2a708f1048e2e2841707f21d3c508812326750d262048f44868f14442d58517091a0064294431b8e9e4a9a188ce3d1ab10a6e1998299875a45120f6c40308c2440c31f8736821b07b408685b3088a110c9c186ac85271bdc37a802884e31034a0c421b87d635320f6c1ed13cd080e3a6820284271a8439e41518b8e121462a85610436167a086c1ed13ce245c0a8810d042615dc4ed421384e223c42d78213119a0c3c1bd840d1e8a17541e283108427084c1bf427184e215dc1a4427191e215c450f410d82a209c408685af05260df41a34293821a15a42d7935b1a4a26fc012831a821b287c0868a0f05320d8c1a380cd106909c614d8369052610fc6c0827086d311ec1b4437f91e223342d7837d83de09c613886ac86f727dc2bb88e286d310fc22082a91efd0c46138884e85270a4c6d8831104150d8e21f84430b6213ac7f085d4869315a447a4299888a)) (q (ReplayFast.packedGroup 6 0xa426a850114764e3413b8001108a0e9c30e8f390e5a3cd2000ce0d1d060704000462788f646ac00186268c4311d423d91ab0b8e000ca3281a106b608940f98403091e14f431380f921c6087407a92310af23e4c3148f7f09a6188405290cb077a3dba314c47b1f2601347cb8651091e49bc22f8f2d00521bac51d90e113ae3dba313d2af0b8e17346e090950c331a94302c4071d61168e73e81271c0d11d6001860508ea168a302c0030c0a11d62b381830b9a14f428e84751dbe1c0c38c870f0e3a01347d08fa71ee2192c30f86c106de185e36c861390fa46c437946058006060c2e6851d1f3e3b7c11a85750af62acc58385ef84fa2c9a2d1c18310c63b842c0c5a3149a28fc0b08a888ac73aac6f281271cd914fe2008013018205dc10845398a3a3e7a245c51d20d50d3ea32858106b617ba08ac34f02290c1e15b817da4de134a001c613000605f42b3852f09160c1c6d485392496030486845398ace4c2c0ea860c860f000c0be852f05520c1c2b3860510c5122e2978079091514be2df86f70ac60772245c2a9060e4c2c245916d0ff9122e9ec88a70d4a14bc8b3848a860f159c2df947d0dd20e1437286a10d3e218c25a82930cee120439384d30ac20ec4107c53f245505f6001930b0c2610342e989851d5e216437687ff02fa14bc107858703aa295a107c0030c26103498589850dda174c42c87ff02fa171c42788210b7e10040f8830709d6083410794550b5603340a784d709de14149b7452f8d4a07c403c86ab09160b146858121083206840d190e7065e4a2c1ad860904e5122e2068a750a5628ca183ca3d0a562a1a0bec61300064c2c2e9884d055216fc200835d068a51f437486e5096a05f4106820f271205d406082f5091614bc2ff8a5682fb103420085c90a721524183817d0421184e0018a8c8c1b296c2ba8a5e8c0b13ac8bc45fb8b3249122fbc46909a517d69ec83088be326149fb8a788bdf48c42bc45e9881a14aa2edd4472466134a2dbc2c506620bda23cc47904fd04ae09585d68b431bec38283928b2b39547948e4120890c262088c8482fb05f4184454981c61522184c1a303420c222c7c0f50a4a140c71245858b3214944374581a21e010c26945798cee19ec014456b890a1bdc2b045638dea1bec29d42278832089a2a5c6f50969152607580b4898b1314147859e8a8346ac2698c168a731bdc24291e10a7114fe0758043041514ee25a89468a73173437b84850ac2159c2c18eaf0a3a4582262ce250aca159c3768984875f167c712409d875e0cc4124809d26b10e1e2c3847b1b050c4e0cf84c4851f1a949ec41d58b8e17349ec91150baa213435280f91ab616946e040c181c60e1a001c28f018210042e685bf21a20aa4071831306ba1b94374834528fa07549c486a10d3e0bd401486f7091614bc2b091ab0316000c91c86a51b8114be2e6858305421c6428e890d1f423e047978db51f1d0c4e18985178b5e16c466e431389d643442e683130b8e356c87844eb88021664292820f041a03ac0c243138b060c4c28e82f31eb9139e9a783e10e86213223fc0730da10a3e24e85cd26a24344273817101c613ac9fe425f890e4fc2060c0c104be173429e84f528660f9c23f8bd68183030412f85cd0a7a171c147847f17b10a3e86880cd26a2056c2df8ac317ea15dc5f985b1114e2f2c2ea88510f2e213c41081f106ba0a3ca2a8bad0a4a0cc42d584d709de1a441898f5e8a0b1a4418944759f564edc7da425f8b9207c42df90d1270e038c05a822101ea149412f850309ee15742b287031f5501b6058911f00da08821f0cd590ba633bc2bb8b1a8183030427a83e1093a173423a840d114e3d141f38bc702324d4427393fd02e213ae7ae84eb0a3913d62d785b117fd13c61d586e10dd2394498082ed2881120ea0084d288ef121c2b0447597ea12742c3935121a20aa40b880e3002611dc9258497013e120c23a447797e617345f8851d08ed13ae009858724961c1424b44e7893a4344071935102e2004c0cf85871b424e2438886fb03ce01cc2b044c58332004a1f0d3e907c112a623d84d2892f1614009809f26a511de2ba93ec88eb1c2426943e182f23f4c99780e30026067c1bfc58713310d3e07a81a3061302d445f839c860f0c1c18440c1893a0b5203cc587093a4dfc0ce93f1116e45dc03c85990026030410742d5a6fa0f5c9bf819d022e06b416a934c80bf0e0c01992a700be17341c183e11525017e0198417069e3494549832b08ea017c2e684b906fe1754453884f15f632843ce877a88eb173419584b90066017c23a437f9a0612e423a80d3114e3272195c47700664d440b883831ac61b8c29493011b4216fc86783f903e2355406287c315260cac01984771b4e10541c181fb06fe16fc86780cd05ce32321c1c74d0065014e1c18005128e180402943e187c207ea23bc0331d5a51542df90cf283600cc1fc874d0b7e433c99e8ead1a0e4d4420f8d63254e0bcc05c83b70e2a4f9c1368e1b1851107e00c800d03090f463dd828e86ff30042d8837e869f0cf471a432b8b7e00cc153c41723e24e1c05e4105a6ba341c4a340c7a70e16fc8f8874d1d5a031ca2a814f1fb102f62e59259020900ce549803319a6125c15387b7065602f45cd8cc5081a10943fb879d281e33fa05eca930066334c24b82a70b76) (ReplayFast.packedGroup 6 0x45e421385990dd20e6c1a280410e4d09862e680030002147407f8b8506ba14f437486551f4e3e04315852d1f3e091e3818719009a3e84360864b0c2d087600192af0ba907562d985af171d074e6758b8b281e32ca042c2c5010906960c185811dd9061e2e6848a8193173429c40699496503c542400180d200042c380c9034a07540c3856b03a6269a0c3c003030d075600081a508f6161c064819d1a3215ac0e9c59903b9069606480ff8b9a4ba2064c0010b0e000c03480c901fe049c0c3c18b28f21754095884f1482295498d8a5e82571754426898b151903fe2e68003019200042c3806928f214747cf860d01fe15d40ea8a9a81ff075454b40c98002161c0ce81270002000c91a806928f2032437680ef01ee15d42f840f7914e29fa077c8a714f503262c3819d0ad6000ca3c85c726de15842fd855f0426148c01484b505921a3c35285070c0a03da034c0010b0e01a2057c1f50e9101a606480ef08f6000400182d10a7a03fc4d38dbd0a4a123c0d88fb51f3a3c4403484731022204c872857d015e3f3437f81e703c6028c0c340af815e14b47768f8d00a2061a07fc0ef08f6171ca3280c9000206640ce835b1b3603fc37b84030d7212d414982cd083648c207fc00101de032423d8f9d033e06642e39465091e14f48bc804d0256195c89388170f8e16646cd835b1ba60b1407f859f03ba4a2c33b831f147503fe18181330d5e19ec13987291f7a3d540e98a471c2d0326077812701de11ec2e3946500064abc000819906b603240d282c50806087437d86f7096a0b3439e82930b36167494586190a2a03fc18c825305f1087620182c5033211ec2e3946522f216642d380412516084c09988bb01fe0c6405184828427100c3738212834b00040ce80ef08f6171ca32819906b6067c20d8403034a1bec37b84b50e7a166c2ce923125161ac48838514834b100c23d85c728ca45e409585990b4e0d34020928b220e0b1c04f84d312522ed20abcf5b08e23d82095c0ad070e19fc1dd81e913221c9a064c47b091e14f46c38f8f01920b14945812b0df61c047d393f9099a3e84056926f0c3e11c43349130825711ec22d91ab06464f72064cd87033a067c23d85c70192106c8af8403251648c4883829308b503be2e6851d1f56173428e8d871f3e04ac2b585cd0006000428e8d871f3e03bc09584030b8e055c10e85fb0abe148c25a873d059a069210ec4030e0a1bd40f381e3096a4d14166807f0525055e201841b02ae1664291852506b612d4918873d034b1b9c014412b8b9a147400085c7000606640ce81a5058a04ac2d285230aaa226c285835b06464a2a095d2af025615d42ea884d109e1e746ad8bff17ea49745a041a5800206740cc85cd0a3a171c001841b02ae148c2aa889b06b64e8c9454157a55e04ac2ba85d5109a356c4538bd0825717544268d5b167a2f6c13e8bfa81df000491a8003255e117c2018001033a000c957936f0ac217ec8bb8da9090a148c1ad84b50e7a1b9c01482c90d1e186491840018002000c2c0818308ea3bb42c18ee1228651e40ea812b2485000623a8583000102be86a90fb1ad6091c7c6926f1e79010620186770e1a0102000c40308ea11ec2e3800328ca060c95780011f6a3bb435c80af0dee0a4c25a84df05921cdc34786ff0d4a3df40e193d9161902be23d8f9d1f6a123c29e804d22f2195c2cc912703ba204433b90d50e523ef41de880104ee3e34238926f0c463cf2000c40308ea11ec2e3800328ca123c0c1853d024e000476e812b22f6055c0d2801f0a4a03bc62a855b096a1bec3808ee51dd23b8c312847104ee02bc2ed8dc682af2b7403a806f0ac504ae23a847b0006060c76e81270b8e519424782250342068c1ad81570e0a1bec38082751db23ba4771812b1da9055e76f847b1aa6049c20185c728ca189c10e850124624a2c77385791dc61acc77282e51dad049e201847b0b8e51944d385610b321bec37b8041896a1cf2000c47508f6171c0019465091e14f40008f910082049c0d2852518aa156c25a87050df61c047d78f731f623eb471c86250dd609842388f311c1609dc55b412795ba01d40378e811d76049c705404188ea11ec7c885c728ca123c11281a103460d6c02087050df61c0413a8f731f623eb47a4812b8c3e0a043de4041834211ec7c88d890806171ca32848f05a214f40268657224e204487d804101f2087407a92310af23eb40ab84d3010204aa0abc02b24de011c7988e0b0c460a24890404188f646ac00192af0b8e17346e090950d4a101c7574001880611d423d85c70b9a000ca32804122f6000437687050df61c0421486f7096a1cf42cd859d02ae069400f80ef060e145473893a3216a0c64945430780064abc35285d5109a422c3a0415795ba01ec037830709a648cc6e34001a2f6100c23d85c728ca123c026917902ae069402b8add00f601d403785a32332205c3bc80010cee19fc25a94471b8d00062e3853d0a8249bc23483cd0c3611c400045a38b463ada020c003255e0894020845f8dda0e9e2ea884d21161d149838308808311d423d85c7000651940d0835b044a07cc20182d10c42189c08b821d01ea48c42bc83a70d9a134c02080a5008a377c6e38a3b09690e9e015853d091e013432b9127102a21ac40b8779102243ec8bc859908f649bc494845f008e))) (q (q (ReplayFast.packedGroup 6 0x27e17f800107ea04541ad91dd013e0a2c1dc858709e24c2c06480a30cee07740cc85990dfa45e2051c72b1a46028c14140c981de032208ac35b0002045405c8da1013e03fc0d2847b0b061b941a28189060d0456000835b013e0eb40d2820902290c6653385af06310a2e53084af14c901ae382871b00d636f4145912286332984a2f844a85ff0d6c8a7800085ef1bdc337417d824e160c0be42e5830616046f291331db90a2e0378ab684f703f407d843284ab2adc8914251914e322a10ec4c9156e1dfa0e6c5c70a1e14348d584df0cca1ac2075ce71134d027e000835b254e0d6c000809f0b061ae48a7825101d6198c34040eb8b9a0004075835b013e161c8a782510cda160c10e851d016e4abc0f686b90b2a095405b8183039a08d477a8ef3051637ba128c09f0b060d6c00085cd0b0e0fd4075821d017214748a780b7255e0944389873705da3cbc13d94930399094610e835b0d72000412882559ca21ba434f82930e45094604f858306b600042e6858701d6087428e914f016e4abc69181cd816e07341b0421d813e161c2c185cd000203ac1ad914f016e0fd41d6871704aa1c7c39b851d043a173428e9020843b0bb47d38fa11dbe3824797837305122d1a0e6c1831cae3bdc0458234813f00041ad809f017200041fa835b043a0ee41db86b901d607341e6847b22f236f42cc93ab04a1087637a83d08147028c92341cd80020d6c1fa809f23fd066639b854b0e4906262cc859718a9027e1ad821d00020cf41fa85cd0b8e0f8428e847b28ca073417b800106b608742e683e10a3a073423d85c701d64abc35c833d07ea0b94394872b0a02062414986e90b3216749c682c9134e0bfc0c5840704a206641fd80810146027c5979331019a04b43c1908f0506085c18c43fb83d226442694251a7a645ec2fb41cd8b8e11eca3283f5075a10ac1e8825103990f4637b86ff07a107361dc842b075a171c1fa872122f207342cc85a724621ccc99e43cd87720f321f0c35b1f5509ee1f08e3b04f640121f0c2851c59094633d867722f2169c12842838bf20a0c14093b085073ccc13c8f4a84ff09fc23c8e3f050640221e8c4b50e6d0bfe23d946505fe0bde33b81dd096a166439b86fd05ed0bfe35c87290e561bdc14986e92462094421489a6843b000420b835b07ea087421a42e58d721ca436286f7052612d40ee82c91695087600084170b9207cc1ad83f5075a088c0d083d10d7208748bc841703e60fd42cc82ff05ca4cf21e8c00101d60d6c19e8d5d079b02dc2e6825503da14740648f811dbe17cc704439d837237921bad1731bca380c0e18e0a82fb0aec23d817c86cb1804304868086c3229c567435b8e9a00021a7c1f521e9083e12491a9215d03ae000874d1ac616fc15493130a5e1b8c0ee869f01d6160c2bc90c709021ca4269820f0ac103ae000874d069e358c0758717017103ae000874d07ea0d3c96c85bf03ba358c371852f26263ab418781f106c203ac162841525160bfc1ad85c702aa157a075c0b70b9a14749c680eb25ce375c56a818686c30edc33c434fa5fa00021a6cbb302ca2ea2191caf90aea2bd217bc7250e5218cc17b4319914e2e9a03ad15700ea11da17bc5c70e52156c8bc84850d0104d617e863d05ed045600092d9022a03fc05c83b723ba04d2104c001067a04548ee80ff026b13ac2478f5508f63e748a0881510d6160c7da85c70aba45e48bd86ff0e1248ac2ed8fcd1f7a04d4422411583e200041fa85c9082e357411180ff0a9206842c18209022a11ec1a742ff86c20f8a065c0130182032a16dc2c7073909d62b287030ab909462918361246200a210ec29305b648c2075c0eb001e3a520e6c3610ab6157c24390ea824f437c38c87010cc6430c2b040f78b6615d47f1404182ca15dc1e885d0800715dc0b285d106ea1f8c42c400180021b940e6800300824abc10e82250baa213484780f70b06049c0c5943717c903de2e68001043a03dc28e8f8119a2333c2288ccc848f2fd459d8ac3107a2fca020c21d00060104a3c88a714f1010600086e5043a000c37492af048e0ecc2c3920d04a20c8c16383091d621754352884d21161d143768727008215e42cd872f0d1d09462e6851d01ee03247d38f810a5a229c64942478006173400092af0dd20874123858304a20f84426908f211609d42739333286a169417cc6a5285d09d695782f917ea2cec3418ac284a3000437482470006160c37486e507f6049c13a834d0dee1c1425a831907ba0d941288afd05fd0c663748318869b160c093847b0b921ba437283fb22f21664a3e8213008212d439383b123ba0d343378501212a0f64a0084d3275a48aa13ac583024e068c23d85c9091e14f47d38f8f079a1c0438282751f423dc47a3861f050211c21e6c583024e068423d917908b6166407a80410727133402384d4848f0874000835d0a7a173428e80f728ea3e9c7c080c90c56091a0e6c345060e073407f85990dee45e2191cfd30766125a18cc393287643120e6c35d0a7a17342c180ff0a3a03dc381870f0e323e9c7c0804d1f421b0432586130c561b620cec19d26fe07341bf4307896a34a207bc4610c7e1952077c0ef0aea03da17cc8a7179d087610e83eb081a3c1410e82738b661752130cdaf16d9087610e800104c2160c37288590ffe213484593070dda) (ReplayFast.packedGroup 6 0x4c4c6b186070dc6001c0ed855123c904c607982231d450296015800f0b62229c052806f8e9a01ba052c74d0bae213c3ce813115ea2be40f680a482630fe43a68137024a04c43a68c8b043a07b60f689e8826304c45e6421d8bae213c3ce884d211e0954a1b9435031a2d946ba824f12fe036402d413199322da44d08126808b02ac25a82fd05f60b2445f82530051003e2c1847b0b8e5194015874d07f204c4130821d000201140f8800e843b00ac3a6821c84c304c4015830f1a6a0004022c5b10baa2134427908b0f3a229c02280a5044615dc127904b04c104c62c1802b0e9a3ed2007cead0b7e4c4c6b1860703b6001c8f282330b56003c098858485072134059d08b211e171c9b594370166354212ec5d5109a423c2e3936b27a250dc059c5a5016509562d888a7176e0c4459a424f96a21dec6254045808a2912111c22301a603545a84223a74e291209bc417026d087628c8faa826f3eac21b81370bb9032e45f80ca818f349406342098b662382082c04b020907361d9860280bf000402f41a5866645120d1c62b08b906862d789a482fb102c56c41598ae25222067d05d0216121c0ac402b839a068401580cf2696068c0be840b0baa21643ff852b18fd05f620585d5109a423c10b9115031621643ff80f90b7e51f49ec94430d4a1bb40d2817c8347102c57b85b10baa44549ec9443109a216407c86a50dda423c3ff82170316068c0128aee834716fc372947d2852068c56f40cf839a00ac20581a10a7a081c2ea884d109e2164847879d0ffe085c06781c516c9081e2d981958b622daa067c40b15ee234c55385b10baa4454426884f10b2423c3ce87ff042e42149b281d7029a01840ca8035019e0e62015c1a100562f220e6cc850343068445385af0b6216b40e6941d07ce330a0e6d32928f907161f59085036a370a0d2c6e503471ad425a41a1a69e229a0ccc451094a13a40d98a1483131154229844282fb50a4621412b81b2053402d41278b621754427879d109a423c3bd92cf01b20efc3d28217031a016a08bc51924a503d659d8d9f17b100ae08b80f5005617241868127025617241868b6482af039c0c0412b8b661754427879d2826322a093c909154d045e08b802a823b16c42d78b26822f17241868115a55e229a07acc850056172418680eb922212bc5c640e39aea367c62940c9a8d62dfa05ac4092851029656f8d75154d025e3d1853680df171c2df9351270e4c4c6b18345030a456431c86e30a4a02bc26f800705263082035c34500cb506c0c24055815642ba015c00100563772022cd7514d100f60e2820a806f0974027804b041500ae0c48583000200dc0158e7101d6477c3e8800f1b7a1664425803c8057062423d85830056171c02281890b0611ec0e680370056038c000917b0dd20ffc035805501e60194093867f099246b45da88070515019639391cd00ca01bc5da944f1c020a2a032d0e921d6168202ad0d126a250e48744037831211ec2c1802b0b8e07cc02a803704ea08246de82230b321bec1eb83cf2876163a01bc02b0312015408e811703e611ec2c1848f01c6000429e80b50dd2019428084f700d6025c09387010992144c01b409787fe1ba4a1d83dd0dca171c29e87270dee34542ab85ab0e5e46841ab824f0c3603240ab406b88f6160c247853d07621c6c9c6806b1ec2055c30f8f6680cb1ba423d85830dca171c1c987010af245e483f8599236a512a02ac1f3031211ec2c1802b0b8e00042e68055212a0f5c1e783d90dd2025c68d943b072202d48d684e126621c9c6e080f3040e1bdc2ab868c80ab11ec2c185c7008b09d46de83af0b321bec1c4944a805700040c4806504b200ac7388dbd007b1bb495783a6805701940cc85c7022e00ac07a80b50a4a09d2015c00101c606640c4806504b204549578183023a03cc2c1848f00aa00ac01e84bf014a01149c680c91ebe3d5c76b8f27101a3d6201ec4d306ea357c15d917106c100ae0008189022a038c0cc806504b203cc0c1805500564abc08e8583091e171c1cd83bd0e0a1c4413b80a50ab600f426985991abe0ad487686470c0e0b9439e895107ca1754426884f10b2422c3ce87ff04aa1cfc2118b571a2631aa032c1990312160c2e3806504ea0ebc29286a528aa4abc2e38eb1098a0c22032c0650312160c00080e3033207340c5917b22b24d4407992af02fa1c6c264812a82fb17340c485830002038c0cc806522f645649a892af01e6062c0e685c702fa04ac25f8da30a4a45e437d8f5f1d220942095c375176a04ac516417da2f6160c38281a50ab63704292915f1b4617da032c1890b0600040cc81cd0b8e425488583d9034251540798183266202d403280558cfe132425e929100a901962e680010b8e06640c4858301c6073484a83cf012e442c0d181a107b251540799331016a01948ee80a502f90196032944f1c522ed418c4065897e029410e8064812f1c1438881a50ab637042cc915f012e1cf2127c2f70052093c3228047056901967ad8eb31ec201947ac42558bea1d1a104c7050e3a15820d2c7050e3a46aa0ccc47b0313173428e811581c63d7203bc07721a103be250898281630acc15c80450161038e000834a813f1c1438e855e8003000404f835b254d032612a8e00814709246e280a3056601c448f80e3041d028e021865f2759)) (q (ReplayFast.packedGroup 6 0x25c2df82a702c6356442987870b62000c195800f07ee061c3a68ead1ac61b4c45381650fae033c6df834d02b22eca0b2cbc702ca2f420c3c5bf00060cac2b883f70e9a3ed46d092b682cb05940ac41638b62000c195800f0b7e4e1c9a88a57082e02f209bcdaf14ed04d61128198812f049c09a85b10ae206940c384170386058c04b828d169204dc0de41638b6215c42e9884f26ea058c63141c38b6215c42e9884f14921e746ba8a7302c720ac3ce85710b6214840b1877b2706139429b41a5830e08940c38135034a15c42d885cf109e1e740de80d30ef609420d2c5710b620664162833314923d0454181a507520f020dec8a716c906664538a76826b000c09a4187800604d42d885710ba6213c3ce800f0106295c069877b17d504d6549838300be0e5a093c5b1000604d40a481870ae2049a0c3c2cf0b6217346d788a10fe600542e741498b62334c0078be4826b34d42d888a7026a003c98b8bc8826b16c44538003262e3232094c249041e05241ca41278ba621348458daf022f089464240e5844a2d9a064c10f15da27c2041cb39001f104c4ff4003801e000c588400f801e0394001840d01920fa404140c980023182041cf45008316bc66e400f801e000c02080e501920aac08b83e91782020c41b8c74822f000c072840d19ba15dc1c540c9a5ba000c5c180e50b66000c06485d4820f0fac2d981bd22d503960018041199d0326427879d28263372041c8590ffe333c27f8c608083000c2e68041010607b4000874d061e358c9898b27158e1b9c3718607000e16bc20986a30f4a1a1ca1740838006010455881ed000228f49ba8ae680ff1d341a24041801e089403f800f082a000c04184f514ba0fe43a686e10fae2ffc5ee80411761020e007807f0002105401e807f255e045a03fc00f0676105403f874d21b901fe0018be9001e0cec0898413255e105412e8eb10d4a0ca471a885c8007003c112807f00062b02040c083154901fe00185b1019201fc00085d5010200042e684131d6210142df90d104b21a940728d5480ff000c6ac88590ffe104c064807f15c650a4586407f9ab221348458d510dda4ccc352908f286a03e400783350c220ca41eb83cf020e0b148458d510dda4ccc352908f286a03e4a1b818b01661ad442e84b5234201fc01441078a464ed2064c1ed024d02be0579454810321643ff884f0f3a02046ba808389fe2ab2040caa51fd62b92035c5bf21a24e1c0359350800b181c37386e311a200142614077882a00f637080768007032401e80010b62003c2ea884f10a620843c3876b0006020c5dd80d50d3604b41ed84ed0d7e03b40408bf1089e19c42c184a88107003c01e8001000616c42ea88530ed61e1c42788210f9a0c0c09a80d51b7e1a6c16f812d07b613bc09486bb0d7e188c04184db020d04d6007803d0002000c20a8135026f0cdc71a41358b621754429876b0f0e213c41080010b9a2e9404488c3025a03e4066818707ee240435d86bf0d4a19c43398dc1177e135c2d2859b0b0611ec27482111c4a113c46384d2800716c42ea88590ffe213c3e6879d0cd6294434d80031c9e2962001c4050e9a3ab452f87d714aa000c52740c98b621754426908b26661a94847943501f200f400085cd026a032486893872872506c07280128193070c0644135807a049e2d881178baa21343a6813701fd03960628dc0819f2ee45d280411785025e52480d516a900f66ac8117019e049c00788590ffe1034295884f10562084426908b012e04d43748dcb28522e9419c83b10e8e228c352806301ca149c01e4135a8522ee204bc113080203a419a90b5023204d404b86e5007a04cc25a826b0651025e19a819901d2082c027852f0b622f7c8ac8577012e36f42288bda826b100416280e9026906661628304822f07b40678be4812f10140748335216a082c348815b012d000e1f6823b07420b741e58002819f356409385b1001e213442c908f0ffe045c205908309fe445429580cf18a216fca3e8c630d2202cc2bb846b08f6066462f40cf81f2062c20082c501d20cd418290b5026a1a44297820b009e36f40e286e50266033a0e2c84d0b6232b465480b30aee11ac0cc4117909a422c0f685b1001e082462e869b26661a9408b9475038a3342104d2dd024d0716426908f016650dc235847b199a0666429881b109e20ac410819881b7036c02d412783da049c0e282091ab216c4427879d04a609560768b3284a7504c6ba8bc2841330dc7ea41c5819235640e1c84d109e2164847879d0ffe420c0e284ff16a903266ac884f0f3a0322093cd59024e070c59c884f0f3a504c5f541c3824e07b45f2412783da003c0938d58837b0fac0e182091b861e6c0de898a824f0cd4162884d109e2164847908b0f3a1ffc093840b21060864295818b038a03e45b990f30dca1ba44778d5106421bb405986b510ba12d46904127824a0c0c4e28b7f024e33420e1d08507d608240e18dc2849f13fc5a9421d87d22cca08bc113022d07b698b800e83b71a6c03787d3262901be2d883008057034411d8e6e801f003c64488a70b5e16cc007802b00de2e620c3c0d51fc904de23d80b282630f5c5ce40a58dd20eb4392400f801e16c405288a7064615ec2bb8c98814b00ac3a6800f0b9a0294000851d030e375409b85b1114e04c209bc5c70b7e) (ReplayFast.packedGroup 6 0x2c9c355816b1dcd02063db8183258603cc06e808115be2a945708ae90d5605ac739408181ba1edc95d86910e9e16ec1e3808106862bbc57c929915e90206553813105ce28aa03bc02b257630cc31c86a30d121a1c307874f0b760202015c7b718664aec31c874f07f21f5c078825700ee060c079811715ce2ac45828b2715ae28f40b5802a822f03c403b80f30f6e045c06e8183154a2b846ab8ae8822f03c403b80dd01e61edc61992bb0c721d3c1fc87d704ae1a8c34586890d0e181c34885bb022e04a2098c74f0b762a84097d2ab024504a61e38225158a2a8455f92991591045e20a85c3078e429408b8d750f36423ca1a80f91fb9045e5548aa3155e19cc11d8e8e80ef01dc078c74f256901ae035808183b24a3c0f885c3264a16ac21e941b23be4cac294406b882a4aa421b8435287244143af832e800f03c4003806b15ca2c6c5798343155a0afc3a5836315861f6c9928a3880d7001c0358ae704e22bda035c00700d62b7c040941f154902063a5836315764c949e58a3080d7001c03588b506960374608406b8e96001c2dd948526260aa437386a30d0e4c941a583c70d36045c815901b0d56114457c40078b7601ac58d8ae50d36020451c80d5000e2ab46ba87a10f0e20943b5812d09da1d2c1e38b1909421afa003c06b15ca020451c8b1b01aa1a6c2dd81f10b861d2ca4283c726262c7436986e31632181c2da8451000e13b42d58823104e208428f882d0f1221d429a812d09461afa040c06b16362b9434d85bb0f6e1d2c58089df155a0f1c58c9299163901ae0978ae7010228f40358ab101a203cc3a58e8c81031edc582874b25422b1c9928ab101021fdc3ce8128825f04c43a58135025d04c69508137023e04c455d4137a54204d45508131826a02043fa908b211e1d2c2dd9435266603e435285c3078e146c098850f0bce0f3c1e9857f10c231f209ac9df00d71d2c03541338b724d92040c40b28ae0202098c7390e7618e43518687098d04be06e91fc81e31d2c0788b108253503c59341218702347a078d3fd01e1045e58c8d2d15e903c62dd811701e2100c3db85bb0e761ce431c84610306100c2dd873b0d223bb47c6823508a236ec57c41178b7603c496084030b761cec39c92c505421c4c7b582ed066202dc8b88a2f15a6045c55140dd81ba03540698aa481bb28ac06e8a30822f103493440838c5a08c201ec18f17d1003e01e80830006337c0078ccf0082020c2b88121081a000c4e88eaf10b21a9435587ff191250a408b412199560f9ca0e8120824f16cc4814117822e318205ec417017900f6093841702524d44868938711fa3ab449a803d22b204bc10f41298006020c66f92af13a22134427908b0f3a36bc5c18cdd1912367c4bb8cab05363182093c0830006337c007c0830082003c5f44121844a3222083ca9101a23182072c18f17c9038e0988e5081470fa43f24097864a01ec8f6928a8107025c20e85b10006039407181251ab200cc17180ed10a621643b587ff1b96020c0518bbb181a0ec44538c430b7e1ba41a2947d114608dc0908d0b0b961f040d5942100f608cc12682b68147356442c87ff1b96214c3b585b127b21a9420e8125006615c4171840d095e16fc374834528563d141cd83c5046e041c0518117883204840ac8d0a81472eac9c480a2820f304c5e48c8b1b26172c290844d09ae4822041c097083a038c0928d59109e1e7492e8003006616c40418107044a2d92083c3030379038e04b85b101c615c42e988590ffe103408394290b6215c40078bbb022e089462141178b62112a071c107012e000c071840d28523192083c0e5012e10342d88003020e15c400785d31d5e213442c86a521161ffc0938dcb25ba04dc52b811714c5049e2d88107001e049c09a8a56824f16c42b885d3109e21643ff879d081a3abc352800f0252372c09382c5066a14240418bab07d626e4100412796ca049c60941298b6215c42254127867e0ec43748128820f2a4c96e85b127b2229c3528c8d066a182c5c3810717d9039604b85b11ab203b442c87ff0bd2314404b80e51ab221643ff85e90b624f643528003083a049401982e317ae229c6e58c7f1832045e090841921cd03d606684e5052d039604b800301ca03d45418571022e049c1f48c50824f16c42f04117a5ba045c1f58b72822f16c42b885e081eb32bc072c5e901c71ff43f98d58812f000c0938097006615c42d8800f0266038c1ae80f51ab22134427885310621f3441087870ed61ba408b89470d22058c0a48c5d0d7e03546df84ef09da0b7c68585931b6a236a071c1330006049c04b80330ae216c40aa8d59109e214c3ce87cd0f0e038c07281f1080a317406a8dbf02ca05246538c2308321a6c1f6842f05c21a9415e8d0b07c6467c8f641658b62058e4538c8482ab16c400780f594da296434d8dbb044a29e2072c79d0b62003c07280f4826716c40018097022e07c420081550292229c64282c50832048468590f702b204cc2df821282b30b1425b41558006049c04b80330ae216c408b81f10292229c64282c5083204846858119251624540aa80130d9201ec4a3832f0d221a9421741178b62049c04b8a8d02b2229c08b40e58b62229c07241598006049c04b80330b6215c42e9884f0f3a003c12340bd8b7e4e1c05e9350819f056c68d4097824e)))) (q (q (q (ReplayFast.packedGroup 6 0x4942ea884d109e423c3ce875d1916420c10c8109210905ce1038bcb10762cd20a5c09d02e6052c0bd410982124d920a5c14b02fa310c08f8c8882fb081c0518b5082f7081c5e580ed176d05ce9ad80c68247161c18b40ab81560274091817300be2f2c5298bd1166a15a41f58bcf144e344a091c0ab070a031a055c09d02f602ac1038123188a3f9c5a841238baa21643ff84ff024629e2055c09d02f6031c62181790dd2073410589470472033434882df0f9a1fdc055417b97962edc5e885af01d905ce5b28feb190905962d78f44829732445b38311188904c62c89428815702ac642411187d216bc8b540ab89fe310a04ec09d015604446928c8482474dd45b34111813a031e0078af0813b031c69a80c7029602ac6d788a10fe605940918c53013a2dd42d987e1022205242e78cb901ce15bc0988cb282cb052c055800f1601031e06380ab0296349465341598b661e12091c411024632d2063c14b0156056406388fd0229031e055814b02b2031c0078b0515c20d0c554416384564a4413f4159914e16bc65b414b829602ac4888d2526b62e342d88daf11421fcc0ce8b8f0b9e15a45c841578ad215bc67541558b5e229a0a5c0ab001e390c085cdaf11421fcc6ac8b1a813b0c546b4849d02e2166c04e40a19a6e0f644fc8d3b02160282091c6ab0d3642fa090c5691565036e1f49406815702ac09180db024224241bd8b6282430e14206814b16c9036e204814b0242229c2d7837b16f102ae09180ab01b64d6c4848b51032a03b20a5c5b328b9048e007812315e104a62d78af88247003c09088a70b5e2c1a055c0ab02431ba46dd8691128e045206dc0db1881046e42c87ff1c9d036e07685af190102ae453941d0b5e0fa462c408583d20e34395407b9f5e383c0e08ee480ab3b8476781bb1bc9008e06d84030246046c0f98055058a0cd4284810f0832021487b8023064a484407380ab0cce099c03d84b5044e04842cb944a80ab046c69a80550362052c06d935f25ba335488b81548237036c08d834102464afc3a6811b82ae048c02a81b101b6046c094815926bd04a608d80550252015466a841302a905663748335058a100c12490af076228a40739441069e06020abc14b00aa06c49af811b025206c49af8cd503fa323a0aacb89124233920a5c12300aa06c406d833f0dd20ec45148d93041e0d54074815682532fe45a28c07081a2482091c20319aa015408d840d19622e2467085b91ca5015606d80072606015208dd2dd01b50286050817e814f077c053864081c70eb41fc86e10dd2038a082c74d253d036e06d811b020a0cec14c41058236036c756810519c1046e10180db99aa036c6704109829a05a402d40db98ce036c08f8b8881b71a6c06d822521a2033435b8c8e81b7103420e8055024a50a43fa87f7211e422c4108bef266a1a6c69e9437286a35444f18ce7031606343768dbd19ca336c06d923a820b04a45c44037880a16fc98e803681e305240508162819f02a408d405580aa3382064c335058a032204ec0e902120b640cd80ca80ab335400380f1020a0154112809d17de4b745c483eb07360cd4162840d1bb6033c212409d844a2fbc18192dd024a02745c44055820a4b74091839b00aa2fbc6ed86e9241a052669b89f907b2065c0cd817f0156042a091d2dd081a2e241f584210fea422ca084055824a0152082c105024502760f7809c820b1034868935b019a376c63381052766353a082cc67185632c434d84dc81e3001c078810525ba2e240898165019a0552082c1050247048c5c44105a1a24d449ad81050292098a078c00702b203c419f92dd014e052c5ea816393f204440cb819b015605020a5c33f081a1aac7b2814b019a039c070816305a62d120b1c5b908b103c607890d126a24e1c0b880cd01be058c0d68bd482c710e40d68bc482b3001c0b180a725ba0564647416381e243449ad80cd191e507421c83e718b504ce0c485368257392ca1a40cf8fea1fdc879879d019d02761f5840d03ae1fdc3ae816280ab103402a83eb084a50743fa87f71356423c3ce9437043204cc0958c3c80ab10345a78b710d56507499a81fd0786227c3ec830b0502099200fc6e9013a015400f8a2882cb0fac2dc840d0f21058e1f585b9081a075c800817d13261fd406c814d211e016c10c401f803e04d20acc40d0d56507499a81fd07860fac1f3889f07362df43ec944d25ed03c60789357283903c662780f116e103264f88419021e065c0cd80c90156055202ac335058a01520aac0a7067205020a4c09b26c5050e0548214826f14642c681ea826b05cc0bd8012826314640a140cf987a0f5c0674055813a0152097c2c7021504a66338343191d048e08f8c66822f08b411787ea81e30d0c08f8c96818716f49a0406ba51e30cc95d86390e9e16ec1fc8d550c0e1a8c06180c50c1e1a1c035400b86a6002a06ec5bb025d0206845908f21e623bc18f933680ef1ee4122402ba1364c1a003cb17000e01dc015831b0e9e16ec96187b701022bdc5588a3d160a2c9ca07879b211e2e840978ac6810301dc9618a3700560c6c3a785bb2556048c61992bb07f2170c1e391750bd60a8438980b9067a0bb46f1917115462b3c1438ab880ef1d3c95d802b251e0bcc1be402ba57630cc31c86a30d0e1edc01580770306020457b8ab1160a) (ReplayFast.packedGroup 6 0x1fc2e9884f0f3a05e45c780db18d905e608881d50ba6213c3ce807f021205960888b7e8213036c084415fa11e422c098c2d7286d044608892af1fce028e95780a307ce1f92051c07f01462d4a093c40b02610446052807f0222049c0af8bc306222ffa0afd40f0f3a1fdc4278e4f1ab22f02093c0a502e60952088cbb917ba047c59b40d7881a5142030c061255e159c03f85d3109e1e7406b80db18da0426a078c5281b735d40c38cef02d632d206bcb7f00c3159c03092af0816036c2b380a5024e035a030d2af0ace029403041018896016a06dc3e722d5035e03f8b7916a6044459b40b5815a19fc15b90df09a5014e20c81f326a216fc2028d550596014c1f140a5814a02d412c937f21a210142df8d55018a50e49a88171270e08940f9807f0b9605bc42b8181250207440e7860722ca1b2c2cf920522221c9a05ac2f1014b029405a8d2519a102d64848b85014b16bc05a80a526e6503a05ac0b51a4a2dfa05ac225013a029e20683e702c90296112809c80ff029c2d785b30b5a036c1ae80d7013a029405f807f1786038c0bc820b039a033411c80b517e9038e1388b3a814f0d7406b80a701c615a405f935b0202036c04e80a502122fd2080c35d017e0ecc06b80a70a7a02940af85670895002e2078e1d03224db4080800b27ed036e05f935b06ba035c05280db033616cc2d78b5d04e207520cdc19b06ba035c05380a501b6112c2b4827119a1066e1ae80d7014e038c2b48b5d06ba035c05380e301b614f4052941f0335038e1ae80d70896029206dc35d017e0ecc06b80a70a7a057c2b380e301b5057e3a68e510dd21c9439582050c0e1a8c30786f881b7036c957835d01ae02942e9884f0f3a43bc5488d7502bd036e957835d01ae0294053819d0ad2036a0cec76f14e5036e957835d01ae029487784af14e102d605a93b301b5057e8778a4880171bbc0054029859a00a2091c1e903be159c80140d7817e4d6c06b40e988f64fe206bc22501ae2eec074856701ae057c5ae85690aea2d7c5ac812316b611ec5ab8d590bfe21320afc0e901ae057c632856918c5066e636856918dd057e2d980e901ae048c0af85d5081602fc426884f211e1e7410b90850316056c1bf415f98da15d46348c6b1ab211ec14140e981ae2d542d985d310b21ffc10d80bf0b66174c4278821109a423c06b815f18ba261c6318c65211239442098d331d5e50dca1a819114d603a43488c610dde1bc4353819301f60624276415f817e16cc2e9884d01ae31742c3807f0b32165c6ad40d7844a035c0b9815f024603b459d415f844a035c0b9815f07e250ca0afc0d7044a048c1888bf282473b2405f40d781ae048c5c285af08160fa4a14916b0fea15a42ba908f2116420c0c58d510dda2e1c6de8b808247035c05f83b3081650a40938e4d0fea159c0ad812281af035c0af417b9722066c5c5415f817e3b245bf40d781ae02fc1889375153e422467740d781ae15d42b48567017e0c449ba815f211206740d08ce882bf2a4c54c86e9017e0ecc2e68e5100fe1d342cd87250e561bb48da942f2565035e1f885b326f2174c427879d28e6514c06b815f0ba62134847884f03de0c0c209875d00b50186206817a8017174c427884d03de38749b6875d0fd6018400541a18226066a0ceccf10ad233ba0cdc5190529016ea1b805b286905fe13d82c2820f16bc452852123b503a60698106817f06741ae811500ae0cd416280bf001e05fc0cd80e9215e082c08e815b03422c4c2b488a50a42213c4158b0d0a6e2b040d28e2f08a203e4587831d0d4a146499b41a180062c5205fc19d06ba0a6c08a4057801e05fc1ae8115033a0a6c02f86e903364d448688947023a2c4c0ad8175019a030434885d50ad214840d08057109e20844158b0d0a6e18ac56081a50356445427784550322236405f84d9088a4f4437886ef087d066e0cd8ac083572c4c2098a22833b0d7408a817f288a003c0ce800f161a06946ac88590ffe13fc57141a5801e2c420cecac715862aec2d880ec83372c347f58aaa833316cc2d88ab0832f4f8c4274195836a0e720c3c3f10b6607fa0c0c5bf10ae251a0bfc35d044a04520a5c6010bfa1be208ac0ab014e003c08a84af164d04562d780c78ad2112a053c0ab0296045405380c7095e05f2053c0ab095e0274055814b022a05fc0c08c7707560fcc9ad8b9b09721dbc54983f10b6607bc3558daf1c9248e444e835103161e746fd80a6830304540be417f895e30020bec00f165105ee85e8127043905ce2d985af1681052e08a80ab029612e4453414b8dd24d6c4a393290295048e8478dd121050456055809d022a000c2e686e907fe048c1c281cd0b7e05e44a3863d0422181c35191df22ca137c6e040218d5600820a5c00f163d0426a0f8b40818f4c0c02f40ab814a31fa017c455005e14da052c0c7013a02ac27880e30296312c08480a526ea29fa0a5c14b01c70414071414b8212029475683b3029616cc3a68e5100fe1ba434885970b3603cc9ba85d5189221349e882230dda12ec751936b0e4612c4623414b94d20c4453e40a59d5a0ecc2e68b6d0e9a394403f86e9082616bc30385970b3645949e887a50dda03e405287230a22163485283b50a3904265db8ead166a0c445e740ab818e0274055814b1a9205cc6428d49040e2d941f5840b03de)) (q (ReplayFast.packedGroup 6 0x4261f784c081e3039c00580f117c9039e07382730209039e206810507d63c12050c14901ce0282083c5b312ad01862d98060820b002c981800b25ba2dfc94d80251706041425780aa820b04145c18b730b623564426800b222a03e416283352116423c1d986e9003e4f649e890f311de1a9437683d710ba346c05a93df0b3e04d4a25918d04d612d2082c00b011e2ce2080c569020d00be2da802e81ff000c0be40f3823a001a077c00f033103763a680dc81c302ac64140cf85a2002a064c35d022902d6070812e801f06c400740838dee054201dc03b0105023e064809c8037423c0f78413286a05fc3f5400b8016006c63140858b66174c426908f0201006e00d808f0109006e005808500360ee41fb843100fe1d3401b90d12626369c9808105048604e4348840704de08ac9668c0a80df0fbc0374085801616bc05a80cf003601fc6d3841501de0214079876f16a203dc62340f3948603dc53740ef8036369c20383b916aa0fbc03781090ace15d40c581e70152317a067c01b00fe369c20a80ab095e315a05ac00b014a2eea056c6a50119023e03f801b0e9a173404792e8811b13846e0400b811a002c00d807f010b023c3a6858d07720fe46d38843082a02b4863867f2102021415b87cb22a5023e3a6858d07720fe401b90d1267e4c4c42184151bc202d2037c5af02d601ba046c00b00361d3407f4041811a19cc253400b8082002c00d83f7077210c42b3807f26021d34082935121a20aa41218263027204f413781e702c6067c03e84cf1869010602080ef011e006c1dc81ef00fe0fe43a6810508624a5c1f68f3d1efa08ec1af8e4918290106005857501de0104047801b077201fc1fc8da70e9a04142188407252e4ef407980a9019e08ac0c58b4902135204a0740f39e7a08ec61240ef814a2fac020808f0016159c2ba801b07f2029403f83b90e9a04142189297271a03bc054822b175503be9908bae8083023c00d800b014a01fc1fc874d020a4a5c02093211869023e005808f0016159c00d83b900fe0fe43a6810508624a5c9c68f7d1e7a3d5413c8c18811f006c082801b0772029403f83f90e9a10c494b8041186a3df479e8279050a4da2037c1970ba501868798d468017002c00d874d0b0e3ed2005c07f00360184005808f07da434406685b10d36076c03785cf0fa6213c26e8821105613bc2c9935102b60fe41dc874d020a10c46b1832d1829023e86880cd0b621a6c2e7884f104213bc2c985cf109e20ac9a8815b0e9a358c1968cac80c3002c00d935121a2098c04d807f07ee0ee43a681050862090c1378163184d01061dc81430b1a02a43e581e7029e06ba005c01b07f202940d8807f0772369c3a681050862101c94b8d991f6a3df479e858d0082002c1b5836d1dda3f343e59265237a1c4c1368f8d1c2e3ef40778f54801702ac5b982bf0b660fc42e9884f0f3a07fc6578cad02d2002a020c17317ae174c1af823b109e518c5d340318a3a069a00dc03118ba023c34d80a50062006c020808f0b620184019931100fe0aa407985d5109e2084426908b211e173427784d7286a0be499940f38b622f645fa869b0baa12ec4278bf10f9a0e1c26e8bac81bf12cc6ac40618062334403088a5109a423c42788210ad2006c018808f008207bc06f807f006e16c434d923b09da13bc07984d909b616340848533082634bc18e86a9286e1bbc0c88193028e3fdc7fa8ff282132294427882b0ad214842d8853708aa114c41084ef09b2136c452884d211e15a47988229082634bc18e86a9286e1bbc21f819103261112079c0311999037e2d880d5153622942b48521109a213c41580f50fd9018601880a517c90106047801b26a24344131815b055203340188cd100c20104666408f999e00c6018808f01be256403f8c5081bf00c4630408f806202945e0807f011e2ee2030c09b026d01062d884510aea47a4410882b144100c600d8041006201842c3840b0b9a13fc3fa908f2116420c10c818b01f24c1c2ff86ed08f64dbca24933280c3161c1f49351270e434406f82630626026c0f3839b1b861fd424385fe808300c402084cb01d901061f48a050082049c2e984ff02be1fd2018c0a509ea03b200dc16500c200c407c80a500fe006c5de8c53025631b200dc16500c200c407c80a500fe056400d8a591536509c034401b814a00c4030816501f2044c00d40218b661e942ea840f109e1e74071401b8042104c10c87a70f561e743ec801b01c500860108bca81c702aca078c9280c3242403040a39b5e02aa030c03101f201fc030840b0432423c3fa80a280c30294030811114810186030803101f2102c10c908f0fea01fc051d451049d018605280311666038c0898b3480630184051803100fe03cc5368c6b04fa314a079d37506222a6204ac89d0f4e213c09885d28063028c05285cd00c206c403f8a4b16ea2d5c59d80f3171a16c406a85d51cd6213c42980fd0f9a20843c3876b14962e3406a8e8d1cfe0fb448d851d0d360e9411f848f025a137474286bf0d760b7c27682c100620254396864912561dcc74486d50881028e48480a50212028c088cb3f07922cca084c061148651e407640dba11e07bc209811700b501860888061014a036c0848b8f18da0c44677410983aa01fc0bc9373021105e62b4857502f62cea06dc11103aa) (ReplayFast.packedGroup 6 0x483400f80351a3628a409181e3049601c4900400b89222dfa001c021000600d400a85b300160094544800f26ea316402f8d390ae22f7c6928b06804b000c2bb8569008a017c02b937515c1003e4848cb68017003c00580150b66000c01a805726ea24245708b011a7201ba005c015006a002c1628025082a0ccc0308035000608945eb4025800600544848ca6802b00145b98003804200543a6803507f21f5c0128069010200140c18003011e017c2e680271526025c0b08577010631ea04bd37515d5023e2b885690bde28fa040c069004a001404d800f012e2ad2034c069002b008400a890901010056012808f002a0094022856919a1023e002808f000a01142b48b8e802b173400a8001013a15dc54d937518d9027651c937515c9026e2b88120811f2ab42bb8b8e804b00840124081800a029c5c24025800a4abc2e988590ffe035c00292af0ba6213c3ce800f004a01a45558a3704fa2c42034c3f9006a10540058333278100960508068800b003c0028025023a103405f8df115fd01be1128abe800b01bc0928025080a16fc05f81f1006a2c3420a874d267a358c002874d254e00d2012c025010200d40058067070a2f5a040c081081a00d400580671bea2fa2040c0350016019c24c8be4804b01bc28b8045012a20ac41081ef011e00949e893d9222a175437886ef0d4e03f407d884d211e057ca1b81910a8a1fb4022800b070a32ac4d780811959023e02280951056208420981ef001600d49e88d390baa1e9475886f10dde2714667884d01fa03ec353908f02be50dc0c885450fda01146688081831203d404d810080df008451b800b00de0e14541406f80de4c2c012406f80164bfc54640458016007c02f4035801e00d4040808f008a34d4051809d00de017a04ec0a515be4dd4553406f811e011401a8d25010200d404e8aa700de2be2051c0351a6a020453b4045811e02041038035013a1754427879d004a0112047c035017a020401a80a9013a2bcc09480248103003c047808112220554559408f806a34940408035013a497c0754081806a02f401a809d24be02a40854035804200d404084f50baa213484580a309ea00940078daf157a2f3c5e5800b04fa4bfc59a4081806a294c6d788a10fe6020402f800b145a20dc52f4081806a294c6d788a10fe6229452f4035806a4f2c0558097001e104c0408c9d15ee002c04792ff193601bc5b5408f815632449a58df0810302ac04b827d01020cac5b740819ab221348479437082616c43d280fb01fa3ac46978651015609f400781ef0dde057c0c885452412136405988d3010237c420285bf011e1d3439c8af90da6062408040b381f603f40558959016a002c06781ef0b623564426815f2412136484794370322213c41580ab04fa4bfc5b68907016502d606781ef0b623564426815f2412136484794370322213c41580ab133a324c059c1890a6e04040b6836706e2006a01ac097152607bc05988b114fa104c6ac85b10f4a34bc758884d109e1bbc37886a7211e057c4159437032606442a2920909b6040c3be842d08821a5c22b80df006a14dc53f40b3812e2a4c98584af089615a454f406f8ad201ba054c37b001502865bf89b1199d026e369829f09d9025e0018001001501a60348a9a80af015c51a408582e207cc2e5816f05de0b54062885681070fe41ae82d104764a5c769404581c62d9a010c021262e003c00f808501e62c4c0638af08043007c0078b0d0042104c00f80bf0006003c0228b0516520f9c212805b8fea1ff40af8a9c808b007c05f800f15fe2564010c01f001e2b0469a801f001e00840228ac71586356496e811b15750116112805b0043007c0078ac1003e03bc05f800f004201145808aa9160a047c570828f0c29011600f800f161a007c0228083001e025c2068e4d02d62c9a04bc01f001e3564427879d1aea2b8a041c0ef001e03b45524045866a106408781f3003e000c0228d0a8043003c00f8021001e007c041808f963612bc57940858006003c57d84af01fd020e00f80ef0049020655884af154d016e00f80c900064d4420f910913f1011616280968043032404e8abe803f002c981800b00420cd40898045015214640a280cd011e104c010800b058a0cd405081050b661754758884d00b61a9400f808080b716cc427879d0956329a022c0450dd2002c010801f0766023c08285b30baa2134845908f066a044c05a82c508263ac408388ef0d4a0f5ca20885d11ca4f7c09a947d01360bd40a04045811e04142d980a100421754427879d060607e409281d3008a03dc6534045909e1e74426908f0b6627cc6778cb7095650540ae80d900b500860478413014204142d9800b080617540108d2f1d62021442680f90dda1a942c385c70166356c8478da90106121c2cc85230aaa48140ee84b5008a1cf409f871103cd0216050808f020a16cc09285d5109a423ca1b85b30baa213c3ce884d21164cd49e880ab133a32542a19415095606440b380848143023c08283eb0b6604942ea884d109e423c3ce908326ca42140a680350692036a047c0e7011e2fd400580f1066a2f2c6d788a10fe6227c3b586ab020a16cc21d85cf0d7a2fc42b48671015214640748bf6811f002c0788335020a023c05087e10a3204242d98c85022233b467a8575089504462d981570895))) (q (q (ReplayFast.packedGroup 6 0x2740408061000a16fc9a8938722b2023c0578275013e13cc7b8400583620012004c74d024a0024035c06b013900263a685bf07ee1ce40048da1263202e2067c5210ada0ab2066ce030e3e382a065cf0901523c0203ccbeb281e012a00dc01b254605d403c404980924a3a032d101268d0126024851b00c903268178e3b016a40e2063c0271f0103167078f8701563e52060c0c11c11030e7b78f6d01523dd202fc6c70e450016002801b00121d340078005003600243a68061084e1fdc3ce805e80c3018400740c19f4202d47c040bf817e381470680a91c0d02fe05f8f8501563e4a05fc0ad016a3dfa05ec5870561001e27c80068007127c00140bb8ce6000a05ac4a1000502ce2b98002815b126c00140ab892a000a054c4930005029e2378002814b11b400140a38946000a045c7b7014101fe2de88930086212a030c061006101de2ef85d924d5016e05e80c3035101560458002804b0784012403f800a006a01ac4d10b2a000a013c4510005009602a8000802b11240ca80748007016c3a5805b258200545c08003199a016c3a78a8f004a4a9c66b80dd190e034c1738be6804b2a3c00a8b8118be03440018ccd00b61d3c8fe40158006333402d92bb186618e403f805b0006333494780cd017a2f9c3a78a8f254e0b9c6434003951e016c66b841d081a49a45c0836300062f9c00a80248007000c02d401599ae273402d840d083a146c54792691702000c587803518be50a41f4869b01aa1fd43fb87fb2126423c84587cd0fbe20843c3876b286e38ac6a88015074a13b46df812d0d7e063431183cb007e06cc0dc802704f60ddc03b403580b6146c547840d19ae49a45c0874b27f90096587805b004a0e7c01a402580b6009401ac7b7195100965f38b0f00b60f9c7f8802519b100be017803507d600a2017c3e707de00ba01ec03d19bd01861cf80608143001400f801a80bf018c92e805e813b002400d40258b8215fc012409b9e16026c70740719ade01c204dc1b31dc9025e45a8004812b146c002405580aa02540d981c11e0d025670581b71bed00ae206802a811f14940c2408d8b8a02162dd82a481071edc0c240818e9a002203fc6a30b864cec26f860f0b764aec1fc81f1251e44142d5941b0a9a08ca03cc7b72592515203ac4491bee06fc76740719aa6343c0d98d66800f13cc2d540018002001a037c001233901a60008acc80cf0004647406380022e22030c0011961017e0008ce080b7000466d405780023402029c0011689012e0008be2808b00045fc40418002331a01bc001161500d60008cba8063000458b402f80022e4a014c00116f9009e32586c110d236aa001c5bd214e000a012c5bb05d1002e2dd800a804701cc246401f800202ea002c0010045000e01080030656161c00f85bf080a09644ee80051aaa00045fc841319e631c434d80ad217d0016001832b26fe00149be402180060cac2c382eb003e00840008003065609649bf840d080a16fc21287f50ff63554845876b011a1a949998bc5095a300a010c0010cb1007e001832b0a5e000c195801f093a04646d4831304be004a00fc003065614bc001832b00f2007c2c3807521a1007e001832b093a161c20082db06264fc49b785fb041a121c0bb81710195002600081fa80074d6c00192c70e96000e0008cb100123b240014009801e000c004805300022fbc000801b07ce278c63384ff21261fd43fb80fd01f6423c84587cd286e354499981910de21bbc353823d0002338400ac0d50d360b7a004c0010006019c5f780010006003c00d81fb0b7e084c1f390931a9a03e43fa87fb211e422c0af878710361daca1b8d51266608dc0c585470dda1a9400a801f1bb630ac0208cdb0b1a008438890d1128e033434882f3025a002435f40218e4e40d4371872d08fa00a200fc40506620eec59585b705664b2c39680c104d20d6429d4015800604642df82130a7a005419883bb0652018c13482910a7e00c40b881e48037000454a401584b6012c0bb820a801f000466a400b8e960772001d3050006002c9ad80e08017003c29e837b0015003e001935b00022f8c9e58a8a800b0f3c882400380060904001853d000a002e86884050b7e3554062910528724d440b8938703e2172c042816f0b56251c8d281d10d9614a43038727231e1d4c018400586f6000e0018005260a00041f38bd5150246cc21290930fea1fdc3fd80fd01f6423c8458787042e06440af93070de21bbc2a293110002422c54093330d4e10743e683e7001e002c651400f800226ac1ae834b006e313c11e82df0a0a3f6a005c001105626ac1688c9f0b6a0624096927b0a6e00bc1b3801a800b4c14000800317de00041f38a0b1529000e00192c9000600041ae820280074c140008bf919e6325c0f7841326a24cd467b815b113a228496685210b6a20ac3ee869109c60d1a000c035044a00140008909000602fc03f803509222f92000c0051fd6000c05f80450b6602543ce841300fe00d4248801f00022a3466792630766056c75887a51a36048c35280f906aa092c03881af001d00160028b39006a0014001807f017e01140058413003e2e0c52489130b6235649e88095109a016c9ec9115084e1bc4377882b211e057c35286a701f203f407d839b286e062c0c88545001e056c0998b84801f000c03f80bf0dd2) (ReplayFast.packedGroup 6 0x1c2c0268095003e015401080050006022405b83b700660c9c77e400380021c5c38f801f000602fa002c095003e000438f8039017e1c5c001d10300b9000601480250036000c0108001000a007c02a8009003a003c00b8014803b000404a8033031e01cc02484fd22162fac01e80e5004e2ce200ac009004a006c00180210002005400e800f9afe06e46874009801e00ac00f802500120084000801b019206e4704402b803e01540018025003600840008009000a00b401e8097005500b6011860900a607cc11089f90a060da433e402b8066063c0638bea804b00a400f800300a645fc2a780211ade16ac2708025003e008402a80971365009600f8021000601948be803100aa01f44308001056e00940a7804f0025006e00180210002007c02a801b230a217c015802d03e2418c03a402b803e0154001885f230a0084015802f20c600ea016c01b0e32014c02080178006007c02a885f002e461438980210002025400a84f3000e418c20f80770d9e0ff46aa92df06c9006e00180210002002400f801b005a00546b3801d805e015c01b805509e6001c03b81530d96017a00dc003003e01540108073003a0254017945b016e11fc02d82a30022006c9098006803b012c78e400380b2025401080010012007c001801d017e030c0da807f28b6010c00c8078803b001402a80950066008400080030e261c1c02685471ede06d40238edc800702540018009003e00847808f030156032c6fb80b7055e3bf2001c0030012007c00e8035017e1c4c023400380a2008400f80090002007401a80bf0e26001402a80950066018c0df8e131c0e381405280a70e0e0134360836f237e220c87e81a3110a1d9c43e909f0a6618ac0108001037e1c4c00f806704ee0e8c02289f300061a4c08640678b5202646fe80871bfd014600f8009003a00d405f85671eda3dbc05580cc8073007c02a8038806b0154010801f012a26ca00ec021003e015401a8097223e020400e4035801200d438980210076011e010808b00ce060a022c6310d0201843034009803e01540108eb9008a002400088b30029011600f829d0042007c022809500ae011c75c805500a2245400a800080a3011401b801f00aa119c851814b0e45011e023806c808b0084022804700a200ea022c01f08c5006e0f981a907aa0f7c1c78d671aa635dc4578d7e801300742314005a5c6011404b800900360014010800101162c840c18da100d5002600492e280b702dc039918510c202c2004c01f004202dc00d8379067a0cdc86b80530011006e02a801f0036025c01c401b8042016c002801b030600ea031cedb1dba02ac6f2400587f200140228055004210d420b81a8803701540108e430351001602280b900ae02540108001003e0de40348005016e435c19e8009803e015403780630dce181c3518023046500160228021000202e404a801500f6002400d8da1000901ee0108001002a022c0c140698172025420a8337263e10d405b83f3010901966b7808c80b3014c041403b800200960128e08806301540188021122a118a018c09722760302016cdf91e3602d478b40259dbe06fc7b840038006383c0128f95015a3eda012c29d018a000e7078fc3004a000c7d180371f5d003e38c800e804b00ec0168d8d00f613cc7c38db1056212140348059053a009403280310e4101666c68db108ca13f4279806924e63ae414e90731d4e3bec7fc8ecd20f63c8c0a681c1045201641b9844680f74134016829d20d900ee0168e45053a398a016c02d1c8a00ec6d88e66807701ec01d8fc1004b156475c802480771b042328e2300f6396c75c8df30a6202ec01d407b8562154c75c809b011d00b67c3807b056200b42a98eb9013501ee7c3802d1d7201ea016c0a3011e419c2328ff3051211947f992731d4a13f475c8ecb1b623be4016809120e9023e05e8000811b00bc02b917f09e6024a044c0972329009e01380ce810b060c00a407f9dc63b740548eda80e301c4000404988fe04ec008807e807f014c014803e800b01240024083810a001202dc05b000901fe03f800480ef01dc0024081811a001203cc0830009002e005800480bb0174002406f98660012034cc2d0009019ea42800480c74aec0024061a5e2001202bc5d9000901562bf800480a7170c002404b8e960012022c751000901062f68004807f17ac00240378bca0012018c5e3000900be2ef8004805716f400240298b760012010c58b0009007e2c48004801f45d4002c03f0102003c0028031024a007c0508021083a00bc20684250fea422c6d7822500cd007e0508005024a007c025806907ce00840298d4d0fee1e7403c401f803e0014000401f824a102c00f83e7084a1fdc3ce80a10042018c934940f00ad007e20581250142001401b8021005249a4020400580564d4400f800480570204015801f03620182015c1250102027c04e808f070600ac3ca8797211e1fe42138e2b008900ae04f815b0102007c092809d011e0e0c02a81c70396063c2a1804b008a0f9c01540558112049404e808f0706056c02a81b1013e01bc0d48eff03921c1438d87110ada01347848f0d0c961b04068405580aa02cc0e5409f813e06c400f808100c2003c21387f5211602ba068c61f22924e6a057cdaf1a16019a04fc1b1003e023c48a9158811f171c00f81b1024a)) (q (ReplayFast.packedGroup 2 0x6424680610c0e0172002c01f005e000c01080550002001402b8009001a001c90984890016015400f8057005e000c00480210002001400680070a52183c30087170d460172006c1f703e207d40389063002500262798011001a484c6be85aa800b00bc04a8089004611fc30480111afa14a400340038002) (ReplayFast.packedGroup 1 0x9600fc02c80010e2e0184002800309f613f400f805510c200bc04a80010e2e0a8403783cf07a626ea002c00300021c5c00f8055000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29402 : (runProg 6 (evenMask 217) (s29402,get4 s29402 0) p29402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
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
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h27 h40 h47 h56 h63 h64 h80 h91 h102 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s29402 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R (R Z7570 u24 24) u40 40),(R u1 Z3 1)⟩,⟨(R Z695 u16 16),Z4534,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5279 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z141,Z3847,Z141,Z141⟩,⟨Z998,Z4821,Z998,Z998⟩,⟨Z1799,(R Z5514 u106 106),Z1799,Z1799⟩,⟨(R Z2677 u120 120),(R (R Z6939 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z314,Z4128,Z314,Z314⟩,⟨Z1147,Z4980,Z1147,Z1147⟩,⟨(R u103 Z2013 103),(R (R Z5797 u102 102) u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z3083 124),(R (R Z7297 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z507 u106 106),Z4314,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1342,(R (R Z5128 u27 27) u91 91),Z1342,Z1342⟩,⟨Z2275,(R (R Z6309 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3390,(R (R (R Z7445 u16 16) u40 40) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,(R (R (R Z7666 u24 24) u40 40) u64 64),(R u65 Z29 65)⟩,⟨(R Z772 u80 80),(R Z4652 u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5347,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2525 49),Z6800,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z178,Z3885,Z178,Z178⟩,⟨Z1026,Z4904,Z1026,Z1026⟩,⟨Z1834,(R Z5566 u106 106),Z1834,Z1834⟩,⟨(R u126 Z2778 126),(R Z7009 u40 40),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u103 Z346 103),Z4150,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1192,Z5007,Z1192,Z1192⟩,⟨(R u45 Z2084 45),Z6014,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3099 124),(R Z7382 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z551,Z4381,Z551,Z551⟩,⟨Z1427,(R Z5173 u106 106),Z1427,Z1427⟩,⟨(R u109 Z2319 109),Z6362,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3455,(R (R (R Z7462 u16 16) u40 40) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R Z7726 u64 64),(R u65 Z62 65)⟩,⟨Z905,Z4751,Z905,Z905⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5418,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6840 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4022 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1051 29),(R (R Z4925 u27 27) u91 91),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1859,Z5611,Z1859,Z1859⟩,⟨(R u49 Z2895 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z400 u80 80),Z4200,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1241,(R Z5066 u106 106),Z1241,Z1241⟩,⟨Z2198,Z6114,Z2198,Z2198⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7412 u16 16) u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z580,Z4448,Z580,Z580⟩,⟨(R u29 Z1469 29),(R Z5213 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2409 109),Z6534,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3501,(R (R Z7481 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3773,Z7777,(R u1 Z99 1)⟩,⟨(R Z957 u27 27),Z4785,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R Z5445 u27 27) u91 91) u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2604 113),(R Z6868 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z276,Z4078,Z276,Z276⟩,⟨(R Z1119 u24 24),Z4953,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z5675 u27 27) u91 91) u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7195 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z471,Z4231,Z471,Z471⟩,⟨Z1310,Z5097,Z1310,Z1310⟩,⟨Z2239,Z6210,Z2239,Z2239⟩,⟨Z3325,(R (R (R Z7428 u16 16) u24 24) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4492 u27 27) u91 91),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1496 93),Z5241,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2473,Z6694,Z2473,Z2473⟩,⟨Z3566,Z7512,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R Z7587 u64 64),(R u1 Z12 1)⟩,⟨(R Z718 u80 80),(R Z4563 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1555 29),Z5298,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z158,Z3854,Z158,Z158⟩,⟨Z1005,(R Z4831 u106 106),Z1005,Z1005⟩,⟨(R u103 Z1810 103),(R (R (R Z5523 u27 27) u91 91) u102 102),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2713 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z328,Z4134,Z328,Z328⟩,⟨Z1167,Z4985,Z1167,Z1167⟩,⟨(R u103 Z2023 103),Z5958,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u124 Z3087 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4322 u27 27) u91 91),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1348,(R (R Z5133 u27 27) u91 91),Z1348,Z1348⟩,⟨(R u124 Z2285 124),(R (R Z6322 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3399,(R (R Z7450 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R (R Z7681 u24 24) u64 64),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4676,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5357 u27 27) u91 91),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2529 49),(R Z6806 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z185,Z3983,Z185,Z185⟩,⟨Z1030,Z4908,Z1030,Z1030⟩,⟨Z1845,(R (R Z5588 u27 27) u91 91),Z1845,Z1845⟩,⟨(R u63 (R u56 Z2792 56) 63),(R Z7030 u64 64),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z4156 u102 102),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1197,(R Z5023 u102 102),Z1197,Z1197⟩,⟨(R Z2133 u106 106),Z6046,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3103 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z561 u91 91),Z4400,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1450,Z5195,Z1450,Z1450⟩,⟨(R u109 Z2326 109),Z6386,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3463,(R (R (R Z7466 u16 16) u40 40) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R Z7741 u40 40),(R u65 Z66 65)⟩,⟨Z920,(R (R Z4756 u27 27) u91 91),Z920,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5422 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6848 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4051,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1077 93),(R Z4930 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1863,(R Z5632 u106 106),Z1863,Z1863⟩,⟨(R u113 Z2928 113),(R Z7120 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4207 u27 27) u91 91),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1250 u120 120),(R (R Z5076 u27 27) u91 91),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2211 u47 47),Z6142,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7416 u16 16) u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4471 u27 27) u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z5223 u27 27) u91 91),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2421 109),Z6558,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3524,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3797,(R Z7800 u40 40),(R u1 Z103 1)⟩,⟨Z969,Z4799,Z969,Z969⟩,⟨(R (R Z1763 u102 102) u106 106),Z5454,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2615 113),(R Z6882 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z287,Z4084,Z287,Z287⟩,⟨Z1132,(R Z4959 u106 106),Z1132,Z1132⟩,⟨(R Z1945 u40 40),(R Z5708 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R Z7199 u16 16) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z477,Z4260,Z477,Z477⟩,⟨Z1318,Z5105,Z1318,Z1318⟩,⟨Z2243,Z6238,Z2243,Z2243⟩,⟨Z3333,(R (R (R Z7432 u16 16) u24 24) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4496 u27 27) u91 91),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1502 29),(R (R (R Z5249 u27 27) u91 91) u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2483 u80 80),Z6753,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3585,(R Z7521 u64 64),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R (R Z7635 u24 24) u40 40),(R u65 Z21 65)⟩,⟨Z722,(R (R Z4596 u102 102) u106 106),Z722,Z722⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5322,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2516 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z163,Z3861,Z163,Z163⟩,⟨Z1018,(R (R (R Z4840 u27 27) u91 91) u102 102),Z1018,Z1018⟩,⟨Z1820,(R Z5533 u102 102),Z1820,Z1820⟩,⟨Z2734,Z6954,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z335 103),Z4140,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1177,(R (R (R Z4993 u27 27) u91 91) u102 102),Z1177,Z1177⟩,⟨(R u103 Z2027 103),Z5974,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 Z3091 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z525,Z4345,Z525,Z525⟩,⟨Z1355,Z5142,Z1355,Z1355⟩,⟨(R u45 Z2299 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3427,(R (R Z7454 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,Z7690,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4736,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1653 u80 80),(R Z5373 u102 102),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2549 113),(R Z6817 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z189,Z3993,Z189,Z189⟩,⟨Z1036,(R Z4912 u102 102),Z1036,Z1036⟩,⟨Z1850,(R (R Z5593 u27 27) u91 91),Z1850,Z1850⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7069 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z383,Z4165,Z383,Z383⟩,⟨Z1228,Z5042,Z1228,Z1228⟩,⟨Z2152,(R Z6070 u40 40),Z2152,Z2152⟩,⟨(R u126 Z3199 126),(R (R Z7404 u16 16) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z565,(R (R Z4422 u27 27) u91 91),Z565,Z565⟩,⟨(R u124 Z1454 124),(R Z5199 u102 102),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2331 45),Z6422,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3488,(R (R Z7471 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,Z7749,(R u65 Z70 65)⟩,⟨Z926,Z4769,Z926,Z926⟩,⟨Z1723,(R (R Z5431 u27 27) u91 91),Z1723,Z1723⟩,⟨(R u49 Z2586 49),(R Z6855 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z261,Z4064,Z261,Z261⟩,⟨Z1095,Z4939,Z1095,Z1095⟩,⟨Z1867,(R (R (R Z5656 u27 27) u91 91) u106 106),Z1867,Z1867⟩,⟨(R Z2942 u125 125),(R Z7180 u40 40),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u65 Z440 65),Z4216,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,Z5088,Z1254,Z1254⟩,⟨Z2220,Z6170,Z2220,Z2220⟩,⟨(R u124 Z3309 124),(R (R Z7420 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z595,(R (R Z4476 u27 27) u91 91),Z595,Z595⟩,⟨(R u93 Z1485 93),(R Z5228 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),Z6578,(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,⟨Z3531,(R Z7489 u24 24),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R (R Z7816 u40 40) u64 64),(R u65 Z117 65)⟩,⟨Z985,(R Z4804 u102 102),Z985,Z985⟩,⟨(R Z1786 u39 39),Z5459,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2628,Z6906,Z2628,Z2628⟩⟩,⟨⟨(R Z296 u102 102),(R Z4095 u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1136,(R (R Z4967 u27 27) u91 91),Z1136,Z1136⟩,⟨(R Z1950 u40 40),(R Z5719 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z3016 63),(R Z7214 u64 64),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z486,Z4270,Z486,Z486⟩,⟨Z1326,Z5110,Z1326,Z1326⟩,⟨Z2249,Z6278,Z2249,Z2249⟩,⟨Z3351,(R (R (R Z7436 u16 16) u40 40) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4520 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z5258,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2492 49),Z6758,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3596,(R Z7538 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R Z7647 u24 24),(R u65 Z25 65)⟩,⟨(R (R Z748 u16 16) u47 47),(R Z4603 u102 102),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u93 Z1593 93),(R (R Z5340 u27 27) u91 91),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),Z6793,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z167,Z3880,Z167,Z167⟩,⟨Z1022,(R Z4850 u102 102),Z1022,Z1022⟩,⟨Z1827,(R Z5544 u106 106),Z1827,Z1827⟩,⟨(R u56 Z2747 56),(R (R Z6981 u24 24) u64 64),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4144 u27 27) u91 91),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1182,Z5002,Z1182,Z1182⟩,⟨(R u103 Z2063 103),Z5994,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3095 124),(R Z7370 u40 40),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z542,Z4372,Z542,Z542⟩,⟨Z1359,(R (R Z5158 u102 102) u106 106),Z1359,Z1359⟩,⟨(R u109 Z2314 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3437,(R (R Z7458 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,(R Z7706 u40 40),(R u1 Z42 1)⟩,⟨Z883,Z4740,Z883,Z883⟩,⟨(R Z1657 u80 80),(R Z5385 u102 102),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2553 113),(R Z6823 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z193,Z4008,Z193,Z193⟩,⟨Z1040,Z4921,Z1040,Z1040⟩,⟨Z1854,Z5602,Z1854,Z1854⟩,⟨(R u56 (R (R Z2863 u24 24) u40 40) 56),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u56 (R (R Z2863 u24 24) u40 40) 56),(R u56 (R (R Z2863 u24 24) u40 40) 56)⟩⟩,⟨⟨Z391,Z4190,Z391,Z391⟩,⟨Z1233,(R (R Z5061 u27 27) u91 91),Z1233,Z1233⟩,⟨Z2159,Z6090,Z2159,Z2159⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R Z7408 u16 16) u80 80),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨Z573,(R Z4436 u102 102),Z573,Z573⟩,⟨(R u124 Z1458 124),Z5209,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2338 45),Z6494,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3495,(R (R Z7475 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R Z7767 u64 64),(R u1 Z89 1)⟩,⟨Z932,Z4773,Z932,Z932⟩,⟨Z1735,(R Z5436 u106 106),Z1735,Z1735⟩,⟨(R u49 Z2590 49),Z6863,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z265,(R (R Z4073 u27 27) u91 91),Z265,Z265⟩,⟨Z1114,(R Z4945 u106 106),Z1114,Z1114⟩,⟨(R u45 Z1879 45),(R (R Z5666 u27 27) u91 91),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7191 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z455,(R Z4226 u106 106),Z455,Z455⟩,⟨(R u93 Z1299 93),Z5092,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2235,(R Z6186 u24 24),Z2235,Z2235⟩,⟨Z3320,(R (R (R Z7424 u16 16) u24 24) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z605,(R (R (R Z4486 u27 27) u91 91) u106 106),Z605,Z605⟩,⟨(R u93 Z1490 93),Z5236,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2466,Z6638,Z2466,Z2466⟩,⟨Z3540,(R Z7501 u24 24),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R Z7831 u64 64),(R u65 Z127 65)⟩,⟨Z991,Z4815,Z991,Z991⟩,⟨(R Z1791 u39 39),(R Z5476 u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 Z2663 124),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z300,Z4122,Z300,Z300⟩,⟨Z1143,(R Z4972 u106 106),Z1143,Z1143⟩,⟨(R u103 Z2008 103),Z5738,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R (R Z3051 u91 91) u127 127),Z7273,(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z497,(R Z4278 u102 102),Z497,Z497⟩,⟨Z1332,(R Z5120 u106 106),Z1332,Z1332⟩,⟨Z2257,(R (R Z6298 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3359,(R (R Z7441 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z671,(R Z4528 u106 106),Z671,Z671⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5263,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2503 49),(R Z6771 u40 40),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3616,Z7552,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R Z7572 u24 24),(R u1 Z8 1)⟩,⟨Z696,(R Z4555 u102 102),Z696,Z696⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5280 u102 102),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2509 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z146,Z3848,Z146,Z146⟩,⟨Z999,(R (R Z4826 u27 27) u91 91),Z999,Z999⟩,⟨Z1800,Z5516,Z1800,Z1800⟩,⟨(R u49 Z2687 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4130,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1148,Z4981,Z1148,Z1148⟩,⟨(R u103 Z2016 103),(R Z5802 u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z3084 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z508 u106 106),Z4316,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1343,(R (R (R Z5129 u27 27) u91 91) u102 102),Z1343,Z1343⟩,⟨(R u124 Z2276 124),(R (R Z6310 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3392,(R (R Z7446 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3674,(R Z7668 u24 24),(R u65 Z30 65)⟩,⟨(R Z773 u80 80),(R Z4654 u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5352 u27 27) u91 91),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z6801,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z182,Z3886,Z182,Z182⟩,⟨Z1027,Z4905,Z1027,Z1027⟩,⟨Z1838,(R Z5567 u106 106),Z1838,Z1838⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z7015 u40 40) u64 64),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z347,Z4151,Z347,Z347⟩,⟨Z1194,(R Z5014 u106 106),Z1194,Z1194⟩,⟨(R u109 Z2121 109),Z6018,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3100 124),Z7383,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z556,(R Z4386 u102 102),Z556,Z556⟩,⟨Z1430,Z5178,Z1430,Z1430⟩,⟨(R u109 Z2321 109),Z6366,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3456,(R (R (R Z7463 u16 16) u40 40) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,(R Z7731 u64 64),(R u65 Z63 65)⟩,⟨Z906,Z4753,Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5419 u27 27) u91 91),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),Z6841,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4024 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1065,Z4926,Z1065,Z1065⟩,⟨Z1860,(R (R Z5618 u102 102) u106 106),Z1860,Z1860⟩,⟨(R Z2916 u61 61),(R (R Z7080 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z401 u80 80),Z4202,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1244,Z5067,Z1244,Z1244⟩,⟨Z2199,(R Z6122 u24 24),Z2199,Z2199⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7413 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z581,Z4450,Z581,Z581⟩,⟨(R u29 Z1470 29),(R Z5215 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6538 u40 40),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3503,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,(R Z7781 u64 64),(R u1 Z100 1)⟩,⟨Z959,(R (R Z4787 u27 27) u91 91),Z959,Z959⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5447 u27 27) u91 91) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2605 113),Z6869,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z281,Z4079,Z281,Z281⟩,⟨(R Z1121 u24 24),(R (R Z4954 u27 27) u91 91),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1930,(R (R (R Z5687 u27 27) u91 91) u106 106),Z1930,Z1930⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7196 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z472,Z4234,Z472,Z472⟩,⟨Z1315,Z5102,Z1315,Z1315⟩,⟨Z2240,Z6222,Z2240,Z2240⟩,⟨Z3326,(R (R (R Z7429 u16 16) u24 24) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4493 u27 27) u91 91),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5242,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2475,Z6724,Z2475,Z2475⟩,⟨Z3570,Z7515,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R Z7596 u64 64),(R u1 Z18 1)⟩,⟨(R Z719 u80 80),(R Z4564 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1556 29),Z5313,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z159,Z3855,Z159,Z159⟩,⟨Z1009,Z4833,Z1009,Z1009⟩,⟨Z1811,(R (R (R Z5525 u27 27) u91 91) u106 106),Z1811,Z1811⟩,⟨(R u113 Z2714 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4136,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1170 u24 24),Z4986,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2024 103),Z5962,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 Z3088 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z512,(R (R Z4324 u27 27) u91 91),Z512,Z512⟩,⟨Z1349,Z5138,Z1349,Z1349⟩,⟨(R u124 Z2287 124),(R (R Z6326 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3412,(R (R Z7451 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R (R Z7684 u24 24) u64 64),Z35⟩,⟨(R u49 (R u1 Z846 1) 49),Z4733,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1637,(R (R Z5358 u27 27) u91 91),Z1637,Z1637⟩,⟨(R u49 Z2530 49),Z6807,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z186,Z3984,Z186,Z186⟩,⟨Z1031,(R (R Z4909 u27 27) u91 91),Z1031,Z1031⟩,⟨Z1846,(R (R (R Z5589 u27 27) u91 91) u102 102),Z1846,Z1846⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R Z7038 u16 16) u80 80),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z4162 u106 106),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1198,(R Z5024 u102 102),Z1198,Z1198⟩,⟨Z2144,(R Z6054 u24 24),Z2144,Z2144⟩,⟨(R u124 Z3104 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z562 u91 91),Z4401,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1451,(R (R Z5196 u27 27) u91 91),Z1451,Z1451⟩,⟨(R (R u109 Z2328 109) u125 125),Z6406,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3464,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R Z7742 u40 40),(R u65 Z67 65)⟩,⟨Z922,Z4757,Z922,Z922⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5424 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),Z6849,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z244,Z4052,Z244,Z244⟩,⟨(R u93 Z1082 93),Z4931,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,Z5638,Z1864,Z1864⟩,⟨(R u113 Z2933 113),Z7153,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4208 u27 27) u91 91),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1251 u120 120),(R Z5081 u106 106),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2212 u47 47),Z6146,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u126 (R u124 Z3302 124) 126),(R (R Z7417 u16 16) u80 80),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4472 u27 27) u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1477 29),Z5224,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6562,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3527,(R (R Z7486 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R (R Z7802 u40 40) u64 64),(R u1 Z104 1)⟩,⟨Z981,(R (R Z4801 u27 27) u91 91),Z981,Z981⟩,⟨Z1765,(R Z5455 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2616 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z290,(R Z4087 u102 102),Z290,Z290⟩,⟨Z1133,Z4960,Z1133,Z1133⟩,⟨(R Z1946 u40 40),(R Z5710 u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u124 Z2987 124),(R (R Z7200 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z478,Z4262,Z478,Z478⟩,⟨Z1321,(R Z5106 u102 102),Z1321,Z1321⟩,⟨Z2244,Z6254,Z2244,Z2244⟩,⟨Z3335,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z618,Z4514,Z618,Z618⟩,⟨(R u29 Z1503 29),(R (R (R Z5251 u27 27) u91 91) u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2484 u80 80),Z6754,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3589,Z7524,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R Z7637 u24 24),(R u65 Z22 65)⟩,⟨Z724,(R Z4599 u102 102),Z724,Z724⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5328 u27 27) u91 91),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2517 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z164,Z3866,Z164,Z164⟩,⟨Z1019,(R (R Z4843 u27 27) u91 91),Z1019,Z1019⟩,⟨Z1821,(R Z5535 u106 106),Z1821,Z1821⟩,⟨(R u56 Z2737 56),Z6960,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4141 u27 27) u91 91),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1179,(R (R (R Z4995 u27 27) u91 91) u106 106),Z1179,Z1179⟩,⟨(R u103 Z2028 103),Z5978,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z3092 124),(R (R Z7342 u24 24) u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z530,Z4348,Z530,Z530⟩,⟨Z1356,Z5143,Z1356,Z1356⟩,⟨(R u45 Z2306 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3430,(R (R Z7455 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,(R Z7696 u64 64),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4737,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1654,(R Z5375 u106 106),Z1654,Z1654⟩,⟨(R u113 Z2550 113),(R Z6818 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z190,Z3996,Z190,Z190⟩,⟨Z1037,(R Z4914 u106 106),Z1037,Z1037⟩,⟨Z1851,Z5598,Z1851,Z1851⟩,⟨(R u56 Z2841 56),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z385,Z4167,Z385,Z385⟩,⟨Z1229,Z5058,Z1229,Z1229⟩,⟨Z2156,Z6074,Z2156,Z2156⟩,⟨(R u126 Z3202 126),(R (R Z7405 u16 16) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z567,(R (R Z4424 u27 27) u91 91),Z567,Z567⟩,⟨(R u124 Z1455 124),(R Z5201 u106 106),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2333 45),Z6426,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3489,(R (R Z7472 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,Z7751,(R u65 Z71 65)⟩,⟨Z928,Z4770,Z928,Z928⟩,⟨Z1729,Z5432,Z1729,Z1729⟩,⟨(R u49 Z2587 49),(R Z6856 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z262,Z4065,Z262,Z262⟩,⟨Z1101,Z4941,Z1101,Z1101⟩,⟨Z1868,(R (R Z5657 u27 27) u91 91),Z1868,Z1868⟩,⟨Z2946,(R (R Z7188 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z441 65),(R Z4218 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1278 u27 27),Z5089,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2224,(R (R Z6174 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3317,(R (R Z7421 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z599,(R (R (R Z4478 u27 27) u91 91) u102 102),Z599,Z599⟩,⟨(R u93 Z1486 93),Z5229,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6586,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3533,Z7490,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,Z7818,(R u65 Z118 65)⟩,⟨(R Z986 u91 91),(R Z4806 u106 106),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1787 u39 39),Z5468,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u56 Z2647 56),Z6913,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4096 u106 106),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1137,Z4968,Z1137,Z1137⟩,⟨(R u103 Z2004 103),(R Z5720 u102 102),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R Z3023 u27 27) u60 60),(R Z7240 u40 40),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z488,Z4274,Z488,Z488⟩,⟨Z1327,(R (R Z5115 u27 27) u91 91),Z1327,Z1327⟩,⟨Z2251,Z6282,Z2251,Z2251⟩,⟨Z3352,(R (R Z7437 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4525 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5259 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2494 49),Z6759,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3613,Z7547,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R (R Z7651 u24 24) u64 64),(R u65 Z26 65)⟩,⟨(R Z750 u47 47),(R Z4649 u106 106),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5342,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2522,(R Z6794 u24 24),Z2522,Z2522⟩⟩,⟨⟨Z172,Z3881,Z172,Z172⟩,⟨Z1023,(R Z4852 u106 106),Z1023,Z1023⟩,⟨Z1828,(R (R Z5552 u102 102) u106 106),Z1828,Z1828⟩,⟨(R u56 Z2750 56),(R Z6984 u40 40),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z343,Z4145,Z343,Z343⟩,⟨Z1183,(R Z5003 u102 102),Z1183,Z1183⟩,⟨(R u103 Z2065 103),Z6001,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3096 124),(R Z7371 u40 40),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z543,(R (R Z4374 u27 27) u91 91),Z543,Z543⟩,⟨Z1413,(R Z5159 u102 102),Z1413,Z1413⟩,⟨(R u109 Z2315 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3451,(R (R Z7459 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3730,(R (R Z7711 u40 40) u64 64),(R u1 Z43 1)⟩,⟨Z894,Z4741,Z894,Z894⟩,⟨(R Z1658 u80 80),(R Z5397 u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2554 113),(R Z6831 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,Z4010,Z194,Z194⟩,⟨Z1041,Z4922,Z1041,Z1041⟩,⟨Z1855,Z5603,Z1855,Z1855⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R Z7075 u16 16) u80 80),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z392,Z4194,Z392,Z392⟩,⟨Z1235,Z5062,Z1235,Z1235⟩,⟨Z2161,Z6094,Z2161,Z2161⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R Z7409 u16 16) u80 80),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨Z574,(R Z4442 u106 106),Z574,Z574⟩,⟨(R u124 Z1459 124),(R (R Z5210 u27 27) u91 91),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6506,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3496,(R (R Z7477 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R Z7769 u40 40),(R u1 Z90 1)⟩,⟨Z933,Z4774,Z933,Z933⟩,⟨Z1736,Z5438,Z1736,Z1736⟩,⟨(R u49 Z2591 49),Z6864,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z266,(R (R Z4074 u27 27) u91 91),Z266,Z266⟩,⟨(R Z1116 u24 24),Z4946,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 Z1880 45),(R (R Z5667 u27 27) u91 91),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7192 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z459,(R Z4227 u106 106),Z459,Z459⟩,⟨(R Z1304 u91 91),(R Z5093 u102 102),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2236,Z6190,Z2236,Z2236⟩,⟨Z3321,(R (R (R Z7425 u16 16) u24 24) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z606,(R (R (R Z4487 u27 27) u91 91) u106 106),Z606,Z606⟩,⟨(R u93 Z1491 93),Z5237,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2467,Z6642,Z2467,Z2467⟩,⟨Z3542,(R Z7505 u24 24),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3841,Z7834,(R u65 Z128 65)⟩,⟨Z992,Z4816,Z992,Z992⟩,⟨(R u103 Z1796 103),(R Z5488 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2668 124),(R (R Z6935 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z302,Z4123,Z302,Z302⟩,⟨Z1144,Z4973,Z1144,Z1144⟩,⟨(R u103 Z2009 103),(R Z5755 u102 102),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 Z3079 124),Z7278,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z499,(R Z4286 u106 106),Z499,Z499⟩,⟨Z1333,Z5121,Z1333,Z1333⟩,⟨Z2260,(R (R (R Z6301 u16 16) u24 24) u80 80),Z2260,Z2260⟩,⟨Z3382,(R (R Z7442 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R Z692 u16 16),Z4529,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5268 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R Z6778 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3617,(R Z7556 u64 64),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3633,(R Z7580 u40 40),(R u1 Z10 1)⟩,⟨Z714,(R Z4556 u102 102),Z714,Z714⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5292 u106 106),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2510 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z147,Z3849,Z147,Z147⟩,⟨Z1003,Z4827,Z1003,Z1003⟩,⟨(R u103 Z1808 103),(R (R Z5521 u27 27) u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2693 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z325 u39 39),Z4132,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1160,(R Z4982 u102 102),Z1160,Z1160⟩,⟨(R u103 Z2021 103),(R Z5838 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z3085 124),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z509 u106 106),Z4320,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1344,(R (R (R Z5131 u27 27) u91 91) u106 106),Z1344,Z1344⟩,⟨Z2277,(R (R Z6314 u16 16) u80 80),Z2277,Z2277⟩,⟨Z3393,(R (R Z7447 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R Z7670 u24 24),(R u65 Z31 65)⟩,⟨(R Z774 u80 80),(R Z4655 u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5353 u27 27) u91 91),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),Z6802,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z183,Z3950,Z183,Z183⟩,⟨Z1028,Z4906,Z1028,Z1028⟩,⟨(R Z1840 u40 40),Z5572,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2787,Z7017,Z2787,Z2787⟩⟩,⟨⟨Z353,Z4152,Z353,Z353⟩,⟨Z1195,Z5015,Z1195,Z1195⟩,⟨(R u109 Z2122 109),Z6022,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3101 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4388 u102 102),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R Z1437 u27 27) u60 60),Z5193,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u109 Z2322 109),Z6374,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3460,(R (R (R Z7464 u16 16) u40 40) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,(R Z7733 u40 40),(R u65 Z64 65)⟩,⟨Z907,Z4754,Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5420,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2574,Z6843,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z227 65),Z4030,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1070 93),Z4927,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1861,(R Z5619 u102 102),Z1861,Z1861⟩,⟨(R u113 Z2921 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z402,Z4204,Z402,Z402⟩,⟨Z1248,Z5068,Z1248,Z1248⟩,⟨Z2205,Z6126,Z2205,Z2205⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7414 u16 16) u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z585,(R (R Z4469 u27 27) u91 91),Z585,Z585⟩,⟨(R u29 Z1471 29),Z5217,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2412 109),Z6542,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3505,(R (R Z7483 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,(R Z7795 u64 64),(R u1 Z101 1)⟩,⟨(R Z960 u27 27),(R Z4790 u102 102),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1761 u102 102),(R (R Z5448 u27 27) u91 91),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2612 113),(R Z6873 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z284,Z4080,Z284,Z284⟩,⟨Z1125,Z4955,Z1125,Z1125⟩,⟨Z1931,(R (R (R Z5688 u27 27) u91 91) u106 106),Z1931,Z1931⟩,⟨(R u124 Z2976 124),(R (R Z7197 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z475,Z4254,Z475,Z475⟩,⟨Z1316,(R (R Z5103 u27 27) u91 91),Z1316,Z1316⟩,⟨Z2241,Z6226,Z2241,Z2241⟩,⟨Z3327,(R (R (R Z7430 u16 16) u24 24) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z615,(R (R Z4494 u27 27) u91 91),Z615,Z615⟩,⟨Z1500,(R (R Z5247 u27 27) u91 91),Z1500,Z1500⟩,⟨Z2478,(R (R Z6749 u16 16) u80 80),Z2478,Z2478⟩,⟨Z3581,Z7516,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R Z7617 u64 64),(R u65 Z19 65)⟩,⟨(R Z720 u80 80),Z4568,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5315 u27 27) u91 91),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2514 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z160,Z3856,Z160,Z160⟩,⟨Z1016,(R (R Z4838 u27 27) u91 91),Z1016,Z1016⟩,⟨Z1815,(R (R Z5526 u27 27) u91 91),Z1815,Z1815⟩,⟨(R u113 Z2719 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z331,Z4138,Z331,Z331⟩,⟨(R Z1172 u24 24),(R (R Z4991 u27 27) u91 91),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2025 103),Z5966,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z3089 124),(R (R Z7304 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z513,Z4326,Z513,Z513⟩,⟨Z1353,(R Z5139 u102 102),Z1353,Z1353⟩,⟨(R u124 Z2288 124),(R (R Z6330 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3417,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R (R Z7686 u24 24) u64 64),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4734,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1641,Z5363,Z1641,Z1641⟩,⟨(R u49 Z2531 49),(R Z6810 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z187,Z3986,Z187,Z187⟩,⟨Z1032,Z4910,Z1032,Z1032⟩,⟨Z1848,(R (R (R Z5591 u27 27) u91 91) u106 106),Z1848,Z1848⟩,⟨(R u103 Z2829 103),(R (R Z7053 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z4163 u106 106),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1199,(R Z5036 u106 106),Z1199,Z1199⟩,⟨Z2150,Z6058,Z2150,Z2150⟩,⟨(R u126 Z3195 126),(R (R Z7402 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z563 u91 91),Z4402,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u124 Z1452 124),Z5197,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2329,Z6410,Z2329,Z2329⟩,⟨Z3465,(R (R Z7468 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R Z7743 u40 40),(R u65 Z68 65)⟩,⟨Z924,(R Z4761 u106 106),Z924,Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5425,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),Z6850,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z247,Z4055,Z247,Z247⟩,⟨(R u93 Z1083 93),Z4932,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1865,(R (R Z5653 u27 27) u91 91),Z1865,Z1865⟩,⟨(R u113 Z2934 113),Z7158,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4210,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1252 u120 120),Z5082,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2217,Z6154,Z2217,Z2217⟩,⟨(R u126 (R u124 Z3303 124) 126),(R (R Z7418 u16 16) u80 80),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩,⟨⟨Z593,(R (R Z4473 u27 27) u91 91),Z593,Z593⟩,⟨(R (R u29 Z1483 29) u61 61),Z5225,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2435,(R Z6565 u64 64),Z2435,Z2435⟩,⟨Z3528,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R Z7803 u40 40),(R u65 Z115 65)⟩,⟨(R Z983 u91 91),Z4802,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1773,(R Z5457 u106 106),Z1773,Z1773⟩,⟨(R u113 Z2617 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z294,(R Z4088 u102 102),Z294,Z294⟩,⟨Z1134,Z4961,Z1134,Z1134⟩,⟨(R Z1947 u40 40),Z5711,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2999,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z479,(R (R Z4266 u27 27) u91 91),Z479,Z479⟩,⟨Z1322,(R Z5108 u106 106),Z1322,Z1322⟩,⟨Z2246,Z6266,Z2246,Z2246⟩,⟨Z3337,(R (R Z7434 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4516,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z5252 u27 27) u91 91),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2485 u80 80),Z6755,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3591,Z7526,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R (R Z7642 u24 24) u64 64),(R u65 Z23 65)⟩,⟨Z741,(R Z4600 u102 102),Z741,Z741⟩,⟨(R u93 Z1581 93),(R Z5333 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z165,Z3868,Z165,Z165⟩,⟨Z1020,(R (R Z4844 u27 27) u91 91),Z1020,Z1020⟩,⟨Z1822,Z5536,Z1822,Z1822⟩,⟨Z2744,(R (R Z6974 u24 24) u40 40),Z2744,Z2744⟩⟩,⟨⟨Z340,(R (R Z4142 u27 27) u91 91),Z340,Z340⟩,⟨Z1180,(R (R Z4996 u27 27) u91 91),Z1180,Z1180⟩,⟨(R u103 Z2029 103),Z5986,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z3093 124),(R Z7345 u40 40),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z536 u27 27),Z4350,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1357,(R Z5150 u106 106),Z1357,Z1357⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R Z6341 u16 16) u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3432,(R (R Z7456 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,Z7698,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4738,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1655 u80 80),Z5376,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2551 113),(R (R Z6821 u24 24) u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z191,Z3998,Z191,Z191⟩,⟨Z1038,Z4915,Z1038,Z1038⟩,⟨Z1852,(R Z5599 u102 102),Z1852,Z1852⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R Z7072 u16 16) u80 80),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z386,Z4168,Z386,Z386⟩,⟨Z1230,Z5059,Z1230,Z1230⟩,⟨Z2157,Z6078,Z2157,Z2157⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R Z7406 u16 16) u80 80),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨Z568,Z4426,Z568,Z568⟩,⟨Z1456,Z5203,Z1456,Z1456⟩,⟨(R u45 Z2334 45),(R Z6458 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3491,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,Z3762,(R Z7753 u64 64),Z87⟩,⟨Z930,Z4771,Z930,Z930⟩,⟨Z1730,Z5433,Z1730,Z1730⟩,⟨(R u49 Z2588 49),(R Z6857 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z263,Z4068,Z263,Z263⟩,⟨Z1102,Z4942,Z1102,Z1102⟩,⟨Z1869,(R (R Z5658 u27 27) u91 91),Z1869,Z1869⟩,⟨Z2956,(R (R Z7189 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨(R u65 Z446 65),(R Z4219 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),(R (R Z5090 u27 27) u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2230,Z6178,Z2230,Z2230⟩,⟨Z3318,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z600,(R (R (R Z4479 u27 27) u91 91) u102 102),Z600,Z600⟩,⟨(R u93 Z1487 93),Z5230,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R Z6626 u40 40) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3536,Z7495,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3827,Z7824,(R u65 Z125 65)⟩,⟨(R Z988 u91 91),Z4813,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R Z1788 u39 39),(R (R Z5474 u102 102) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2652 u60 60),(R (R Z6932 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z298 u102 102),Z4099,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1140,Z4969,Z1140,Z1140⟩,⟨(R u103 Z2006 103),(R Z5732 u106 106),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u124 Z3028 124),(R Z7266 u40 40),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z491,Z4275,Z491,Z491⟩,⟨Z1328,Z5116,Z1328,Z1328⟩,⟨Z2253,Z6286,Z2253,Z2253⟩,⟨Z3355,(R (R Z7438 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4526 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),(R Z5261 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2496 49),Z6761,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3614,Z7549,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,(R (R Z7660 u24 24) u40 40),(R u65 Z27 65)⟩,⟨Z767,(R Z4650 u106 106),Z767,Z767⟩,⟨Z1606,(R Z5345 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2523 49),Z6795,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z175,Z3882,Z175,Z175⟩,⟨Z1024,(R Z4861 u106 106),Z1024,Z1024⟩,⟨Z1832,(R Z5553 u102 102),Z1832,Z1832⟩,⟨(R Z2759 u62 62),(R Z6991 u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u103 Z344 103),Z4146,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1184,(R Z5005 u106 106),Z1184,Z1184⟩,⟨(R (R Z2082 u102 102) u120 120),Z6002,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3097 124),(R (R Z7376 u40 40) u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z545,Z4377,Z545,Z545⟩,⟨Z1424,(R Z5160 u102 102),Z1424,Z1424⟩,⟨(R u109 Z2317 109),Z6350,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3452,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3732,(R Z7717 u64 64),(R u1 Z44 1)⟩,⟨Z900,(R Z4742 u102 102),Z900,Z900⟩,⟨Z1659,(R Z5398 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2555 113),Z6833,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4012,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1042,Z4923,Z1042,Z1042⟩,⟨Z1856,(R Z5608 u102 102),Z1856,Z1856⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R Z7076 u16 16) u80 80),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z395,Z4196,Z395,Z395⟩,⟨Z1238,Z5063,Z1238,Z1238⟩,⟨Z2189,Z6102,Z2189,Z2189⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z575,Z4446,Z575,Z575⟩,⟨(R Z1460 u91 91),Z5211,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2359 109),Z6510,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3498,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R Z7770 u40 40),(R u1 Z91 1)⟩,⟨Z934,(R Z4775 u102 102),Z934,Z934⟩,⟨Z1737,(R (R Z5443 u27 27) u91 91),Z1737,Z1737⟩,⟨(R u113 Z2602 113),Z6866,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z267,(R (R Z4075 u27 27) u91 91),Z267,Z267⟩,⟨(R Z1117 u24 24),Z4947,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1894 u39 39),(R (R (R (R Z5673 u27 27) u91 91) u102 102) u106 106),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2970 u60 60),(R (R Z7193 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z465,(R Z4228 u106 106),Z465,Z465⟩,⟨Z1307,(R Z5095 u106 106),Z1307,Z1307⟩,⟨Z2237,Z6194,Z2237,Z2237⟩,⟨Z3323,(R (R (R (R Z7426 u16 16) u24 24) u40 40) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z611,(R (R (R Z4488 u27 27) u91 91) u106 106),Z611,Z611⟩,⟨(R u93 Z1493 93),(R Z5238 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2469,Z6658,Z2469,Z2469⟩,⟨Z3559,(R Z7506 u24 24),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3842,(R Z7847 u64 64),(R u65 Z129 65)⟩,⟨Z993,(R Z4817 u102 102),Z993,Z993⟩,⟨(R u103 Z1797 103),(R Z5489 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2669 124),(R (R Z6937 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z305,Z4124,Z305,Z305⟩,⟨Z1145,Z4974,Z1145,Z1145⟩,⟨(R u103 Z2010 103),(R Z5769 u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z3080 124),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z502,Z4294,Z502,Z502⟩,⟨Z1335,Z5122,Z1335,Z1335⟩,⟨(R Z2266 u60 60),(R (R (R Z6302 u16 16) u24 24) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3384,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R Z693 u16 16),Z4531,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1532 93),Z5271,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3618,(R Z7560 u64 64),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3635,Z7582,(R u1 Z11 1)⟩,⟨Z715,(R Z4562 u106 106),Z715,Z715⟩,⟨Z1553,(R Z5293 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2511 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z148,Z3850,Z148,Z148⟩,⟨Z1004,(R Z4829 u102 102),Z1004,Z1004⟩,⟨(R u103 Z1809 103),(R (R Z5522 u27 27) u91 91),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2708 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z326 u39 39),Z4133,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1165,(R Z4984 u106 106),Z1165,Z1165⟩,⟨(R u103 Z2022 103),Z5954,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3086 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4321 u27 27) u91 91),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1347,(R (R Z5132 u27 27) u91 91),Z1347,Z1347⟩,⟨(R u124 Z2278 124),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3395,(R (R Z7448 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3679,(R (R Z7672 u24 24) u64 64),(R u65 Z32 65)⟩,⟨Z776,(R Z4656 u106 106),Z776,Z776⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z5354 u27 27) u91 91) u102 102),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R Z6805 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z184,Z3976,Z184,Z184⟩,⟨Z1029,Z4907,Z1029,Z1029⟩,⟨(R Z1843 u40 40),(R (R Z5587 u27 27) u91 91),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u63 (R u56 Z2789 56) 63),Z7022,(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z354,(R Z4155 u102 102),Z354,Z354⟩,⟨Z1196,(R (R Z5022 u102 102) u106 106),Z1196,Z1196⟩,⟨(R u109 Z2128 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3102 124),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z560,(R Z4396 u106 106),Z560,Z560⟩,⟨(R (R Z1438 u27 27) u60 60),Z5194,(R (R Z1438 u27 27) u60 60),(R (R Z1438 u27 27) u60 60)⟩,⟨(R u109 Z2324 109),Z6378,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3462,(R (R (R Z7465 u16 16) u40 40) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,Z7734,(R u65 Z65 65)⟩,⟨Z908,Z4755,Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5421,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,(R Z6847 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z4050,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1076 93),(R Z4928 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1862,(R Z5620 u102 102),Z1862,Z1862⟩,⟨(R u113 Z2927 113),(R (R Z7110 u24 24) u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4206 u27 27) u91 91),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1249 u120 120),Z5075,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2209,Z6130,Z2209,Z2209⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R (R Z7415 u16 16) u40 40) u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4470 u27 27) u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1473 29),Z5222,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6546,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3506,(R (R Z7484 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3794,(R Z7798 u40 40),(R u1 Z102 1)⟩,⟨Z968,(R Z4792 u106 106),Z968,Z968⟩,⟨(R Z1762 u106 106),(R (R Z5449 u27 27) u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2614 113),Z6875,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z285,Z4082,Z285,Z285⟩,⟨Z1131,(R Z4957 u102 102),Z1131,Z1131⟩,⟨Z1943,(R (R Z5693 u27 27) u91 91),Z1943,Z1943⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7198 u16 16) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z476,Z4258,Z476,Z476⟩,⟨Z1317,Z5104,Z1317,Z1317⟩,⟨Z2242,(R (R Z6234 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3328,(R (R (R Z7431 u16 16) u24 24) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4495 u27 27) u91 91),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5248 u27 27) u91 91),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2482,Z6750,Z2482,Z2482⟩,⟨Z3582,Z7519,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R Z7622 u64 64),(R u65 Z20 65)⟩,⟨(R Z721 u80 80),(R (R Z4595 u102 102) u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1567 29),Z5317,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z162,Z3857,Z162,Z162⟩,⟨Z1017,(R (R Z4839 u27 27) u91 91),Z1017,Z1017⟩,⟨Z1818,(R (R Z5527 u27 27) u91 91),Z1818,Z1818⟩,⟨(R Z2731 u125 125),Z6953,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z334,Z4139,Z334,Z334⟩,⟨Z1175,(R (R Z4992 u27 27) u91 91),Z1175,Z1175⟩,⟨(R u103 Z2026 103),(R (R Z5970 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z3090 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z519,(R Z4334 u102 102),Z519,Z519⟩,⟨Z1354,(R Z5141 u106 106),Z1354,Z1354⟩,⟨(R Z2290 u106 106),(R (R Z6333 u16 16) u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3422,(R (R (R Z7453 u16 16) u40 40) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R Z7689 u40 40),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4735,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1650,Z5368,Z1650,Z1650⟩,⟨(R u49 Z2532 49),Z6812,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z188,Z3992,Z188,Z188⟩,⟨Z1034,Z4911,Z1034,Z1034⟩,⟨Z1849,(R (R Z5592 u27 27) u91 91),Z1849,Z1849⟩,⟨(R u103 Z2832 103),(R (R Z7068 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z382,(R Z4164 u106 106),Z382,Z382⟩,⟨Z1200,(R Z5037 u106 106),Z1200,Z1200⟩,⟨Z2151,Z6062,Z2151,Z2151⟩,⟨(R u126 Z3198 126),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4421 u27 27) u91 91),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1453,Z5198,Z1453,Z1453⟩,⟨(R u45 Z2330 45),Z6414,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3467,(R (R Z7469 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R (R Z7747 u40 40) u64 64),(R u65 Z69 65)⟩,⟨Z925,Z4768,Z925,Z925⟩,⟨Z1712,Z5426,Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z6853,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z256,Z4056,Z256,Z256⟩,⟨Z1091,Z4938,Z1091,Z1091⟩,⟨Z1866,(R (R (R Z5654 u27 27) u91 91) u102 102),Z1866,Z1866⟩,⟨(R u113 Z2939 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4212,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1253 u120 120),Z5083,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2219,Z6158,Z2219,Z2219⟩,⟨(R u126 Z3306 126),(R (R Z7419 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z594,(R (R Z4475 u27 27) u91 91),Z594,Z594⟩,⟨(R u93 Z1484 93),(R Z5226 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),Z6574,(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,⟨Z3530,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R (R Z7811 u40 40) u64 64),(R u65 Z116 65)⟩,⟨(R Z984 u91 91),Z4803,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1774,Z5458,Z1774,Z1774⟩,⟨Z2626,Z6903,Z2626,Z2626⟩⟩,⟨⟨(R Z295 u102 102),(R Z4094 u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1135,Z4966,Z1135,Z1135⟩,⟨(R Z1948 u40 40),(R (R Z5718 u102 102) u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z3011 63),Z7210,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z483,(R (R Z4268 u27 27) u91 91),Z483,Z483⟩,⟨Z1323,Z5109,Z1323,Z1323⟩,⟨Z2247,Z6270,Z2247,Z2247⟩,⟨Z3339,(R (R Z7435 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4518 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z5253 u27 27) u91 91),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),(R Z6756 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3594,(R Z7530 u64 64),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R Z7643 u24 24),(R u65 Z24 65)⟩,⟨(R (R Z747 u16 16) u47 47),(R Z4602 u102 102),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u93 Z1582 93),Z5335,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z166,Z3875,Z166,Z166⟩,⟨Z1021,Z4849,Z1021,Z1021⟩,⟨Z1826,Z5537,Z1826,Z1826⟩,⟨(R u56 Z2746 56),(R Z6975 u24 24),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4143 u27 27) u91 91),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1181,(R (R Z4997 u27 27) u91 91),Z1181,Z1181⟩,⟨(R u103 Z2061 103),Z5990,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3094 124),(R Z7354 u40 40),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z539,Z4352,Z539,Z539⟩,⟨Z1358,Z5151,Z1358,Z1358⟩,⟨(R u109 Z2313 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3434,(R (R Z7457 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3726,(R Z7704 u64 64),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4739 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1656 u80 80),(R (R Z5383 u102 102) u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2552 113),(R Z6822 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z192,(R (R Z4002 u27 27) u91 91),Z192,Z192⟩,⟨Z1039,Z4916,Z1039,Z1039⟩,⟨Z1853,(R Z5601 u106 106),Z1853,Z1853⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7073 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z389,Z4170,Z389,Z389⟩,⟨Z1232,Z5060,Z1232,Z1232⟩,⟨Z2158,Z6086,Z2158,Z2158⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7407 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨Z569,Z4430,Z569,Z569⟩,⟨(R u124 Z1457 124),Z5208,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2336 45),(R Z6466 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3493,(R (R Z7474 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3763,(R Z7762 u64 64),Z88⟩,⟨Z931,(R (R Z4772 u27 27) u91 91),Z931,Z931⟩,⟨Z1731,(R Z5434 u102 102),Z1731,Z1731⟩,⟨(R u49 Z2589 49),(R (R Z6862 u40 40) u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z264,Z4070,Z264,Z264⟩,⟨Z1113,(R Z4943 u102 102),Z1113,Z1113⟩,⟨Z1871,(R (R (R Z5663 u27 27) u91 91) u102 102),Z1871,Z1871⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R (R Z7190 u16 16) u24 24) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4220 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1287 93),Z5091,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2231,Z6182,Z2231,Z2231⟩,⟨Z3319,(R (R (R Z7423 u16 16) u24 24) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z601,(R (R (R Z4480 u27 27) u91 91) u102 102),Z601,Z601⟩,⟨(R u93 Z1489 93),(R (R Z5235 u27 27) u91 91),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),Z6630,(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3538,(R Z7500 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R Z7826 u64 64),(R u65 Z126 65)⟩,⟨Z989,(R (R Z4814 u27 27) u91 91),Z989,Z989⟩,⟨Z1789,(R Z5475 u102 102),Z1789,Z1789⟩,⟨(R u124 Z2662 124),(R (R Z6933 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z299 u102 102),Z4100,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1142,(R Z4970 u102 102),Z1142,Z1142⟩,⟨(R u103 Z2007 103),(R Z5733 u106 106),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u124 Z3033 124),(R (R Z7271 u40 40) u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z496,Z4276,Z496,Z496⟩,⟨Z1330,Z5117,Z1330,Z1330⟩,⟨Z2255,(R (R Z6294 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3357,(R (R Z7440 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4527 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z5262,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2499 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3615,(R Z7551 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3671,(R (R Z7661 u24 24) u40 40),(R u65 Z28 65)⟩,⟨(R Z771 u80 80),(R Z4651 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5346,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2524 49),Z6799,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z176,Z3884,Z176,Z176⟩,⟨Z1025,(R (R Z4869 u102 102) u106 106),Z1025,Z1025⟩,⟨Z1833,(R Z5554 u102 102),Z1833,Z1833⟩,⟨(R u126 Z2769 126),Z6996,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u103 Z345 103),Z4148,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1191,Z5006,Z1191,Z1191⟩,⟨Z2083,Z6006,Z2083,Z2083⟩,⟨(R u124 Z3098 124),Z7378,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z547,Z4378,Z547,Z547⟩,⟨Z1425,(R Z5172 u106 106),Z1425,Z1425⟩,⟨(R u109 Z2318 109),Z6358,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3454,(R (R (R Z7461 u16 16) u40 40) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R Z7722 u64 64),(R u1 Z45 1)⟩,⟨Z901,(R Z4744 u106 106),Z901,Z901⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5403,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6838 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4016 u102 102),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1044 29),Z4924,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1857,(R Z5610 u106 106),Z1857,Z1857⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R Z7077 u16 16) u80 80),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z398,Z4198,Z398,Z398⟩,⟨Z1239,(R Z5064 u102 102),Z1239,Z1239⟩,⟨Z2197,(R (R Z6110 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u63 Z3229 63),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z579,Z4447,Z579,Z579⟩,⟨(R u29 Z1468 29),Z5212,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6518,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨Z3500,(R (R Z7479 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3771,(R (R Z7775 u40 40) u64 64),(R u1 Z92 1)⟩,⟨Z936,(R Z4777 u106 106),Z936,Z936⟩,⟨Z1754,(R (R Z5444 u27 27) u91 91),Z1754,Z1754⟩,⟨(R u113 Z2603 113),Z6867,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z275,(R (R Z4076 u27 27) u91 91),Z275,Z275⟩,⟨(R Z1118 u24 24),Z4952,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z5674 u27 27) u91 91) u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2971 u62 62),(R (R (R Z7194 u16 16) u40 40) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z466,Z4229,Z466,Z466⟩,⟨Z1309,Z5096,Z1309,Z1309⟩,⟨Z2238,Z6206,Z2238,Z2238⟩,⟨Z3324,(R (R (R Z7427 u16 16) u24 24) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4490 u27 27) u91 91),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5240 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2472,Z6666,Z2472,Z2472⟩,⟨Z3564,(R (R Z7511 u24 24) u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3843,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z997,(R Z4819 u106 106),Z997,Z997⟩,⟨(R u103 Z1798 103),(R (R Z5509 u27 27) u91 91),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u124 Z2674 124),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z308,Z4126,Z308,Z308⟩,⟨Z1146,(R (R Z4979 u27 27) u91 91),Z1146,Z1146⟩,⟨(R u103 Z2011 103),(R (R Z5796 u102 102) u106 106),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u124 Z3082 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z506,Z4313,Z506,Z506⟩,⟨Z1341,(R (R Z5127 u27 27) u91 91),Z1341,Z1341⟩,⟨(R u124 Z2274 124),(R (R Z6306 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3385,(R (R Z7444 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z694 u16 16),Z4532,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5278 u102 102) u106 106),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2507 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3619,(R Z7567 u24 24),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29402 ok29402)
