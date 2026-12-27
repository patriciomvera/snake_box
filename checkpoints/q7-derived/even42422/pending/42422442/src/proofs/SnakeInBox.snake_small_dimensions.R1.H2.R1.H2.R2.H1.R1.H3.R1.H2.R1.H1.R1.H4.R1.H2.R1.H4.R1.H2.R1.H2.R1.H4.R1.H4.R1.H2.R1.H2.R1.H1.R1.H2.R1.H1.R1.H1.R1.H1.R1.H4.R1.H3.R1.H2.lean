import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s36614 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 1153055654958497812) (lf 57349)) (node (lf 8412490009117514285188) (lf 810733699665920028) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575607) (lf 123159530176596) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 138003205521488) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605864921497911300) (lf 10939924496) (lf 108864805060676) (lf 79791760605864921497911300)) (node (lf 11745452171) (lf 8265006123018195828766) (lf 11745452171) (lf 11745452171)) (node (lf 99135754527527676485877768) (lf 1130538755796418572) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1639378441399517284) (lf 101164197019656) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1140973581) (lf 105564055650368) (lf 8707908128071660404772) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 783720898397323308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 891797948437413910) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805189939383) (lf 9003056017858387312648) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5972877333) (lf 94567664025616) (lf 8781623065464292442182) (lf 5972877333)) (node (lf 4362543145) (lf 7822284277342989189172) (lf 4362543145) (lf 4362543145)) (node (lf 1826971) (lf 91269867634726) (lf 1826971) (lf 1826971)) (node (lf 3375385) (lf 6125057700878335901710) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3490145) (lf 8781388851895389683734) (lf 1089541)) (node (lf 127005875364007) (lf 10469572636) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 1130494775062216712) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1130537661385048152) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 864777994370547742) (lf 17181491270) (lf 1155085)) (node (lf 1062944631225090188) (lf 9298122870339612098590) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028331806791) (lf 85221681266702) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980484325) (lf 8781388844198808289288) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731932296) (lf 1008922875703066708) (lf 9076770953051996094502) (lf 9731932296)) (node (lf 6936804533563976614036) (lf 9298023798844391161900) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 12349300792) (lf 119311441649815) (lf 119311441649815)) (node (lf 7047159865) (lf 107761535320076) (lf 7047159865) (lf 7047159865))) (node (node (lf 1269907) (lf 98965710602256) (lf 8707908156658962727000) (lf 1269907)) (node (lf 516123) (lf 864791188845625398) (lf 516123) (lf 516123)) (node (lf 16980386013) (lf 891813891691561016) (lf 16980386013) (lf 16980386013)) (node (lf 3195173) (lf 7969885230639977381902) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 101166076067876) (lf 11074117765)) (node (lf 57728185999399) (lf 756691604051656734) (lf 57728185999399) (lf 57728185999399)) (node (lf 43435608825863) (lf 1130537656016338952) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047274535) (lf 140753461534830) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293082253) (lf 94568939323436) (lf 135255500439656) (lf 95118293082253)) (node (lf 1071961176664260750) (lf 7822203205952626606120) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438002440724053245970) (lf 16845537300) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17181819112) (lf 8560117987306438590472) (lf 17181819112) (lf 17181819112))) (node (node (lf 117110136283283) (lf 7084252365015470014480) (lf 1044936275599687736) (lf 117110136283283)) (node (lf 101717107957911) (lf 138550008840236) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288983) (lf 15973179502) (lf 6510288983) (lf 6510288983)) (node (lf 9445872513900345000124) (lf 7305793435686459179020) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10551960982613777399830) (lf 9298113855443775946768) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1400987) (lf 105558351347776) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 891820488761327684) (lf 15101321375) (lf 15101321375)) (node (lf 3424567) (lf 107762072190996) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 127554489745446) (lf 4765048839)) (node (lf 128105521160359) (lf 8264925058224903012382) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453641) (lf 882790748511567884) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 81372987424776) (lf 15503777959) (lf 15503777959))) (node (node (lf 81605370723245044590043142) (lf 13087653934) (lf 9002758795676143108132) (lf 81605370723245044590043142)) (node (lf 1369129474045837328) (lf 92364211814440) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 102762974708232082422267924) (lf 1130533258775068692) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104664576213) (lf 8781541966586139164680) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 30238650327059) (lf 6641584550441164013584) (lf 1062957271447371844) (lf 30238650327059)) (node (lf 1515577) (lf 954858784151896110) (lf 1515577) (lf 1515577)) (node (lf 14564376788) (lf 1130522264732368932) (lf 14564376788) (lf 14564376788)) (node (lf 3547567) (lf 7969669057857863204878) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 6420223628153316507676) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 14227767368) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668568) (lf 140754334285892) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162439) (lf 7305793440084505690132) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 107762206408726) (lf 1106053)) (node (lf 30239724216359) (lf 9297969746852769595420) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292319) (lf 138553498501216) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 130852286480464) (lf 1990819) (lf 1990819))) (node (node (lf 79174032212100) (lf 810737553593761820) (lf 129755526299716) (lf 79174032212100)) (node (lf 3020251173) (lf 963857187447832606) (lf 3020251173) (lf 3020251173)) (node (lf 15906463941) (lf 1130485979371716622) (lf 15906463941) (lf 15906463941)) (node (lf 1639378441399468076) (lf 118756383326216) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 5435957263) (lf 12886237248) (lf 7969822193439333613606) (lf 5435957263)) (node (lf 101716973740181) (lf 95669054717996) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 1130522263792844822) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1112522164304265398) (lf 9003074032256896827400) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3825377289) (lf 783705505234534416) (lf 1153049061244076102) (lf 3825377289)) (node (lf 101717107974313) (lf 105565196386356) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056395) (lf 1044926383417786406) (lf 2056395) (lf 2056395)) (node (lf 3522841) (lf 8560027918612425900046) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 828744800177422358) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 9298113862040845713436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 1130511267736879112) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 1130534363923857512) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887652990688889487364) (lf 10940039198) (lf 15972810832) (lf 9887652990688889487364)) (node (lf 1433647) (lf 6420241649148895789096) (lf 1433647) (lf 1433647)) (node (lf 100948774286038799349235726) (lf 1130531059349127182) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1648378493627318318) (lf 7231871349203642138632) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 14161191059) (lf 14362632278) (lf 7305793459875714990136) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 963864884029227052) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 16845930564) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 129751768203276) (lf 1024123) (lf 1024123))) (node (node (lf 10478164998020038606868) (lf 864770298124697616) (lf 1153055659521900632) (lf 10478164998020038606868)) (node (lf 1564861) (lf 9298023804341949300790) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 1130522266074546232) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 140747018469390) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 118758262374436) (lf 13221798021)) (node (lf 7046766629) (lf 92369580261406) (lf 7046766629) (lf 7046766629)) (node (lf 127008023044231) (lf 698136016963354636) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798663) (lf 7231754255613330292744) (lf 7986798663) (lf 7986798663))) (node (node (lf 10537246853) (lf 1135001675037114412) (lf 17181802604) (lf 10537246853)) (node (lf 4362461229) (lf 7084360464600666636328) (lf 4362461229) (lf 4362461229)) (node (lf 16309215443) (lf 1130494775867523092) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 882780299124572168) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283269) (lf 9297861653864642740240) (lf 8560262128882793775160) (lf 117110136283269)) (node (lf 135802505339063) (lf 819750794525327406) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288981) (lf 16846340214) (lf 6510288981) (lf 6510288981)) (node (lf 17249050817) (lf 1062926485121794060) (lf 17249050817) (lf 17249050817))) (node (node (lf 122606218043535) (lf 138548129792016) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548349) (lf 8265096213702441074752) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 972885282054144068) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3350935) (lf 129752305074196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 135251071254566) (lf 13355786375)) (node (lf 128104447385737) (lf 7822230222052832739358) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852101) (lf 85221547048972) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047028777) (lf 9002677715489687502856) (lf 7047028777) (lf 7047028777))) (node (node (lf 96216999387271) (lf 954862087988478004) (lf 7305739405685070168100) (lf 96216999387271)) (node (lf 12148170899) (lf 11274879016) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 1130538756333289492) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 972852292208951304) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782145171) (lf 7822176171160722800656) (lf 140750642348100) (lf 118209782145171)) (node (lf 3825655861) (lf 1008901980485697582) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 1071946881670430756) (lf 761939) (lf 761939)) (node (lf 3227913) (lf 91268994875406) (lf 3227913) (lf 3227913))) (node (node (lf 88255274378863047984037892) (lf 92369446043676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685058205) (lf 15033172040) (lf 12685058205) (lf 12685058205)) (node (lf 827459) (lf 1130522267014070342) (lf 827459) (lf 827459)) (node (lf 3342663) (lf 891794095449096212) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 135249997512726) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 864776895597117468) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197744825) (lf 1130481580922486792) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852597349) (lf 135250333057104) (lf 7852597349) (lf 7852597349))) (node (node (lf 92368641532036) (lf 1008895937198424092) (lf 17181474884) (lf 92368641532036)) (node (lf 7315234829) (lf 963857187447881758) (lf 7315234829) (lf 7315234829)) (node (lf 14832672909) (lf 1130493675953225742) (lf 14832672909) (lf 14832672909)) (node (lf 16980484331) (lf 134149546344456) (lf 16980484331) (lf 16980484331))) (node (node (lf 5435957257) (lf 1335368) (lf 882796791798988838) (lf 5435957257)) (node (lf 134702322573461) (lf 7896017206044386557996) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215052822) (lf 1098963531296833558) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986913369) (lf 1153056753664835592) (lf 7986913369) (lf 7986913369))) (node (node (lf 1261056277933637652) (lf 9297942718657935556624) (lf 1044953867785797712) (lf 1261056277933637652)) (node (lf 105565532897460) (lf 8265096207105371308084) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321749) (lf 1130534359494672422) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 8560036925811680657422) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3260777) (lf 1153022669743390742) (lf 2483200005)) (node (lf 2751782949) (lf 123155772080156) (lf 2751782949) (lf 2751782949)) (node (lf 11953940559313576148996) (lf 137997836746760) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 1130538761970434152) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743115) (lf 92369916067880) (lf 127557845188696) (lf 95117487743115)) (node (lf 61026049777679) (lf 774711500119310376) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523123217) (lf 1098963530759962638) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040911023) (lf 8560036922513145774088) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 15033720928) (lf 1153029269094957112) (lf 1220629)) (node (lf 65424767508519) (lf 1135001672419491884) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061472918) (lf 2056272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 6789140486433576091660) (lf 2072701) (lf 2072701))) (node (node (lf 846763051944411276) (lf 9298023783451228373008) (lf 1153056760107286632) (lf 846763051944411276)) (node (lf 2056381) (lf 12214403126) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 1071957876786708536) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 1153040261392826382) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543577607) (lf 3277175) (lf 134151425392676) (lf 1543577607)) (node (lf 3825541129) (lf 7895981169550786134046) (lf 3825541129) (lf 3825541129)) (node (lf 1035945575395639430) (lf 10403020812) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 78074452492296) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171471) (lf 810743601377476654) (lf 135256305746036) (lf 1171471)) (node (lf 4362461201) (lf 9297969753449839362088) (lf 4362461201) (lf 4362461201)) (node (lf 1744981) (lf 1130511268542185492) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 8781532959386884407304) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087049461892) (lf 6420178585559972954128) (lf 1153056756886061112) (lf 954862087049461892)) (node (lf 100617327796375) (lf 100067235512366) (lf 100617327796375) (lf 100617327796375)) (node (lf 729173) (lf 1130494776941264932) (lf 729173) (lf 729173)) (node (lf 3162371) (lf 9003056020057410568204) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552459918) (lf 6715326497336932417564) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389140541) (lf 117660629778496) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457315920) (lf 1130533261996294212) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506497) (lf 17181081620) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208417415) (lf 774698305241579536) (lf 12348686392) (lf 11208417415)) (node (lf 1044928033423917192) (lf 98966650126366) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933166948361) (lf 1044920335097200652) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108541542568) (lf 7305586267904576503816) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 6420178585566483398790) (lf 12080144436) (lf 8560172045895129923620) (lf 6420178585566483398790)) (node (lf 16308920467) (lf 116559507521576) (lf 16308920467) (lf 16308920467)) (node (lf 134704738771093) (lf 738675561106538518) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513980596) (lf 1098953083654373384) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118209782145159) (lf 6420241635954756255760) (lf 972886377069412422) (lf 118209782145159)) (node (lf 3825655849) (lf 117659421818926) (lf 3825655849) (lf 3825655849)) (node (lf 1827037) (lf 1107975678689460260) (lf 1827037) (lf 1827037)) (node (lf 3195149) (lf 9530114062) (lf 3195149) (lf 3195149))) (node (node (lf 95119098552453) (lf 8264916049926136627228) (lf 95119098552453) (lf 95119098552453)) (node (lf 16980091037) (lf 1008923970718318670) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 1071965573368102982) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457359) (lf 1044916484390387732) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 7231862349700968775702) (lf 1204363)) (node (lf 127005338443943) (lf 9298023790048298139676) (lf 127005338443943) (lf 127005338443943)) (node (lf 1153027620231151800) (lf 16845438984) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 1130531064315183192) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 756691603313459230) (lf 129755660517446) (lf 13624254603)) (node (lf 130304812884133) (lf 7896161313535881281566) (lf 130304812884133) (lf 130304812884133)) (node (lf 129755929673868) (lf 1130504671069667342) (lf 129755929673868) (lf 129755929673868)) (node (lf 15906676909) (lf 7305649318299359805448) (lf 15906676909) (lf 15906676909))) (node (node (lf 79724123619464) (lf 117653516173379) (lf 1044926379995037734) (lf 79724123619464)) (node (lf 101716973625493) (lf 100067101294636) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 11007123492) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986683961) (lf 6051207673089068548108) (lf 7986683961) (lf 7986683961))) (node (node (lf 237595) (lf 810727102596153360) (lf 140753058463824) (lf 237595)) (node (lf 516157) (lf 117659824472116) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 1130538757541249062) (lf 6241820701) (lf 6241820701)) (node (lf 3440927) (lf 8560117990604973473806) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3195245) (lf 140747555340310) (lf 10000343173)) (node (lf 3825541159) (lf 6641584558137745408030) (lf 3825541159) (lf 3825541159)) (node (lf 14295801989) (lf 1130533257969762312) (lf 14295801989) (lf 14295801989)) (node (lf 1892455) (lf 1099009161364930670) (lf 1892455) (lf 1892455))) (node (node (lf 11610988683) (lf 878297596391964716) (lf 135254426697816) (lf 11610988683)) (node (lf 131403384938639) (lf 6715398561528040243240) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513262256791076880) (lf 698140415546802196) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 17248936169) (lf 7231952413996934955016) (lf 17248936169) (lf 17248936169))) (node (node (lf 5704687637) (lf 6198808649475800924176) (lf 8781541992974418231352) (lf 5704687637)) (node (lf 93696104730989123407855638) (lf 116559775957036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 16846094424) (lf 5973401685) (lf 5973401685)) (node (lf 114852565098911132447113276) (lf 747674509326467084) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8117414155484147122316) (lf 963849490866438160) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056383) (lf 8265105215404137693238) (lf 2056383) (lf 2056383)) (node (lf 6376054863) (lf 1107986671658254392) (lf 6376054863) (lf 6376054863)) (node (lf 3391797) (lf 1153003977911222292) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 107763280150566) (lf 2617368583)) (node (lf 101716168335525) (lf 7084333437505344225310) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 747682759690207244) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 7969633025762309292040) (lf 16040911047) (lf 16040911047))) (node (node (lf 43432789794827) (lf 1008901984982138926) (lf 7305658340891777351716) (lf 43432789794827)) (node (lf 4362412049) (lf 7896026211044618059816) (lf 4362412049) (lf 4362412049)) (node (lf 64327135043605) (lf 972862741596012564) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 891787498379329544) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080563219) (lf 711647910793822224) (lf 9076689904751377694788) (lf 2080563219)) (node (lf 9076653869361651925142) (lf 8265006131814288850990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729161) (lf 1130511269615927332) (lf 729161) (lf 729161)) (node (lf 3350935) (lf 9002677718788222386190) (lf 3350935) (lf 3350935))) (node (node (lf 1351843) (lf 7895918118056491204636) (lf 1351843) (lf 1351843)) (node (lf 4094009373) (lf 117653516173384) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564942040) (lf 1130537660042870852) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195205) (lf 828743700665794580) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 954842291477438480) (lf 130854232637496) (lf 1122313)) (node (lf 3154485291) (lf 100066161770526) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 1130534357749841932) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 8707538817509052563464) (lf 16040943819) (lf 16040943819))) (node (node (lf 783713206245908614) (lf 12215148598) (lf 8707755005684329529380) (lf 783713206245908614)) (node (lf 64325255864357) (lf 138549740404776) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 828744803063103510) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 8707836055084459556872) (lf 2023543) (lf 2023543))) (node (node (lf 963870385950048390) (lf 774698305979777040) (lf 1098987168514834502) (lf 963870385950048390)) (node (lf 3825639465) (lf 819754093060210740) (lf 3825639465) (lf 3825639465)) (node (lf 1810587) (lf 882796796832153638) (lf 1810587) (lf 1810587)) (node (lf 3244303) (lf 130851414065166) (lf 3244303) (lf 3244303))) (node (node (lf 99517413499013) (lf 8264925057125391384604) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592287) (lf 16912449614) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 1107994370387132486) (lf 1876163) (lf 1876163)) (node (lf 3342675) (lf 8707908119275567382548) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 90117) (lf 3408215) (lf 90170020102166) (lf 90117)) (node (lf 8412526037914533249156) (lf 810733700068573212) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575599) (lf 138552693194836) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 127553751547984) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454791) (lf 9664225296) (lf 13153992772) (lf 92918464454791)) (node (lf 15772016811) (lf 9298023791147809767454) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 140747891376140) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590572) (lf 107761266884616) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 44531361898509) (lf 1008911880586788928) (lf 9003056033251550101540) (lf 44531361898509)) (node (lf 93091568025198314593337364) (lf 7895990184446622285868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 1130512368188047382) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928259798) (lf 9076842994153359736840) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3825393673) (lf 6641611572038928285712) (lf 9076770970644182138950) (lf 3825393673)) (node (lf 532537) (lf 7896071253637961613364) (lf 532537) (lf 532537)) (node (lf 1728715) (lf 137999850012710) (lf 1728715) (lf 1728715)) (node (lf 3408153) (lf 6789140487533087719438) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3514795) (lf 6789149499130388987926) (lf 872488965)) (node (lf 127005338427527) (lf 963856087936253980) (lf 127005338427527) (lf 127005338427527)) (node (lf 581699) (lf 828747552714588168) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 1130538760896692312) (lf 15906709733) (lf 15906709733))) (node (node (lf 15944059559947) (lf 954849988058832926) (lf 14496235600) (lf 15944059559947)) (node (lf 1062952877763674252) (lf 117658348077086) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523106831) (lf 137998239399950) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676909) (lf 9002749773083725561864) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 1135023665269669972) (lf 8707908129171172032550) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 105564659515436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 16845832248) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338862694456) (lf 108861046964236) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1269899) (lf 7084369458605781860368) (lf 9076843038133824847960) (lf 1269899)) (node (lf 1007679) (lf 864791189248278582) (lf 1007679) (lf 1007679)) (node (lf 15101304989) (lf 1130512370469748792) (lf 15101304989) (lf 15101304989)) (node (lf 3227941) (lf 9076689875064563744782) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3211631) (lf 107763145932836) (lf 13221601413)) (node (lf 57727112241161) (lf 7895963155152276619294) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217785703672605851654) (lf 1107970729612066824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986864231) (lf 1130538762775740532) (lf 7986864231) (lf 7986864231))) (node (node (lf 10537279629) (lf 94568939372588) (lf 17181769832) (lf 10537279629)) (node (lf 1071961176664227982) (lf 7895990182247599030312) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150867) (lf 738675560972320788) (lf 14430150867) (lf 14430150867)) (node (lf 17181802728) (lf 9076626821371245559816) (lf 17181802728) (lf 17181802728))) (node (node (lf 99516339626117) (lf 702640711539064848) (lf 1071957873766563896) (lf 99516339626117)) (node (lf 135802102669491) (lf 8264952088618760306734) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401673) (lf 16846274670) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513899808129212) (lf 891789697402585100) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10551960982613777399822) (lf 116557896908816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056363) (lf 954868679756546112) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 1130512371275055172) (lf 14967038111) (lf 14967038111)) (node (lf 3506487) (lf 9932767252) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597689991) (lf 3441021) (lf 129753513033766) (lf 9597689991)) (node (lf 128104447402121) (lf 9297942726354516951070) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745223) (lf 1130511268005314572) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 7305577260705321746440) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365067) (lf 819754099167117364) (lf 9076545771971115532324) (lf 87420906365067)) (node (lf 1466419) (lf 954855485617012776) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 1071941933398343700) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664576181) (lf 9002902895471056437256) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47832447049751) (lf 7084306408210998558736) (lf 1071964470836330564) (lf 47832447049751)) (node (lf 35737953558581) (lf 963865983540854830) (lf 35737953558581) (lf 35737953558581)) (node (lf 15034163414) (lf 1044925283906158628) (lf 15034163414) (lf 15034163414)) (node (lf 3383707) (lf 9076473702282449567758) (lf 3383707) (lf 3383707))) (node (node (lf 29140078370853) (lf 6641584557038233780252) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559197) (lf 1008923970718318664) (lf 12953559197) (lf 12953559197)) (node (lf 140752589652184) (lf 108862053679174) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211591) (lf 882786896194338836) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 108861718052886) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 98966515908636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819226783) (lf 698134917183275016) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 138004682096720) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 756683911430455428) (lf 864780749122306076) (lf 130855037943876) (lf 756683911430455428)) (node (lf 4094009381) (lf 1134993975838048286) (lf 4094009381) (lf 4094009381)) (node (lf 13624713357) (lf 10403037198) (lf 13624713357) (lf 13624713357)) (node (lf 16980484331) (lf 127552476479496) (lf 16980484331) (lf 16980484331))) (node (node (lf 1140957193) (lf 12885450816) (lf 8560118003799113007142) (lf 1140957193)) (node (lf 134702591025331) (lf 7084360466799689891884) (lf 134702591025331) (lf 134702591025331)) (node (lf 103366625961301253300994070) (lf 1044920335768289302) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805122822326) (lf 1153051256106614792) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 5972860937) (lf 7822203192758487072784) (lf 1153051260267364422) (lf 5972860937)) (node (lf 106115288719529) (lf 954862082686779444) (lf 106115288719529) (lf 106115288719529)) (node (lf 1663131) (lf 1130531060959739942) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 8781388847497343172622) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 7969822184643240591382) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 116558702215196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 891797947497889800) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1099005862830047336) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887652997285959254020) (lf 10603749406) (lf 16375513168) (lf 9887652997285959254020)) (node (lf 3154436111) (lf 6641602578033813061672) (lf 3154436111) (lf 3154436111)) (node (lf 100949364644900102929432590) (lf 1130533258372415502) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503516619794991923246) (lf 7305658325498614562824) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013723795) (lf 14362001475) (lf 882806687403638840) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 11543314476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 13288824902) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072827) (lf 134149814779916) (lf 2072827) (lf 2072827))) (node (node (lf 10478164998020038606860) (lf 864770298527350800) (lf 1153056759033544792) (lf 10478164998020038606860)) (node (lf 1548467) (lf 105565330604086) (lf 1548467) (lf 1548467)) (node (lf 2072797) (lf 1044936279022436408) (lf 2072797) (lf 2072797)) (node (lf 3211559) (lf 8560262105793049591822) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 127554355527716) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 6420241643651337650206) (lf 31338833158153) (lf 31338833158153)) (node (lf 126458200121538) (lf 698139315498287116) (lf 126458200121538) (lf 126458200121538)) (node (lf 7986798631) (lf 630578719991365640) (lf 7986798631) (lf 7986798631))) (node (node (lf 11610988677) (lf 11543085091) (lf 134156391448686) (lf 11610988677)) (node (lf 3154485265) (lf 810740296735686696) (lf 3154485265) (lf 3154485265)) (node (lf 14430134419) (lf 828747553519894548) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 7969876220142187741192) (lf 16443662547) (lf 16443662547))) (node (node (lf 810733704834072708) (lf 85771570872336) (lf 8781623057767711047736) (lf 810733704834072708)) (node (lf 101717107859607) (lf 819750794927980590) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 2097307) (lf 6510288981) (lf 6510288981)) (node (lf 141304224555201) (lf 1098955282677628940) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 855771350710796430) (lf 6198817663272125448220) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575925) (lf 9298113881832055013440) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600517712) (lf 1130522266879852612) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375425) (lf 130851816718356) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134610055) (lf 711647910458277904) (lf 17181229094) (lf 10134610055)) (node (lf 128105521160329) (lf 7896017198347805163550) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874309) (lf 137998105182220) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282128667113555558440) (lf 1153002877594271752) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96217938927759) (lf 1008905283517022260) (lf 8560118002699601379364) (lf 96217938927759)) (node (lf 16308936883) (lf 1008898681950814248) (lf 16308936883) (lf 16308936883)) (node (lf 121510599237781) (lf 10403102742) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664330421) (lf 1044909887320621064) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615985488007) (lf 8264898028930557345808) (lf 8560262135479863541828) (lf 100615985488007)) (node (lf 4362543159) (lf 11677581358) (lf 4362543159) (lf 4362543159)) (node (lf 1007709) (lf 1130534359360454692) (lf 1007709) (lf 1007709)) (node (lf 3293449) (lf 101164599672846) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414891845003001860) (lf 6420241642551826022428) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091061) (lf 16912449608) (lf 16980091061) (lf 16980091061)) (node (lf 876647) (lf 1044943975603830854) (lf 876647) (lf 876647)) (node (lf 3375433) (lf 8560181044298291658772) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 17181098006) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 7822284264148849655836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197728441) (lf 1130484879457419272) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 138005219033168) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 1134996726765027356) (lf 13288210502) (lf 1006739467)) (node (lf 59926403915789) (lf 1008893184392675358) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906414733) (lf 747682759824424974) (lf 15906414733) (lf 15906414733)) (node (lf 15906726061) (lf 135249057988616) (lf 15906726061) (lf 15906726061))) (node (node (lf 10035389073414974177288) (lf 589891) (lf 1153029267886997542) (lf 10035389073414974177288)) (node (lf 103916265447589) (lf 9297969755648862617644) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748167) (lf 1130537656955863062) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913337) (lf 78074720927756) (lf 7986913337) (lf 7986913337))) (node (node (lf 10330573028832359645192) (lf 95667175669776) (lf 1108004263508508752) (lf 10330573028832359645192)) (node (lf 101717040857256) (lf 9298113875234985246772) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389402717) (lf 1098969578946330662) (lf 8389402717) (lf 8389402717)) (node (lf 3522845) (lf 7305739393590442262542) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 9002893895968383074326) (lf 4630683653)) (node (lf 31338833174565) (lf 138548935098396) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 1130522262853320712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 140753058881640) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731940491) (lf 1134999476013858856) (lf 129756868477016) (lf 9731940491)) (node (lf 96218744414351) (lf 7895981175048344272936) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412305) (lf 1107970730014720014) (lf 53331750412305) (lf 53331750412305)) (node (lf 131407344877742) (lf 8707610875103090622472) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1946329107) (lf 15033172035) (lf 891813886658396216) (lf 1946329107)) (node (lf 65424767508503) (lf 11543363628) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 14496235547) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675347516) (lf 7305649320498383061004) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 990878240020267148) (lf 105562780467216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564851) (lf 1008906378532208694) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 1130534360702631992) (lf 6510338135) (lf 6510338135)) (node (lf 3178801) (lf 9076842997451894620174) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617319431) (lf 3424633) (lf 135250937036836) (lf 2617319431)) (node (lf 7046897705) (lf 9297933719155262193694) (lf 7046897705) (lf 7046897705)) (node (lf 1035945575395639430) (lf 16845471756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 6051171642093026263048) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603766799) (lf 864786796906020910) (lf 17181868148) (lf 25840603766799)) (node (lf 4362444841) (lf 98967321215016) (lf 4362444841) (lf 4362444841)) (node (lf 64327403610181) (lf 891797948303196180) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 9002893888271801679880) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230220957683957892) (lf 6641539514444890226704) (lf 891820483728162884) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 864786791201767470) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 828752501791981604) (lf 6510288969) (lf 6510288969)) (node (lf 3195139) (lf 1153049057351761932) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140077751713934) (lf 7084261378811794538524) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 9298167925027583557696) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401323098192) (lf 1071964473856475204) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522881) (lf 8707601874500905631764) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355901063) (lf 783715955024183312) (lf 118759604551736) (lf 13355901063)) (node (lf 1044936279962468488) (lf 7084369466302363254814) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259970569) (lf 1130531059214909452) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 675614716265152520) (lf 7449976939) (lf 7449976939))) (node (node (lf 711647915559436422) (lf 864791194952532022) (lf 1153029267752779812) (lf 711647915559436422)) (node (lf 8929043885775664726162) (lf 117659019165736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 1130493676490096662) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513849524) (lf 1107960283043332104) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 819742003734659206) (lf 6641602564839673528336) (lf 1044943972181082182) (lf 819742003734659206)) (node (lf 466999) (lf 123156980039726) (lf 466999) (lf 466999)) (node (lf 1810643) (lf 1130538757407031332) (lf 1810643) (lf 1810643)) (node (lf 3244301) (lf 118756785979406) (lf 3244301) (lf 3244301))) (node (node (lf 125905692598437) (lf 9297933718055750565916) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 1135024762163740750) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1130534361642156102) (lf 1892581) (lf 1892581)) (node (lf 3178833) (lf 1098959680724140052) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 7305649325995941199894) (lf 1335435)) (node (lf 100616656707719) (lf 105563585773596) (lf 100616656707719) (lf 100616656707719)) (node (lf 140750441922748) (lf 738675560167014408) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693605) (lf 1130533263338471512) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 774708756708950046) (lf 130855172161606) (lf 11476787339)) (node (lf 130303739076749) (lf 9298113863140357341214) (lf 130303739076749) (lf 130303739076749)) (node (lf 129757137682572) (lf 882790748645785614) (lf 129757137682572) (lf 129757137682572)) (node (lf 2072813) (lf 7969732104954111623176) (lf 2072813) (lf 2072813))) (node (node (lf 79724123619464) (lf 138546787237955) (lf 140748629082150) (lf 79724123619464)) (node (lf 134702591025317) (lf 864785691690139692) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653084887) (lf 16845668388) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852597337) (lf 90169349013516) (lf 7852597337) (lf 7852597337))) (node (node (lf 253979) (lf 810727102998806544) (lf 140753326932048) (lf 253979)) (node (lf 499739) (lf 9298167918430513791028) (lf 499739) (lf 499739)) (node (lf 8389369885) (lf 140748629696550) (lf 8389369885) (lf 8389369885)) (node (lf 3473695) (lf 8781478919489890746382) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074084997) (lf 3244397) (lf 8707908120375079010326) (lf 11074084997)) (node (lf 2751782921) (lf 6715371534432717832222) (lf 2751782921) (lf 2751782921)) (node (lf 1026937276495052932) (lf 1071941932593037320) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449944167) (lf 1130537662861443182) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321394720901) (lf 810742501865848876) (lf 17181638744) (lf 86321394720901)) (node (lf 855780147877691534) (lf 7084333443002902364200) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396644407632502259728) (lf 1130485979774369812) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17248919785) (lf 7305739390291907379208) (lf 17248919785) (lf 17248919785))) (node (node (lf 46732801187861) (lf 6346382602065745772560) (lf 9076689898154307928120) (lf 46732801187861)) (node (lf 93696104703966975552176150) (lf 9298122878036193493036) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401685) (lf 15570526312) (lf 5973401685) (lf 5973401685)) (node (lf 141304224719085) (lf 7305739392490930634764) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1302559) (lf 9664266256) (lf 1302559) (lf 1302559)) (node (lf 1466539) (lf 117659958689846) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 1130538758749208632) (lf 6376054815) (lf 6376054815)) (node (lf 3424565) (lf 90169885884436) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 108862791794726) (lf 4764852231)) (node (lf 92919941079177) (lf 783713201413275678) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 1130494775330652172) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 8559928836122088685576) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863667727) (lf 1135002774548742190) (lf 7969741127546529169444) (lf 43433863667727)) (node (lf 1369129474180087848) (lf 8264961092519480180776) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 102762974726248130400632900) (lf 1130522263658627092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566517) (lf 7969885227341442498568) (lf 8389566517) (lf 8389566517))) (node (node (lf 3691241495) (lf 86871082516496) (lf 1153030369411907652) (lf 3691241495)) (node (lf 9076626847213796245654) (lf 9298023799943902789678) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 891802896575283236) (lf 123709622509781) (lf 123709622509781)) (node (lf 3449251) (lf 82472901722126) (lf 3449251) (lf 3449251))) (node (node (lf 1368227) (lf 8264852999531353325596) (lf 1368227) (lf 1368227)) (node (lf 8389107757) (lf 639048) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095064) (lf 1107993270875504708) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227973) (lf 8707691946493453205524) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2751602697) (lf 1008895936393117712) (lf 134152767569976) (lf 2751602697)) (node (lf 11745468587) (lf 864777994706092062) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 1098963530625744908) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 1153003977105915912) (lf 16040943787) (lf 16040943787))) (node (node (lf 783713206178758790) (lf 12214362166) (lf 9002902910864219226148) (lf 783713206178758790)) (node (lf 64325255864341) (lf 6641611587432091074604) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 1130504671606538262) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 8781623031379431981064) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870386419851398) (lf 7822194185559232315408) (lf 1107994367903793222) (lf 963870386419851398)) (node (lf 3825639465) (lf 8264961099116549947444) (lf 3825639465) (lf 3825639465)) (node (lf 1827027) (lf 1130511269750145062) (lf 1827027) (lf 1827027)) (node (lf 3326223) (lf 134149948997646) (lf 3326223) (lf 3326223))) (node (node (lf 125906229502117) (lf 9297942725255005323292) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 9298122900026426048596) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 1130538759688732742) (lf 1876131) (lf 1876131)) (node (lf 3391829) (lf 9003056024455457079316) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 91269531746326) (lf 90119)) (node (lf 8412526040113556504708) (lf 7896017197248293535772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 123159664394326) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 138004279394384) (lf 1990891) (lf 1990891))) (node (node (lf 92918464454789) (lf 756694358065217564) (lf 118760409858116) (lf 92918464454789)) (node (lf 8633859947400709554314) (lf 105563719991326) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1925323) (lf 698139315632504846) (lf 1925323) (lf 1925323)) (node (lf 1639370194860933164) (lf 108860778528776) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1140973577) (lf 1135012670153392192) (lf 1153049058962374692) (lf 1140973577)) (node (lf 93091568025198314593222676) (lf 8264925065921484406828) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426781003847) (lf 85222218137622) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805928259766) (lf 1153049057083326472) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5972877321) (lf 7084333429808762830864) (lf 1153040265150922822) (lf 5972877321)) (node (lf 466985) (lf 8265006135112823734324) (lf 466985) (lf 466985)) (node (lf 2056403) (lf 972868789379727398) (lf 2056403) (lf 2056403)) (node (lf 3424537) (lf 7231862345302922264590) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 7305658333195195957270) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 10469621788) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 614467) (lf 1130504670667014152) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 1130533264412213352) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559941) (lf 1134996726899245086) (lf 15570108496) (lf 15944059559941)) (node (lf 8707709974640019669132) (lf 123155906297886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028331806735) (lf 972862741193359374) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980484269) (lf 9076536749378697986056) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 14228414548) (lf 9003056034351061729318) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 94563235069996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 13153894427) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693418338057388088) (lf 9395896332) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1286173) (lf 8264961079325340647440) (lf 1153049062452035672) (lf 1286173)) (node (lf 1007667) (lf 7822284278442500816950) (lf 1007667) (lf 1007667)) (node (lf 1810645) (lf 101165472284728) (lf 1810645) (lf 1810645)) (node (lf 3309861) (lf 1153030365788028942) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3244399) (lf 108862657576996) (lf 11074183301)) (node (lf 3825541157) (lf 8264898036627138740254) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 1130538755527983112) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 140753998405750) (lf 7449927751) (lf 7449927751))) (node (node (lf 11611021453) (lf 963877534184423468) (lf 134156257230956) (lf 11611021453)) (node (lf 8781505959233624260750) (lf 8264925063722461151272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309199059) (lf 1130493676355878932) (lf 16309199059) (lf 16309199059)) (node (lf 1990771) (lf 1153022668803866632) (lf 1990771) (lf 1990771))) (node (node (lf 117108525670533) (lf 702640711941718032) (lf 1107986671322398776) (lf 117108525670533)) (node (lf 105015777091751) (lf 98967723868206) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401673) (lf 16846323828) (lf 5973401673) (lf 5973401673)) (node (lf 9335178535360133824700) (lf 8707754992490189996044) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 86441664369572064459407374) (lf 117657408552976) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056347) (lf 12885491776) (lf 2056347) (lf 2056347)) (node (lf 123160269340830) (lf 107762542051396) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391803) (lf 118757188632596) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 3506557) (lf 130853024677926) (lf 10134560903)) (node (lf 101716168319113) (lf 95668115193886) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964745) (lf 891797947766325260) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 666607517010395144) (lf 1908841) (lf 1908841))) (node (node (lf 96216999387275) (lf 864790095440904244) (lf 1153012775078117412) (lf 96216999387275)) (node (lf 3691421747) (lf 963862685005971496) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 1130534358286712852) (lf 119311307530437) (lf 119311307530437)) (node (lf 134706483601589) (lf 9076689871766028861448) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100615985488019) (lf 756683907067609104) (lf 1098986069003206724) (lf 100615985488019)) (node (lf 31339772813353) (lf 11677532206) (lf 31339772813353) (lf 31339772813353)) (node (lf 15034163412) (lf 1130531060825522212) (lf 15034163412) (lf 15034163412)) (node (lf 3178761) (lf 1153003977508569102) (lf 3178761) (lf 3178761))) (node (node (lf 88253503491431971867082756) (lf 7822176177757792567324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980123837) (lf 1135024762163740744) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 138001997496390) (lf 843877) (lf 843877)) (node (lf 3227975) (lf 8560172037099036901396) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 10066984982) (lf 1204357)) (node (lf 88859811120685952419553314) (lf 7084369465202851627036) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1581121) (lf 1130480481410842632) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 134150821412944) (lf 1876069) (lf 1876069))) (node (node (lf 92368171745412) (lf 89620667236380) (lf 134153572876356) (lf 92368171745412)) (node (lf 3020201997) (lf 10603790366) (lf 3020201997) (lf 3020201997)) (node (lf 15906463885) (lf 16845488142) (lf 15906463885) (lf 15906463885)) (node (lf 1941739) (lf 129751499767816) (lf 1941739) (lf 1941739))) (node (node (lf 44531361882121) (lf 10939383880) (lf 9076626837863919976486) (lf 44531361882121)) (node (lf 99517816152213) (lf 810742495758942252) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 1130531059885998102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1112522164304265398) (lf 1153052355618258952) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5973155861) (lf 7895990169053459496976) (lf 1153055658313941062) (lf 5973155861)) (node (lf 106115288703145) (lf 12080185396) (lf 106115288703145) (lf 106115288703145)) (node (lf 9224371956932425629850) (lf 1130533259983028262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 9002749776382260445198) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 8560117995003019984918) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 9298122869240100470812) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728707) (lf 1130512367248523272) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 1130537662458789992) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887652997286160605188) (lf 774711505823563816) (lf 16509747280) (lf 9887652997286160605188)) (node (lf 7449468967) (lf 7084324435803647606824) (lf 7449468967) (lf 7449468967)) (node (lf 100949364644899552838074382) (lf 1071941932995690510) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1648378493358686254) (lf 747672310303211528) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14161207443) (lf 1135030262339436640) (lf 7969876246530466807864) (lf 14161207443)) (node (lf 1499191) (lf 954857684640317484) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 16845946950) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056435) (lf 135249326424076) (lf 2056435) (lf 2056435))) (node (node (lf 85837127663780156267462668) (lf 7822284257551779889168) (lf 9003074085033454960744) (lf 85837127663780156267462668)) (node (lf 1548459) (lf 100060793208886) (lf 1548459) (lf 1548459)) (node (lf 1810589) (lf 1130531062167699512) (lf 1810589) (lf 1810589)) (node (lf 3227943) (lf 8781623034677966864398) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3482023) (lf 129753378816036) (lf 1105927)) (node (lf 57728185999397) (lf 7084324430306089467934) (lf 57728185999397) (lf 57728185999397)) (node (lf 117661100425350) (lf 1130484879725854732) (lf 117661100425350) (lf 117661100425350)) (node (lf 6912794663) (lf 8707493781512778776584) (lf 6912794663) (lf 6912794663))) (node (node (lf 11611119757) (lf 11544059948) (lf 135255903092846) (lf 11611119757)) (node (lf 4362461225) (lf 7822230227550390878248) (lf 4362461225) (lf 4362461225)) (node (lf 16309182611) (lf 1130504671472320532) (lf 16309182611) (lf 16309182611)) (node (lf 16443662515) (lf 8560172030501967134728) (lf 16443662515) (lf 16443662515))) (node (node (lf 954848892909928580) (lf 6198817656675055681552) (lf 9076770962947600744504) (lf 954848892909928580)) (node (lf 135802102669479) (lf 7896026214343152943150) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 2097403) (lf 5973385289) (lf 5973385289)) (node (lf 17248821441) (lf 140746884251660) (lf 17248821441) (lf 17248821441))) (node (node (lf 999886538786652302) (lf 6420178592157042720796) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575917) (lf 116561118134336) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348696) (lf 1044942876092203076) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408193) (lf 134150351650836) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 756694357259911184) (lf 107764488110136) (lf 11208351879)) (node (lf 828755251310133384) (lf 8264952079822667284510) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535120437257) (lf 972862741059141644) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257833) (lf 82472499068936) (lf 15638257833) (lf 15638257833))) (node (node (lf 96217938911371) (lf 1135006073083625524) (lf 8707691955289546227748) (lf 96217938911371)) (node (lf 12282388627) (lf 11274928168) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771141) (lf 10067337238) (lf 134704738771141) (lf 134704738771141)) (node (lf 134705544077493) (lf 1062924286098538504) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118208171532423) (lf 9297915697060171284496) (lf 1153049061109858372) (lf 118208171532423)) (node (lf 4362543159) (lf 9298113871936450363438) (lf 4362543159) (lf 4362543159)) (node (lf 778323) (lf 1098968479434702884) (lf 778323) (lf 778323)) (node (lf 3326217) (lf 107761669537806) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414894044026257412) (lf 774704902646890524) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12684992669) (lf 963886874261880910) (lf 12684992669) (lf 12684992669)) (node (lf 843843) (lf 1130531063107223622) (lf 843843) (lf 843843)) (node (lf 3457353) (lf 9002902902068126203924) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 6125057705276382412822) (lf 1335431)) (node (lf 100617059377319) (lf 7896071240443822080028) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115624304824) (lf 1130485978969063432) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258149) (lf 17181139024) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 10940022812) (lf 118760544075846) (lf 9597722763)) (node (lf 130303739125925) (lf 1134993975838097438) (lf 130303739125925) (lf 130303739125925)) (node (lf 129757137682628) (lf 1130494775464869902) (lf 129757137682628) (lf 129757137682628)) (node (lf 16980484325) (lf 17180983304) (lf 16980484325) (lf 16980484325))) (node (node (lf 79724190736521) (lf 1597512) (lf 891803991053746214) (lf 79724190736521)) (node (lf 103916265447573) (lf 98967589650476) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415315) (lf 1130538756467507222) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986815065) (lf 81373255860236) (lf 7986815065) (lf 7986815065))) (node (node (lf 1261056277933637640) (lf 6715425569931664982032) (lf 140751984590928) (lf 1261056277933637640)) (node (lf 105565532897448) (lf 116560312827956) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510321693) (lf 1130537658029604902) (lf 6510321693) (lf 6510321693)) (node (lf 3359007) (lf 828740402130911246) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 1153030366324899862) (lf 4630814725)) (node (lf 22542605918217) (lf 6346436652957855711262) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940565910645915652) (lf 1044920334828765192) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369543845) (lf 1130534364192292972) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049483) (lf 11275624488) (lf 130856380121176) (lf 95118293049483)) (node (lf 131403384971431) (lf 8264916056523206393896) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750363153) (lf 1130538755930636302) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040960233) (lf 9002758780282980319240) (lf 16040960233) (lf 16040960233))) (node (node (lf 3557007381) (lf 16912769148) (lf 7969885253729721565240) (lf 3557007381)) (node (lf 65424633258023) (lf 8265096202707324796972) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 14496784472) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675216444) (lf 738667310071709708) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 990895282651873428) (lf 79170072281104) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564843) (lf 12214452278) (lf 1564843) (lf 1564843)) (node (lf 6510338127) (lf 1098979474550980664) (lf 6510338127) (lf 6510338127)) (node (lf 3211569) (lf 1153049057485979662) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 17181212708) (lf 4764803079)) (node (lf 7046766601) (lf 94568603549726) (lf 7046766601) (lf 7046766601)) (node (lf 44535120453701) (lf 738675560435449868) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 6124958618387998687240) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789811215) (lf 95668450951214) (lf 17181884534) (lf 43432789811215)) (node (lf 3020234769) (lf 7084369471799921393704) (lf 3020234769) (lf 3020234769)) (node (lf 48933972254741) (lf 1130512368053829652) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 9076680864566774104072) (lf 2007157) (lf 2007157))) (node (node (lf 954862087519248516) (lf 6715326490739862650896) (lf 7969885260326791331908) (lf 954862087519248516)) (node (lf 7010591510958326464662) (lf 7822284274044454305838) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 1130504672546062372) (lf 6510288969) (lf 6510288969)) (node (lf 3219847) (lf 1153055654421626892) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 711654508266242076) (lf 303139) (lf 303139)) (node (lf 4094074909) (lf 123158187999296) (lf 4094074909) (lf 4094074909)) (node (lf 141302345490649) (lf 1130534361507938372) (lf 141302345490649) (lf 141302345490649)) (node (lf 3547567) (lf 7231952420594004721684) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 810737552788455440) (lf 127555697705016) (lf 13356032135)) (node (lf 1044936279962452104) (lf 819741998432305182) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57730333810761) (lf 1130533258238197772) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 7969669054559328321544) (lf 16040960235) (lf 16040960235))) (node (node (lf 783705509597364358) (lf 107214598111286) (lf 7969885242734605287460) (lf 783705509597364358)) (node (lf 1482805) (lf 9298167911833444024360) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 747682760361295894) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1103514964915290292) (lf 140746615816200) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 963857191810515078) (lf 7084324422609508073488) (lf 1062958370958999622) (lf 963857191810515078)) (node (lf 4362543157) (lf 138550143057966) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 140748495478820) (lf 1810635) (lf 1810635)) (node (lf 3162383) (lf 127552879132686) (lf 3162383) (lf 3162383))) (node (node (lf 99517145063557) (lf 94568469331996) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592311) (lf 14362001486) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 1098987171132375110) (lf 1925349) (lf 1925349)) (node (lf 3211601) (lf 140747421122580) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335443) (lf 3440993) (lf 7969732112650693017622) (lf 1335443)) (node (lf 127004935774343) (lf 85767142047772) (lf 127004935774343) (lf 127004935774343)) (node (lf 140750441922744) (lf 1130493675550572552) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564549) (lf 1071975468972752984) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 810734798842003486) (lf 134153707094086) (lf 13624270987)) (node (lf 846771849111306380) (lf 116558836432926) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970471896088716) (lf 891797947900542990) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980484269) (lf 8560027915313891016712) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731948684) (lf 1335374) (lf 8560262118987189125158) (lf 9731948684)) (node (lf 134702591025301) (lf 7896071249239915102252) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 11141341222) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852597305) (lf 91268860657676) (lf 7852597305) (lf 7852597305))) (node (node (lf 1286299) (lf 7822230214356251344912) (lf 140753863868496) (lf 1286299)) (node (lf 1007677) (lf 123157382692916) (lf 1007677) (lf 1007677)) (node (lf 15101305045) (lf 882806692436803640) (lf 15101305045) (lf 15101305045)) (node (lf 3522847) (lf 9076626824669780443150) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221568645) (lf 3309933) (lf 1153049058022850582) (lf 13221568645)) (node (lf 7046766631) (lf 7084306415907579953182) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 1130534357481406472) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1108016360619688046) (lf 7986815079) (lf 7986815079))) (node (node (lf 95117487743109) (lf 819749701120606252) (lf 129757942218856) (lf 95117487743109)) (node (lf 1071961176664260774) (lf 783718698971414568) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513262256791027728) (lf 9932333076) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 15973843176) (lf 828737103596027912) (lf 15973843176) (lf 15973843176))) (node (node (lf 99516339626131) (lf 6420169578360718196752) (lf 1153030368606601272) (lf 99516339626131)) (node (lf 93696104730989123407757334) (lf 117659287601196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348809) (lf 16846225512) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445872513900345131228) (lf 8560117989505461846028) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10551816850382935736334) (lf 1134986279256702992) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1466523) (lf 123157516910646) (lf 1466523) (lf 1466523)) (node (lf 6375989279) (lf 140749837656120) (lf 6375989279) (lf 6375989279)) (node (lf 3522869) (lf 91269397528596) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2617434119) (lf 3375485) (lf 11140726822) (lf 2617434119)) (node (lf 128104447402149) (lf 783713201815928862) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852103) (lf 828747552983023628) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 8707502788712033533960) (lf 16577781959) (lf 16577781959))) (node (node (lf 81604190059559036492267526) (lf 11678277678) (lf 8560036937906308562980) (lf 81604190059559036492267526)) (node (lf 1369119578441187344) (lf 8265006128515753967656) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 102762089264516544363790356) (lf 1044920335634071572) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 8560181037701221892104) (lf 7852433461) (lf 7852433461))) (node (node (lf 5838725143) (lf 6346436645261274316816) (lf 972885277557784644) (lf 5838725143)) (node (lf 9076653869361651826838) (lf 105564793733166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866687700) (lf 1130512369127571492) (lf 123159866687700) (lf 123159866687700)) (node (lf 3482023) (lf 6051207674188580175886) (lf 3482023) (lf 3482023))) (node (node (lf 1400995) (lf 9297870667660967264284) (lf 1400995) (lf 1400995)) (node (lf 8389107741) (lf 1008922871206674504) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564942040) (lf 1130538759554515012) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293509) (lf 9002839851673342902292) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4899086345) (lf 1134996725959720976) (lf 135252279214136) (lf 4899086345)) (node (lf 11611234443) (lf 864777995108745246) (lf 11611234443) (lf 11611234443)) (node (lf 99135164195684672269221896) (lf 1130537656284774412) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9224444023324234301610) (lf 90169080578056) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187857) (lf 13087719478) (lf 1153030367264423972) (lf 1187857)) (node (lf 64324987297813) (lf 7084333445201925619756) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 882790749182656534) (lf 1761367) (lf 1761367)) (node (lf 13798700558169410289718) (lf 1153040260990173192) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1543675913) (lf 8264916043329066860560) (lf 140750776565830) (lf 1543675913)) (node (lf 466997) (lf 100067638165556) (lf 466997) (lf 466997)) (node (lf 1827019) (lf 891803996086911014) (lf 1827019) (lf 1827019)) (node (lf 3408145) (lf 135249460641806) (lf 3408145) (lf 3408145))) (node (node (lf 6641602578041397330052) (lf 95667980976156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309023) (lf 117661971955796) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 140750777180230) (lf 1925351) (lf 1925351)) (node (lf 3424597) (lf 1153049057888632852) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 101165136543766) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 8264952078723155656732) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 138552827412566) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 138004547862608) (lf 1925283) (lf 1925283))) (node (node (lf 756683911430455428) (lf 774708756574732316) (lf 127556503011396) (lf 756683911430455428)) (node (lf 1417261) (lf 86866653675550) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 698140415144149006) (lf 1663115) (lf 1663115)) (node (lf 1639378441399517228) (lf 9127460872) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 44531361898505) (lf 1135012667535679552) (lf 1153055656032239652) (lf 44531361898505)) (node (lf 101716973740197) (lf 9297942734051098345516) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 972862741730230294) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805928128694) (lf 8781713103371979554824) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 5973155863) (lf 783705504831881232) (lf 8707908146763358076998) (lf 5973155863)) (node (lf 106115288719541) (lf 9298023803242437673012) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 1130522264866586662) (lf 1728667) (lf 1728667)) (node (lf 3490073) (lf 7305649321597894688782) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3228003) (lf 7305739397988488773654) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 8265096193911231774748) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 680003) (lf 882790748243132424) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 1071984265065775208) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957921293) (lf 1134993975838007326) (lf 15838576720) (lf 24740957921293)) (node (lf 1062952877763625100) (lf 138549069316126) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028197523471) (lf 1044920335231418382) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 1153011673687425032) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 14227767363) (lf 1153049059096592422) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 954857684640268332) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 13154607172) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693417238545760312) (lf 127552744914956) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10478020865789331144716) (lf 100065222246416) (lf 1153052360986968152) (lf 10478020865789331144716)) (node (lf 94905178124558540946620442) (lf 8265006136212335362102) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353237) (lf 138001057972280) (lf 16980353237) (lf 16980353237)) (node (lf 3326245) (lf 972855590743834638) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 11006509092) (lf 13221666949)) (node (lf 2751766537) (lf 9297915704756752678942) (lf 2751766537) (lf 2751766537)) (node (lf 98531217821735768159698950) (lf 140747891343368) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927719) (lf 76974940848136) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049477) (lf 1008900885470511148) (lf 135255768875116) (lf 95118293049477)) (node (lf 3154485289) (lf 95668786282536) (lf 3154485289) (lf 3154485289)) (node (lf 14295916691) (lf 747682760227078164) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 7305793433487435923464) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136348821) (lf 7822122127965194256400) (lf 140749837041720) (lf 117110136348821)) (node (lf 105015777091735) (lf 7084369475098456277038) (lf 105015777091735) (lf 105015777091735)) (node (lf 729175) (lf 16510050422) (lf 729175) (lf 729175)) (node (lf 17249050849) (lf 9002902897670079692812) (lf 17249050849) (lf 17249050849))) (node (node (lf 105014031999119) (lf 123154966773776) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227824150015983770) (lf 12885540928) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 138001863278660) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 127553281785876) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208302727) (lf 3539325) (lf 134151559610406) (lf 11208302727)) (node (lf 128105521160357) (lf 810734799177547806) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259986953) (lf 1130512367516958732) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258185) (lf 8559955857719852957704) (lf 7047258185) (lf 7047258185))) (node (node (lf 87420906365063) (lf 98966985834548) (lf 7231952429390097743908) (lf 87420906365063)) (node (lf 12282405043) (lf 1134999473396187176) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 1130537656821645332) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664461525) (lf 1153030365385375752) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118208171532435) (lf 756683907470262288) (lf 1107993268392165444) (lf 118208171532435)) (node (lf 3825655861) (lf 963865983540903982) (lf 3825655861) (lf 3825655861)) (node (lf 778333) (lf 1130533259848810532) (lf 778333) (lf 778333)) (node (lf 3211529) (lf 90169483231246) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414894044227608610) (lf 8264898035527627112476) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12685058221) (lf 14362001480) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 972886381565771846) (lf 876645) (lf 876645)) (node (lf 3293511) (lf 1153029266679037972) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 118757322850326) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 100066027552796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702584) (lf 698136016694919176) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 138005084799056) (lf 7315726437) (lf 7315726437))) (node (node (lf 92368641532038) (lf 954852741669879836) (lf 135253084520516) (lf 92368641532038)) (node (lf 7315234853) (lf 954849988058923038) (lf 7315234853) (lf 7315234853)) (node (lf 15906611397) (lf 738675560569667598) (lf 15906611397) (lf 15906611397)) (node (lf 15906726061) (lf 130851011411976) (lf 15906726061) (lf 15906726061))) (node (node (lf 5435957261) (lf 13086867528) (lf 7305793449980110340134) (lf 5435957261)) (node (lf 134702322573477) (lf 7822230229749414133804) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511405016791359471638) (lf 1130534358420930582) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986913385) (lf 1153055654153191432) (lf 7986913385) (lf 7986913385))) (node (node (lf 5973155849) (lf 8264925050528321617936) (lf 1153056757825585222) (lf 5973155849)) (node (lf 864792845495992488) (lf 12080234548) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810525) (lf 1071947981182058534) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 9076536752677232869390) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3228009) (lf 9076626829067826954262) (lf 4630618117)) (node (lf 1384489) (lf 117658213859356) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 85221278613512) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 1108013062084804712) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321394720907) (lf 810740302842593320) (lf 2097232) (lf 86321394720907)) (node (lf 7449468943) (lf 774711499716657192) (lf 7449468943) (lf 7449468943)) (node (lf 53331750412361) (lf 1130534357884059662) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943791) (lf 7969741112153366380552) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 15033172003) (lf 8560172056890246201400) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 963864884029276204) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 1269840) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056427) (lf 17181016076) (lf 2056427) (lf 2056427))) (node (node (lf 103914386137229) (lf 8265006115321614434320) (lf 1153055660595642472) (lf 103914386137229)) (node (lf 1548443) (lf 963870381587365942) (lf 1548443) (lf 1548443)) (node (lf 16980353181) (lf 1130533261190987832) (lf 16980353181) (lf 16980353181)) (node (lf 3309863) (lf 9076770939857856561166) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 130852890460196) (lf 1006706695)) (node (lf 57727112224777) (lf 774706002561171486) (lf 57727112224777) (lf 57727112224777)) (node (lf 126457193447558) (lf 698140415009931276) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040927463) (lf 1152998479547695112) (lf 16040927463) (lf 16040927463))) (node (node (lf 6346382602072256233604) (lf 11543273516) (lf 17181818990) (lf 6346382602072256233604)) (node (lf 3154452497) (lf 8264952085320225423400) (lf 3154452497) (lf 3154452497)) (node (lf 8929188018558074372242) (lf 882790749048438804) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 8707745983091911983112) (lf 16577880275) (lf 16577880275))) (node (node (lf 954862087519248530) (lf 6346391609265000529936) (lf 1153049060304551992) (lf 954862087519248530)) (node (lf 135802102669463) (lf 8264961095818015064110) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385289) (lf 747687708499165220) (lf 5973385289) (lf 5973385289)) (node (lf 141304157438144) (lf 8707908114877520871436) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 999903581552459926) (lf 6641539521041959993372) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575901) (lf 8265105220901695832128) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348688) (lf 1130531062973005892) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440961) (lf 135249863294996) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 774708755769425936) (lf 108863999754296) (lf 13355835527)) (node (lf 1044936279962468516) (lf 9297969747952281223198) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745221) (lf 1130522263121756172) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241449) (lf 6124994647185017716744) (lf 15638241449) (lf 15638241449))) (node (node (lf 96217938911367) (lf 12080930868) (lf 7305793448880598712356) (lf 96217938911367)) (node (lf 16308953267) (lf 9298113868637915480104) (lf 16308953267) (lf 16308953267)) (node (lf 119311307415701) (lf 16845553686) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513980628) (lf 1071931485487497224) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118209782210711) (lf 92368640737296) (lf 1153052359644790852) (lf 118209782210711)) (node (lf 3825655849) (lf 116559910174766) (lf 3825655849) (lf 3825655849)) (node (lf 104576584825608356753915930) (lf 1130537657895387172) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178765) (lf 108861181181966) (lf 3178765) (lf 3178765))) (node (node (lf 99517413531813) (lf 774704903049543708) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091053) (lf 14227767374) (lf 16980091053) (lf 16980091053)) (node (lf 942147) (lf 1130533262130511942) (lf 942147) (lf 942147)) (node (lf 3359055) (lf 1153030366190682132) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 6789140491931134230550) (lf 1597575)) (node (lf 96218610196615) (lf 8265006121918684200988) (lf 96218610196615) (lf 96218610196615)) (node (lf 1153027620231151800) (lf 10402988040) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 1044953871208480856) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476770955) (lf 10469531676) (lf 127556637229126) (lf 11476770955)) (node (lf 130303739125901) (lf 10603839518) (lf 130303739125901) (lf 130303739125901)) (node (lf 120959836651660) (lf 828747553117241358) (lf 120959836651660) (lf 120959836651660)) (node (lf 1941733) (lf 7231862342004387381256) (lf 1941733) (lf 1941733))) (node (node (lf 79724123619464) (lf 116553870327875) (lf 1153030367398641702) (lf 79724123619464)) (node (lf 134702859493557) (lf 7084369473998944649260) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748119) (lf 140747891458070) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986815033) (lf 82472767504396) (lf 7986815033) (lf 7986815033))) (node (node (lf 1261056277933621256) (lf 7084360451406527102992) (lf 1062977062656868432) (lf 1261056277933621256)) (node (lf 105565532881064) (lf 8265105214304626065460) (lf 105565532881064) (lf 105565532881064)) (node (lf 8389369941) (lf 1107976778201088038) (lf 8389369941) (lf 8389369941)) (node (lf 3408159) (lf 7969822180245194080270) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3178861) (lf 972859988790345750) (lf 9463472261)) (node (lf 57727112241189) (lf 6420223629252828135454) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369674949) (lf 1130531058946473992) (lf 15369674949) (lf 15369674949)) (node (lf 9003074085041038983332) (lf 1130537662727225452) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10537246859) (lf 783720904101576748) (lf 134154915053656) (lf 10537246859)) (node (lf 131403384971407) (lf 94569274638376) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513254010252492816) (lf 140747891392526) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17248936173) (lf 1153012773199069192) (lf 17248936173) (lf 17248936173))) (node (node (lf 5704491029) (lf 16912449603) (lf 8560181064089500958776) (lf 5704491029)) (node (lf 65424633159703) (lf 9298113870836938735660) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 14496522328) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050138345532) (lf 9002749775282748817420) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 990895282651873420) (lf 954842291477479440) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564827) (lf 116560447045686) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 1130537659237564472) (lf 6510338079) (lf 6510338079)) (node (lf 3244337) (lf 82473304375316) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543626759) (lf 3539321) (lf 101166210285606) (lf 1543626759)) (node (lf 57728185999369) (lf 6715398556030482104350) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964805) (lf 1130493675819008012) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 6789041405042750504968) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863553039) (lf 95668451000366) (lf 6789149506826970382372) (lf 43433863553039)) (node (lf 4362444817) (lf 819747495990444072) (lf 4362444817) (lf 4362444817)) (node (lf 64327403610133) (lf 85222083919892) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566579) (lf 1153029265873731592) (lf 8389566579) (lf 8389566579))) (node (node (lf 1237015) (lf 7084261372214724771856) (lf 9002902928456405270596) (lf 1237015)) (node (lf 9076653869361651925158) (lf 7896071250339426730030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794713) (lf 882795697320525860) (lf 794713) (lf 794713)) (node (lf 3326211) (lf 81373390077966) (lf 3326211) (lf 3326211))) (node (node (lf 319523) (lf 7822131141761518780444) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 138551351017536) (lf 8389107765) (lf 8389107765)) (node (lf 141302345474265) (lf 1098986071620747332) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178821) (lf 7305739396888977145876) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7305658333200028598407) (lf 864780748316999696) (lf 129754720993336) (lf 7305658333200028598407)) (node (lf 1400875) (lf 8264961087021922041886) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 1071941932861472780) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726059) (lf 8559964864919107715080) (lf 15906726059) (lf 15906726059))) (node (node (lf 783713206245908618) (lf 954863182198366262) (lf 8560181053094384680996) (lf 783713206245908618)) (node (lf 31339638464533) (lf 123156577386536) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 1130494776001740822) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041811574325428) (lf 8560262102494514708488) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 963870386419851410) (lf 774698305577123856) (lf 1071965570347958342) (lf 963870386419851410)) (node (lf 4362543157) (lf 7084369478396991160372) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 1130504672680280102) (lf 2056413) (lf 2056413)) (node (lf 3211535) (lf 129751902421006) (lf 3211535) (lf 3211535))) (node (node (lf 125906229469349) (lf 7084333436405832597532) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592303) (lf 15033172046) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 1130537660177088582) (lf 1990885) (lf 1990885)) (node (lf 3244369) (lf 9002983966861419020308) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 8560027923010472411158) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 954848888547246108) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441906360) (lf 747682759421771784) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852564517) (lf 1130534362850115672) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 819741998096760862) (lf 135253218738246) (lf 7453250302387237781643)) (node (lf 1062952877763674276) (lf 8265105202209998159902) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 129757137633420) (lf 1130512367651176462) (lf 129757137633420) (lf 129757137633420)) (node (lf 1941677) (lf 8707601867903835865096) (lf 1941677) (lf 1941677))) (node (node (lf 9731948680) (lf 639043) (lf 9002983976757023670310) (lf 9731948680)) (node (lf 134702322458773) (lf 8265006130714777223212) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 16845684774) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852466233) (lf 101164465455116) (lf 7852466233) (lf 7852466233))) (node (node (lf 1302683) (lf 9297969740255699828752) (lf 140753998102608) (lf 1302683)) (node (lf 516147) (lf 138550545711156) (lf 516147) (lf 516147)) (node (lf 1843421) (lf 1130511270958104632) (lf 1843421) (lf 1843421)) (node (lf 3178789) (lf 1153029266276384782) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3342701) (lf 91270471270436) (lf 10000375941)) (node (lf 31338833174537) (lf 756691603649003550) (lf 31338833174537) (lf 31338833174537)) (node (lf 47834058006599) (lf 1098963530357309448) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 1130538762373087342) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731940485) (lf 864785697394393132) (lf 134155988795496) (lf 9731940485)) (node (lf 1071952929991475342) (lf 783718699374067752) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 10403086356) (lf 5839167571) (lf 5839167571)) (node (lf 17181819116) (lf 7969822176946659196936) (lf 17181819116) (lf 17181819116))) (node (node (lf 117108525670547) (lf 6641530507245635469328) (lf 972878680488017976) (lf 117108525670547)) (node (lf 101717107957927) (lf 123156845821996) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288983) (lf 15838961772) (lf 6510288983) (lf 6510288983)) (node (lf 9445872513900345131196) (lf 8707691942095406694412) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10551960965571011592206) (lf 9664315408) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056371) (lf 138550679928886) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 140754334187576) (lf 15101321431) (lf 15101321431)) (node (lf 3359031) (lf 101165002326036) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 3391869) (lf 118758396592166) (lf 4764917767)) (node (lf 101716168335497) (lf 7822203200455068467230) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874311) (lf 1130504670935449612) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 1152999579059339272) (lf 16577781927) (lf 16577781927))) (node (node (lf 81605370723237347941498886) (lf 11677491246) (lf 8707610890496253411364) (lf 81605370723237347941498886)) (node (lf 1369129474180055056) (lf 105564391079976) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 102762974726248130400632852) (lf 1130531059751780372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 8707754990291166740488) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838921751) (lf 6420223621556246741008) (lf 1044942872669454404) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 95662746697774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687700) (lf 972867689868099620) (lf 123159866687700) (lf 123159866687700)) (node (lf 3514795) (lf 7305586271203111387150) (lf 3514795) (lf 3514795))) (node (node (lf 1466531) (lf 86871887822876) (lf 1466531) (lf 1466531)) (node (lf 12953559221) (lf 1135023662652096584) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668572) (lf 140750642962500) (lf 140752589668572) (lf 140752589668572)) (node (lf 3342661) (lf 1153022669609173012) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4899282953) (lf 1134986279256612880) (lf 17181376568) (lf 4899282953)) (node (lf 15772000427) (lf 7822284265248361283614) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527523827993837576) (lf 1107970729880502284) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1941613) (lf 91268592222216) (lf 1941613) (lf 1941613))) (node (node (lf 9346855575561) (lf 105564055601216) (lf 8560262117887677497380) (lf 9346855575561)) (node (lf 93089501971846011145191444) (lf 783720897994670124) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254343) (lf 1130511268676403222) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805995245751) (lf 8707908112678497615880) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3825393685) (lf 9297933711458680799248) (lf 8560262136579375169606) (lf 3825393685)) (node (lf 4362543145) (lf 864790089333997620) (lf 4362543145) (lf 4362543145)) (node (lf 2056415) (lf 1130512369261789222) (lf 2056415) (lf 2056415)) (node (lf 3522833) (lf 17181032462) (lf 3522833) (lf 3522833))) (node (node (lf 8412526040113757855906) (lf 7084360458003596869660) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228243487) (lf 9298167936022699835476) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 118757658394704) (lf 1990887) (lf 1990887)) (node (lf 3539285) (lf 9003074038853966594068) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p36614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x205c3b5445180ca02321aec65d00d211421adc35b07660d7298ac6250ce149fe0ea927ea61b075c98653138f5a1de64278778a62300340048172a61f00240ba530d8c820174108444b8856112a985c26b011d0cae037844e864f0cac1d58326a61316742df85daa44701d49114b138a3e112a0bdc17b170e0f6c585417b87a20f2c1e68b1282ef05ec0098176a60f4c1c984904b049641d2984c24f04ae4102983ce8b1d02093473e5305a1a6415417e8fd0a607398474882fd1cf94c060ec804103f93ede7db8fc520e605fc8074fb7a6023efc0c38fb6a60306340c090068def04940a546f38dee17dc37952ff803202dc8e952fd8e8e177a97dc6db0dba2f2a97cc63504094bde04a80cea5eb1b2431886f0a5e71acc35e41d1875e0ea42e081d086870d241a183c6a5e3101c1aa52ef824a05d241ac7c910694bb63649206a5d704940a852e9828e0c92973c09501e91c2e395874e8e0f1c1c2ff870aa3d3067c8f4858ca5c704fc971422d83b6197c11652e5880648e22f1c3ad076a106a2f0c5e30ae217823e0c8550f814b8e2d481b4a5c31c1438183530a5506de0ce81b6a5bf17042ed52dd898a1b4a96dc09501e54b660ee827d003d4ad602a92b4a5af46f40a552d586620842969c40308294b4600a860aa59f1934221c42308854b36211806108894b2e17383c6a593011c0a652c783b6196c30552c581f21d92267c12d0a2e133a94dc46125354b0e08e808ea5834b044cf86d913394b0636d86dd13814afe27292a08f4302043d092bd90b61d9a3dbc84f0f6d4aee335820f257303e441552b390b21eca94dd29b2566020295bd2930fe54ad621184430fc302043f092b390b21d92958c013003203ca957ce0f255b1c3c70952ab88f2117c61652a984f60aea953cdb705ee339a952c4db2547218c3fec8550ff94a86214929f807a10ea94ec70f21551b3e305872d0d9e163294dc42303ae1ea43f082110df6111294cc37320f94a5e40d85cca52b0f3c207485390c61c8c3adc75b10a510c62108430a52721643f05291a5224184118904aa523092411e903ea51f15e42c58496a51b0cc456b41e983aa07a2399c7290e654a2e0328088a5130e0c4b152818e5a4a02943c30b078d4a16210861308d610c2941c7730f454a06365858ca4ff0bdc30a803103d549f693e810f02023dc293ecf1302123c9293dc6eb0e8149e6092814ca4ef066c1fe815b038149d60cd83ff01b6070a939c6e70dc2182a3aac82110461f420e7c19f039d1d0e28684d7900a1e6220fc1990b9a135c0d441558b561d0a0a7c14f001a055220ec1d9007618cc18d82650405024620f83a90839023e0488009011d1d4e00387550ea5114e03984528f0b21543c244538856149c32e8452a4e3076c1a58261045549be30a81e8a4db10ac92a526b89e2157a934c3530e11499e17783c6a4cb169424d51218856194c228510da2121c548864fb38e421c5c8904fab85ce0d5a7cec04702a13e6609281789f2f3e5c7d98faf0e423e727cbcf991f561c5c7cb4f998e321c547cc444d88561132931c42903b2012400f52618986163292fc27b0539210642c8840a4bb32bc656858c8fbb205c3ee525b90b61e82384c6c90e11496617a8390889b148422652578ca6492292ac52108a1494e09383c6a4a30494927c045063e05423d3c51f0e111d663ac87a6813f068c04f524d813a03ca925c42b08994926215844ea48f196433082bca48b10ac922523d83e2007a3cad23d0f294916330844ea487076c1165241825605ca91fc12502e51fbe3f7923d90d2206291dc145027e007a91cc27b058148de2d284f6a46b10ac2295233885619842295221833a4882918c1db0cc208b2917c3e3083548b626184fa8ee7213c3b9522b87ca106a90fc19d243d20ee427883a8f7b167c24b47618ec21ef2914c5a107d6489e3958742a44b216c3ec52238cc208aa400c86910011fc63c6881a8ebb1d743f8480990be206a402c75b10091f0e40488230f85484e0ce9212a44316b490fc3e3036d48763ee88170f49486e1f091fa8f2316b43c852198f7621543c752138b5e484a90bc7d910b620b290ac19f034603ca909c3f1036d484636d83d70e691a8e13d82bc83e709ec35181f3053d483e2f98704a41b078c820520b8ebe2192904c0a10cfe47ea903c6570e09481642f91f2a4070f8420a51f387aa47ca900c35f07760b128ffc0c9036d47f60ee81df078d47ee13d82a2a3f3121c2c651f78e560fbc3528744a39f1ca48e751f580d603ca8f9c7290b361b6c39a51d187ea47428f8d1d7081d47be3e6878d90c21e328f6c1ef07ce0a728f5c0ef03a147a609681cea3cf1f343dcc8610f7147961728302a3c712fc28651e1819607e415251df82621b5427c51dd85ce476e13d83e7078d47660cc859b0351475e42f87cca3ab26d406d89588ec71d8c400850ca3a706dc0d983e902a147461728338a39f166c39a51cd8c6210ea8e5c79f01f321643d440f781ee004407c47d38ec21f4a8e4c125003d471e0cf81d0a38b130c27c485f90c2217a8e1c7cb238321a43ca51bf81420a8a8dec38d23770f7c20a51b987ce0a7a3c8c19d019a0fb40db475f8ebe1e423bec78d10c21df28dbc5b50b9d06d60ce81b4a36b06642ca83cf035146ce0cd85b707f207022e9c485092917462e985670ba1) (ReplayFast.packedGroup 6 0x21540445395a6564d0299bc7a904152156131822f208e3d9c822811d207e016c25182ab0c9a4cdc10784550f5a410c9c98493209a215482786b920a94cde117826326b9412e032924b272a4cdc04480fd1ece4114251904aa72b01949bed24b263943c622f845521e14d767b39045207e016c8ffc64d0556474e8ff92cea0973d9c825904500b618fc8e95337a0921c84825531da096117c8225317a09211748225313815e007a970d3d30c9a0aac8ff52bb8e9a024294dc40924f717048e3526f8b4606ca7c5c4a309423e2a908c0df2626083a8ffc7e90f62083a86ec253047243728f5c65b0451474e22187e50fee474625d910d8b8e158a7d9c64b2535107e2ca841e90d3197c97040e180b20382430c19d23a5216e32092ba90b3183c9df48558c8a4e52428cfb32219213e0279336909b10a498e484780c24d72414c423262d209e030937c9047075493748218e5649ea0d4c199035106f60cd81bc8387066c0e148178b5a47fa39cc7290e71079e0ea81e683db07540f641e583aa07920f5c1d503d506ae0cc81aa835b06640d641a78332069a21ac421086920561b191d0838b066c0e241c1833607020dfc19b037d084e0eb82128417075c105444588461112107c1d7041d08360eb820c9027102c8f547d58e52484239ac7290e69111e21184468e6f1ca439b44d588de13523cec7d50f391e4e3ea87928f131f543c4477f8faa1dfa3e3c8230f8d1f2641188208f0f208c3c347578f921d5a3b6c7c90ed91f9e40b87e68fdb21343f647bb90aa1eea3e2c8610f891d4643087508ff321a43fc47bf90d21efa408c84710a11fde42787f68ee3216c3b8400790b2001a2f8c8290be1203e41385f08adf20542b7480d902215ba3fcc80d0add1f1e409856e8f8b203c2b744c18ff213021d3c7c7074d1d463e283a6800f1d4400347578eae001a9e9c64d00c2128c2215371833a4dc29e8c65908954e0602d9380a6af168c96f53098ab64c229a0c06126810d76215835ca5f311949ab432b88560caa96ec1d925f1133e39692dc885b10b426752cf80c24b3a0aac72b02a949d62de9274a4ff093493f52038806480a226c073089949b6039926c825f068409746d38e5a1b4a142c1dd050908a60ed8228844f076c11341b1833a06c20d9c19d036506e60ce81b8840b0764102420383b2080a0ffc1d903fd08060ec8200844b076c112467d8e5e19f23a0c72b0e811cfe395873e8e7b1cac39e42f383be0bca0fec1d903f907360cf81cc83a7067c0e941cb833e072a3a2c72b0e89473e1ee91cea4e301c4938523180ea48c29e7c5ab23ed4f361dd83b506ad0a9e071801e85430a841d682a689ab00cc26a53cb8296006406752bb847a4aea9e4c069278f196492453c58856147c1ae53c3a65a110a8eec40723b94f0617a81508f631f243d853bf84a619aa9dec48709354eee19f83c6a577075c15692baa7734ae433553b7807a11429dac09d01e94c8e991866aa767076c1a6865f044d4bfe2d692fea69f076c9a74b138cba2c4a9d8c81b0ff721843fd44d58842184c26a47098cbe0d3438453af80ea48ca219c421086508460eb8210a75b03fc04053498c564d22911c1db24454c860eb9320a75713bc2b052238696488a99bc641266d4ea604c858ca74f01bc91a53a58c2618ec33553a38216020299fc34f267d4d3e32f934ea743197c38152558856198492a48358eda20d4335539f906a1db29cec7b10be21f24414536580e64d929cdc4e70b194e662d284f8a72f194c227c42b00d2113a422c26d0ce11dee2158075089d0386155864d03ae108c2539395108a212c42787c90fca1eb43bd84470426058c0705395894e19cc355483990b620e23bac8590ee94e4e4278844a7230a4430c9368a71f1ea416e52b383ae4aca9c6c03901194e2e35587b10f92212a9c4c627268713bc9a1538787ce0ca299bc1d704764cda341c6730d054e162fb8670a7070d3438353818c8a129c221537f87d60c829bec32f26814dee01c8088a6f31b24382537783b6488a9bac4f10ac919260308648887710a421d537388861de606f87790fc94dc62d481b2a6df0eec15d52b3841e0b7c3d4d2b30f514db61d682baa6d719c42fb8702862b1954131935286130c5418483c68c93192499592d583ae4b529b4c6730d094d9e18e814ea6cb194c93653638c02180c00f536186820f1a9afc2a901e94d762118337262e4d04995d32b0fcd4d6e248848b0b194d6632a8670a6af0154324422b83b608aa9aac65326a7189c33853518fce1aac40b8848a5ab192c96a534f869a08aa9a6c421005210ca9a5c0a102414d0e2149342a6931b2439d86eea57b0a0c1e347d9a57a1f629a3c1d70c960cdc10853458d921c0a9a1c04708754d060eb864d042149c632a9270a67f148c383533d8c9e1aca99dc4290c4e10ea99cc4ef24f14cde155820ea66b0aa407d5333807e49e2324c4230c9213fc222533189fa1c1a997c009002e18c4276843aa65b48943f1532b902e1eba994c57d09294c9e32b870d264b1814359451d8a3a145c2c65323a52620aa990c2ad041d4a7e210861d09a610ca298c42b253d14be297857b0a61491603a9244a63f130c296531d8d9218c430544d589aa10ca98dc63109da4a828e6c42923994c6619b930c9e6b009c0118f34a62f192428384448ed7)) (q (ReplayFast.packedGroup 6 0x4096028805300aa4092a4dc621287d5266314803b0401472603591c8a92f19341075495a87e042c3d0549389e2493aa48c02702161e84a3a548f8b86073aa46c64129171854335548980de4f1a7c2c4d91f093e2627e832d1f11521e9129485805251928f5c06d23d5520e1f18414a9030104100547f85ee0792a34c63528d1517e022945ea6bf18849af547d8b86471aa3dc6cd05e551e6038834b045551de0228633063e080a292c525246951d630a943e8ef7196c3bd54738c7e119c0138615106951c633d8284a8df18142fa86f4a8db185431d9421287d4eb6011804f275951ae12c9222a8d3012421d4835906a0202a33c5190a261632a32c61308614c8e31d84a12645506e024941aa7d7011c9f554638c3e50faa0dc25d28354c863239320a8c30d7c1c8545f84ce18a4a2ec3190405516e0399256a8b3188421854578c8a008c08684a1256919f6242867ca8ab0b9c1ac54538ca60caaa28c081289f4b14107544d8ca619c2a25c071283507b617a81eca893019c046544788be19aa3b7c0070ede02a2a22c05923960d72991d32308854d760318115012a4d72a21c06328830454044543f805a0a340f4543d807609a4228543b80ba0cbc10854398a424fa2a1bc633040550d62f99248a8670f9c8fd5431818a1262a17c2690076019ca0d542d8c520802a10d25b284112ee25184baa85715ec2ed54298fbe1d640f5542784d60232a12c0610c9a4c82a11c0350c2a10cc9129421905a19aaa0fc05905561904959541d8a021174222541b8caa18a4a0cc22b0452080c8ee8200a82f18d4101415982b2001a4acc9b902ba2562a0ac3e1082a0ed415154138c6a0802a08c03b03f92b661b0835b065e2b629f0c3e9278316b40da53bf806a18549cdc66b26fb20b49128430a6bf00d421981eb09a24f0278cc6411e31127e3208243041d126624c8575093d215607c935d2682006442a51d38c9a018415684a123a54d76326806101f24d7c107532d8d3e1af298ec63f08be4f82970c2b92573196c92142a7824a0a9c97751eb857247aa878d0f11f1949a626686d1025d13ae275939a8cef197c9344297852e19dc04b52b78802105a90bc02f23a147fe2e687c51035474625b87f50fe6489494992b88ef3016c9c082af0ef143a61738320a1bb197c114504f85de133a825c2830c1540869969380a03f19ec04bc09705094076202841aa03713d40a850198f1a46d280ac3ad036d400e3fc878a9f1f01649704f19a1d24f625d7c59f09292eb633a884c90ab0cb40bc40e19ece2ebc0339019208e21540708baf1e32019c9198bad208905060a0812e9f1b00bc9424f1980ce48cc7c6808d007a00dc78c4f8da03e019c919901b0c7e016c25184430fca1fdc12f901d021247425d7cf67175e21540709003175b411c2518bac9f0b18742194baf9f0a44848224a7594ea2a240ad8bae94eb057c0ae8a74975b2f640af815d175a50145434f859f0a3d9a7c4c211265611127c3c15f08893e16823885501c24fa47c38f8925223e14a028ae49f134fa40709047242e08bc9ae4f87a036128c8ff4ae595ca057451f4f8595ca057c56b435d8556083a070d04701c20d747c0806724663e149df803d1ebb098c046435d90aa03847ae90dd208e01741ae91211f0e3e1432686272822023c07e940d0ac64d4c7c785c70c9e141c7c58447256e12e21aed3bf1f12412c1ae931b1f1e1c3c7c640e181c24054033901984c6023401b92c2a02b0384033904724664c72356c3a906bd0386a08808f01fa4df49f490dd10aa411c2b185c728261ab481f808f023a411c07e904326a6124c327904d01c2413a356c4a3203240549a9864d0c9e408425c82b10fe621043565413a7d24112a08d04710aa4fa49be90dd200609ac8219389208205fc7dd540f8afa177aa06c6510ce1502e3278670a8130f8c0da5407880a072a80ed01d202e1c8480f51ffa02a016480d901f047a47faa02c4090395500e174812ea80319449b553ff8d72177a9fecb6702c62d2a9fdd31d208d4c5e4cd8377135543ae176812ea1bb4fa498b50d7a1ba43ac11e90d6a087411422a9042a033406c22a9018a7f34cb422253f78b4a4fd627b93f38b06125a9e1c57d0bb53c6678c901f2036406431f84a300b600bc9e19284a7e31fdc3ed53ef8b5a06ca9f6c5c103991d4e091802b01261d4a9f5c4f323994fa6034924aa24301a489053e78c9e4d4a98bd317208d25ae4b384af12d54df6823937d00d24c729f2c487013d4f7e6ad8d5d0b1948062039200a7bb0eec1af52b9886217942214f859f0e11547c2485580ca2154006817902ea102401e8037238e15c42be8496a42f128c82250f1a42e4f5a874d2b927ad3e0e87890f708d643ba42ac06510aa3e0c046826b20813e0e0328f83011943663e5840e9f070194823885524964f74044811d27be436412f8f83094643a286cc22f2496411c86c84a31ecd4f8e9eb8613006620b49128432a1b343dc7c390d90c824f6407c882b0cd64f5c30790ef092643e29efc0652496022407e93df04be3e0c87590e900b618fc9f0c4430fca1fdc25b53df845e492c9ae53dd80ca4df69be9046a7b718fc22153d980b20aac320820ea7af184c33553d58cb248d29dfcf8908be3e1a825cf8908d63e1225dc63f08864adc25d485580ca411c925904b08a2) (q (ReplayFast.packedGroup 6 0x4043bcc4a70ef1320e02d93729887147c91a4c3f849251d2384c51f0e11308eac881a10346308c61f8c0b184e498c60d824928da30ec35b8c46987f095429a95910342068c390871b0e2a30fc9318c7f188631ec6da8d6d292251b4029804f1c72364c658834d25c131fe12a8c7f1ae25244a368053009e38f46cb95b91965310e0d181a124c610a412a8c432692320c6ba949128da014cae64c4389e634446218dbc9a2313cc36481a30342498c31683af077a1cec3788321188706840cf8185031632e41a78172987f15e42c38d9d1bae377c68b8dda984714d4ac8842f0e421c6c38a8c2304aa3442611c5790b0e308c61f8c471886345e31593490d921ceca9c84f69a231c8494f8d11244a20b468b93d69beb37d432d86571b2d37d671e865f1b1d345eac88721253e3444912882d274a1c5438d842f0a6a15e42c3863f0c8237d427a958d09ee37e468b8e3d1c8236c4364873b2a7137e62c085871bf235f436488689beb56449b38df51a2f1adc72284531a2d4d9e71e8e41269238e294fd4870ecd488e02a84449a2f061468b4d1184aa00a4309842f09aa10cc94f84d11a42574408580811a22014c0ce8d9326ce331a688d5d10216020402a81850342068c0ed922304b23444669804b2b9d34460ce819f1a2157460ce8c4b26ce31ea911c19d033e042c040818500aa488c688d535029e0c74688522399a6488c65c55cf8856007aae6c62b0d924d247208d9b2b9719d49634df59bf237f49a48df4ab930d3438255c78342067c2908174ab8b07e414e53638342068c9b155c38c4e4d62ae0c093020202a2adfc0550346067c07d82b918b208ec326959a906b0154307825508ce18fc41a55bdab7a378c23b8de6ab7b11842328dfeab7710c43ecc7d9010156e60d1819f057203eaadbc771015156d692d87b4ab670d2c98855b18cc20caaad7c1a1033e06240be8d5319e20d2c0b955ad8b6e558a661c047198556ae9cf8080ab53306c117959504aa08a432a8d62ab4f0abc08082dcab4b195411455a3855a191c02982dd0f52083aad0d5a1055e0aac6c755a18b1616042bc858719260ab492e559f8346067c07d559d9af20aac64d55998342068cacc559b8346067c07d9215055203f4a2852c5a58a0202accc20103b217e400f559787f2103aacad5950462091c60f55959a9e08ec60d5593ab26092411e8d4eab27358c1188d88ab23162c2bc849aab1f0924a108822917306840d188b9116e007a0dfc15d037d20862d383eb104107fe18d81fe8d2f1a3434b860aab1b18b431584f4ab17086433146798e5e19e42c6558983ba076c15d55878b52027404a858d076206daac2c5952995560e909803f2a8956060b3816d003d55fe297853309861592abec31f05851a2e34a868b0c1555ee37186e90c1555e620485c302de073aabbc5ff0be61bd2abac5952abd201e3ae8806aae710240b581caaae31ae415e556f8b2a557c3f885ccaadb12cc2da956b8b2a557c3f885ceaad3035425981c30f2a17423bfc77f1049559e0dc93eb0931559606481b8aac7070cab0c7950b99557e1ec80a7035555762db8a84aab711542368eba860b0a3c1825559842a0afaaabc21b06b555562778496aaa7020c08f555187e21d02aa7c4bf0a76137aa92c5af2a4955162d795448fff0eb41d482170ffd437e74f91010486437aaa6c06f0a650b0e3198204857f0b0c1da82beaa9708541ad4b7986ee0db45bc5549842a4f3415e55478186484aaa2c3f10369550e06181b297bf1b6c36e8bdeaa83164c3ea553f899604baa9ec3e5244d54ee0368224a467114c9198356aa37546c43154e182625382a9cc31d0de154de10b821f07250a2614482feaa6b0d2c038923eaa67214c8e755318c5e07fa2eec59d0bb954be10a82bcaa5b18cc3178744aa57030c91055298a92137aa93c1e3060154961f89226aa4704c426e55218ac2547e2df85deaa3b15b426f551b8ffa137aa8cc21f25e1545e34c95158d1e182aa89c867298554461c58414a9b70fbca6d550f8b3e176a058c0bd016154360f78320816302c400f550b83de09b2a84c2e70649541e2be849aaa0b18b421d550384360d52a58c5970e4652c439a550189f253fe2c1849aa9fb031409054ed87ae53b2a7dc7c10f31536e2d094daa9f301b416054ef87da53baa7bc4c7025d53d610f87ff81d20aea3b0c7ff0ec20c12a79c7930ffd215e3e98856a9b71d1ca6d54f18e8e1782a77c5a3295153b618187bb10c61cd2a75c3dd0b3619fc39b54e983de539c39d829ea9cf07bc19154e587c252f2a71c4c30a55538636a8324a7874f0c24d54df80da007aa6ec06301f5536e34e9226a9b31a7ca6bc0c5054553562cb87d4a9a70c7437954b5881652d2a68c53f0ba1533e32e844aa99b028433f82a2a99704d40d454c982be1442a63c85f0fa953162cb86d90e69530e36c91cea983051c0da54bf8ffa136aa5ec403083552ee2a19182a973100c16054b782be0ce22eec5bf0bb952d6075927a8bbb156c2ee54b381d60b02a58c75b10c552be01d808c889f197422754ad90c61d6c39354ab87ae1f5409a88650ebe06a2a54c0c1036d529e3c68782a94b10041c391baa94713c437954a1808a07f2a4fc2150575527631481fea04b168c0db4e7180e6492a737d0251ce2018402f8e6e9ce34094755805d1ce1) (ReplayFast.packedGroup 6 0xef422f845d2a0a358c70b84ed09de0a347158cdd06520bf445d49ed8d6a5642462c3c1076e49523fac58b0af210a424b415987820edc0d1819f290e23146178de31c8a27b47048159057a360407d82ad02363284253898882b3231461794871bc601543fa8e4518d20564a4883c103420ebc0d181db18ee330c14e90471c8209846d293731ada007c2148dc508b6308a6b6c0551ada011c22d8dc49c83411c1468de318ee19542c085871c8249c49a785331a0a38442838ab29c83411c14683af077a369498a8e0d064635c617c8aaa9adb0a3404094950ece188492d8dc528fe51ca661c159290e524432a89ed07820edc12e82291ada0b0263bc24704a2411c6d2945f24e2318666b817d1a09303e11d864d25691fd60d081a310e2498c79a402f88aa00bc25b92170fea0014adb48c5918a521c0ac949128ea56424f6d59102b2521c35a9490918b56440ac94872922162c0d085810af2161c0d18e45118a118423695bd18ca37049c4926319a64f7c123828d015a27b435a8df093db068c0cf95a705ba4cd464e40ad80461ed43b8925b015a04d40f248c59c8a56440ac9487292206840d188c518ca01544f6824718aa498c79a8c610d6a47442508c7693db01540d081a313da31549318f3518c202043b38769244a1fdc21895390bca31dc95a84a32b7e31224f6c0552b22009c04087690fee54e435a8c76918b162c2bc84971c82231412383af0782078414e8aaf08520ebc1e081e1053a39140d081a313da007c090886e93db0ebc1e081e1053a3914a43819d008e10e44bb89ed164e046c607813719a5303e12380230346067c02a9457292a02042f2876724b6079407d959b0276331c671821525c123167208159290e5244ac8858b078206841d785810af2161c0d18c7f053a4f7cac6822f2b2a303c0ed9271269e33c42998d710a0e2314ad7801f19864a3aac6d4572b1954e625084b69c83008c0ac94872922162c0d0857903460a34a9c8765252656ac720858b0b0215e42c393df1aa60154ae6826124e24d3c67888291ae1573602a95952b9956ae146959102b2521ca4882512b56515c63f958cab9b353c9e9864d2b36323aad5c28d0b1606842bc81a31c82356aa9cc28d050e0564a4394912a72015402980511afa356c680825d2b3249c402295a99b4206246695539851a008c7228159290e5244040823b04a254e46be8d5b1b4249c4a2f959f9a0205f46695539851a39140ac9487292256440d081a32a7212dc3f992930886191494792632b1b1ad46b4553984760a340d081a30942128c94792631a9e35a4ad482b9191d52462c581a10af2068c6389491051a54e2a48cc71186a380c6f58e450b1606842bc81a3292254e67208d62a923015423080230346067c12394570102525471387670bca1dc4ae08ca72b3603ec15c8d88a90f056492b8d3a9b93521c6e4846d1bfd521e23884771b89336666c818f199551d635d8c46a8e7011c66b537399ae06246d253679b0211b46bc53499c1211b46e952f9822e257a94fc1a1033a011418c814a9b5709446d5528398b2363c6be8d111925495615e959e9e6b008c0148c6098770ebc1db84149857191495a4c238c425252607c24704a2354a054d2830151302e8e5932090e3009c0118c548fc301543f092f882b330ec61181a10346309c93181591816306c617828d005a0924a3a845f0f4630ac3b994892b82303a0acc3af0782068c0d08c23184e498c14e8c3b033e11ec12a847908ce39146ff8c691e6a411c6f181d5051a51d4a4493d50f3e046c650852110e2253c049804f02b2341261dcc230342068c61d9263184f309c23984791b89309e617846b184d30ee61181a3033e49546058c3b183630bc146824928ea043c3d187b72b4e0b7460782a9024203c292ac1a1034611ec12a847308f2119c7228dc51bfe31a470490471bc610a414694750f461edc16e82ad1b02076c92a801f1a0a011c70ec17d19ad313e70e93a51b91310e91294649847305c12a8c230346067c7228c4f0046310c63f929f0c7e01546fc92b5208e12842518d69191e566c07d82b91a9d4a7e12a86650b1616042bc858727be5244a368053009e01446f88d7d193a34048f592e1069609d26afcdc11bf2355a63fc58b034215e40d18e409887305c6118c4f0b1606842bc81a3188631fc6af8e41a4c6125a63fc255292251b4029804f1c3a3614adc8ca49887308c60b8c4f1c8a31fc68c9591182e308c6278e41085606840d181d924c6007c0228c43199e571c0be8cfc988710ac12a8c43105a489494f8f8d02fa571c6824c43a74a4f5c31c863d188638f2720ce4518fe10ac01182550342068c33a86b70cb239043b3876b244a20cc6ba81d90c5e498c94f860b1bbe3e349eb8f850c7a38343648e10a53f06840d181d924c6007c0228cd71f1a333a720c023275a020402980512b8e33d4adc8c8698ff0954146947529221e8c02780510f6e0b7415495c72b3e321a627ce4504aa31b4720929f18aa18540138c4f0ed620cc335863b0c7a31dc63f851f27a9313e0408051189d4a7e12a8e41085606840d181d9003e0114625817d189f571c6274e418342068c6328e410c7e01549318c61005256ac9eb4e458222042c6344e4198aa31946fcc05528e536f604080551a5535b609092149a2f018442d4d118126)))) (q (q (ReplayFast.packedGroup 6 0x18bc00b82270d4e19d462892c71aea511a638c15900e2128c2538d0518a318fc026844509fa00544149465040e37d469f8dc51c12384433a884d1c1a1c749c18da4989318fc2338227189231443b292930886128c6344c5988ce089c6388023189231647c78c6898e30564233804d1c8a089c69f858b0b0215e42c380810eca03e46388c932642497435b8cb698e3119c0ac804d1c8a089c040876501f218fc1138467256a128c9ec8d80975b34fc6538c711c06344471386b71c6508763fa8159009a391411388711b5602043b3925b043a37ac62a88231ab5087666e8e45044e21c43fa8dab043a18fc95a82271bf231dc823421d82b201e4138821d00e23914026822710e234fc3fa8dab01021d94949876724b600546b18c71194e342ca4d94951a2220a46e6861f1c4e38bc5d68e2a9b5736ac70ec4671c0711847014dab9bd6362623c8de299bb01e466e4c8f991e4e046b44cf1894e4ad266ece4502b2089c66e8d3e8feb39140ac8079044e34fc03a806f0fea09c466ec11b25c2259a613cd891b1e4e946bc47f580f2056403a87f504e60edc03783c1057601cc0048e45023633c403c8d3f19ba11e4613847b1a0a54146ff84ef1c393376685929f02fa3372678c06f00e601d4026822719e231c46858ca71b1235b4aed4cf180ea01bc67895a1130d001e6508d0518d23604628802301260aac0034cf1802a34fc33a862f002e1964305806f00e601d4026822719e2324c6438c490c82008c04087650ed603e441993190cd632cc6bac6110d9232c2678c075044e31443b280f927b23472628d3ad18a11fd60ac83b700de0f0403a82bb1c8a01e411387772b424be23bbd2e11a7d1dc66c082ab1941089e69f822f044e1ddc99a87f518fe056403a822f044e1ddc3fa8c7f02b235d499a806d00e20f042c083b70b0e09546f58d0b194e36ac3b88cf10582389c2998e2f055e57726d5cdeb0946380a3fac255048e358a3bbc7f5182d1dc633a8227045e0ef42c393351aea09541238deb194e358c02a81050c5e31fc0ac8c71002e00240118093258e080c100831b050e1b4c9d982a901be1ddc3b895c09aeb09546d54227844e08bc311940c844f089c3fa822f1aea31fc60b815900e201cc03586b52b3251d49a7823b1af951d611d8c92a69f056403583b700e20f0415d8e45094e568408b8988844f1aec3fa8c17044e1954ace42279aea08bc63f8159001250b43118203002e1fd460b83b7077a4d3c1ac82270d765672113c3c1076e01b411386b505814d3e0ec8623077a161c18d86d32a2931fe0208c7e9aeb1fd4a3a82470d7635d2678c3c1076e4ecca7c934e983733c460d8c3499e333c46c482351ac533c6121824f1a9d306e60f8237183531fe317829b04011fd6af48d1d00ce33c4117815918fe1fd2af4ccf104723482af3c65126a5579690a93fd822a0562961c2b1094e4ff452e4cf1845e4b0caf2806700ca33d411e82311a1633c434f9498abcb08bc0ac95e3806e023263fc29b18fd4b0e96195e1801200dc0ac4e418342068c72052c3a586055c11783af076e0ef4aef80672b26188ca06835f0d76106c1ca55df845e0232aeec50716cd4b0e117862f04020a6c0ac8063045e4b0aaedc023275a024c003c0070ec95766133944cabaf472c0f455d589da1bd2ae9c1a10346076c03a801e8f431e840f452118b1606742bc81a3019e010c24a4161846a020206ec2b10c8e1294908400783ae1dd407c820f041603742f68161000d57462518d2aab9f4fc421855cd8c1e090c33555bf80da03eaadace0926423602ad5c59b07ba1cdaacec23b1b35566611d8d8eab2349d4ac6d1c3081d524609080f6947f2b8455e80db147d521e683947f894a128c6f854738b361cda683c58b0b0215e42c38ca124ba128464e45458a8a0574683545789462afa25dc45f0975508612a8d3aa6e734ec11e8d1ca66b08ec12a8d88a5c31adc6a54967833e25342c583c10b020edc2bc85870582259c4af80db19424974ad084a100ea3272947cc3f24ab56d416e521785562aa28e8c46128ad3e2e156938f264139160ac8c510202042c6458063182d385e01a86211c2e526a720c5f90bf6007a70bd21d0861308e61f86152841181e22f846b1b8105660ac860703b6308a661cdc10942374a63fc03b2b3100be250802e8feb34641228d208c0f1fd446287f50c0e52246954c558b1616042bc858718ca0a349ef47f58c0e31fc69781592b221fd462a95a10d6a330c016828d1ada30fc3d187a50ee61f7470b8f8d2b39385eae08c9d007a235a6b6cca705563622661cd4f0556323a62ac7f5076e0f0415d8607075e31fc14e8c550c0622dc14692491ab531560ac8c23a51e27b60d081a3085200f400f47f58c0e056463287f511af4d8c92447f58b1615e401e84968c0f31fc6978159078206841db81a30fea27b415d860718b2312462a82310212128c1558abf11ae2624042801e8c0f0f044f6858b0fea0ebc63f829d1a5e0564ac88579092e0edc1e082bb184606840d1803d26c6007c30388d50d66568263bc4a3191d308e0d081a308aa31dc01e801f18461ad4ad088b711ae0a347c54c779aae326c6bc828d185f128c1558b0093db1fd41d783c118fe0a7469781592b22162c2bc8c51118a27b424b81a1034600f400f8c2311820a3468c4c23875e) (ReplayFast.packedGroup 6 0x54c06f82271a7e319435a802301021d943b480f90fee01346f89321096e35f4036948682a7062c06f81a1033a135401180250ef23cd44388c4b2712517c6368c5d0fc6054c18f877a8fc7037c3bc84d5004600946258f35271231b4438945f18ba13cc3bdc71f18f51de669f87e309ab23143bc8055087a062c06f82271a7e13543bd884f0e1202043b29293191e30ac683948727023822615c055044e02043b392251a7e4ad4322849328b2374a427cd3f0ef6076c11381a10346067c03692db003e03f42148c2b00aa089c0408767244a3714a2c90468ef7097463f44d580aa0f041db819f057a1dec07b80fd01021d9407c84d48ef7213c21e8709256a341ca43877b1b0131260d1819f057201b4078470982221c225d6c01725a1213e322864d1b1d1de602a82271c8a02043b280f902b2037c03c8d3f0d6a1de421e8e4502b2067c08d884f1892341c4da484f887a4a0cad094968ef301b426acd4126423472114c431243a07a20c5c00902b200fc01080df044e0f041db818b109e19544628779189e0b0411482612b522eb40c4800902b200fc0108ce309aa32143228cf0975b36c464b86451759313e0c588c50ef200240108227242a03f46958d2f18573504613c4a11855231606f86b51a7d213e427818b1a7e037c11386b5001205640218d791afa116c0108d8f118a19146498bad820a33c2427c18b1a7e037c11387790d6a081c0108009118a1dec64e8ca123a632b23bdc053040e0414040876501f24a4c99095b527a637c23bcc00902b2010c3bac77508b611b46f147759b8211846e242df827204dc49f418b8012495c06fcd3f01be062c69d847908e62eb210ec1d90082007a0c5cd3b01be34fc0c5821d00522eb210ec0df031608745d68d3e843b062c10e822705be1de4026806f0eea36023bcc2df0316360402982270c82566c3bacca1020a4b144274353820a020216fc18b043a10ac06f80752ba600fc1a980fd020a0b7c90a8c8485bf1dec21595d3008201d430982271c120b7c31d882d27c6496c63b4709820a328226ac10519090d4e113821d0856574c06f803f0082184c653807503164f1c16fd3a51c11062e10e80df044e1de43ba8009008600fc020818b02220d4cadc8c270c26329c9d293d71ad2338c31e81891c7a36c41a6822d055213543ed87df0f6e1d6416f81eb081a496226ad3a51f0a135471c8709189d329e004819f105a20cc912925b0ed610cc040805118ee32e4ad995c719b131de63895ae984f067c6ab8ccf0c2a374c31d866b105a496c93f817d1b3a56cc67e435380860444020803f0856089c69f83531aae333c64d8615009e02043b3876b24b620cc0f5866b05fa18f431d8dd71bb6309c6e943538222089c942819f0fbe48943b6882d01024f5c02780510c7a321c6598353262131c609c81ea984f19d4364862b258d062e08880df0eea00fc0048779043a089c613808100a601446638cf52b8e062c6c24c2781be1dd4020803f0086003c3bc821d044e1dac4198c7118ee1dac4198767244a10ac1138d3f1af2309c66386750cb23e149eb8d930c7a18ac6cb86c90c1531de113876b10665232638cd571a9e31663098c518c8219aa3bac779043a10ac06f82271a7e06840d195d3092604446288c5901021d9c3b2922501f24a146ab8d7903b2213c00f806f0ee931660d081a3009a014c00f81d91a9d314606f87790222087421595d3044e314469f8493044e1d9c3b5922510664a14a468d7898a302043fac0531a391de610e842b01be01e469f80210052009c01295d30926355c667862f18fe0a6c102831904e5087606f8d3f043a1de43f1c0290926349a3bcc2271a7e06740d187e30fea316407e80cf18a20a1c14d87df0ef2411a62cc7f5044e34fc6f1805501021d9c9128c51a8ca2eb23fac22702221fd43b38dbc8feb48943fa92851a4d1fd62498d3e8fc734fc1138009008600fc02080bf0fc64894a328dc1175a355c0888df88fc71fd40d0819f0ece1f8c04081051a5618fc22284fd242a05d4642817d190d1fd60d1819f00aa014c0278d7d193a0ae407847798eb2208a10ec0df043a04447048d3f175a089c01493a50eef184c9be421d81be089c0d0819d033e08743bc87771be21fd49d28613105a20cc912876b08660204268804d00a234040b9834b1b4206249998cd28feb1fd469f4777844e34fc02a863f256a02043b3876b244a20cc62894650eed31461138d3f09424e945d6c4931b891de60ed82271a7e06840d180010042000c01480250eee1fd43bc877500da007c2148d5f199e0a6cabe8dd70c224c8c6e247f5892637023bbc4931ba51dd62498c9a843b087406f8d410c82014c1138d3f055a4c8442d87ad0bce184c9c986ab0926330c6e2421d81be01e41138d3f1afa363c02a8df91a9e18bc63f829b008209cc102831b1b263604308932281bf037c3ba815907820edc03682bd04391dd669f815901be1fd435b8dfd0eea03a470e8e4513751dd606f821d80f2067ca4840df8fea05640268e45044e08746f58c9d18ca024c6c493ad0eca1dd45d680df055e1ddc6f84bad8eee2eb2624d1d512ca085c4c34bad993a51fc6f1421d843a1fd40ac804d1c8a089c5d684670c7e3164624802301024ad43b387650ed64894949883318e2341c0268071190e20a4659863f1a7e)) (q (ReplayFast.packedGroup 6 0x557a6adc2d905a20b5c57b8b73167e07bc13d91b89aaf07dc3054d4f87760a926a0c3e9036907ee1f381fb1a6b09ec14f4d278d5e1ac43054d118b5a559a685c24729290cf622c833c81bb016406e44bb821212ea683c6412b9934160ce95869a0316d4ab447e188ca1f8267ec5912a5133d622f932299e308f4a0f4ce38c7e511a66ec25d2895336623590f099af11ac78c4cd380164bfa384c61f0e11333e0749552837f16ec0df4cc787aa532a661c3e729cd32e6124946c996f017ca0e4cb3849e37e21aec05906b9130621384c0921b0f744864cad806a5162653c061292d07fe31981fe994b00cc7c245258cb21492650c3ed295132762d494c08cef148c33b4c9b847a4f62589c42b162520a602f8828992f101493d4817833a205a409c19f10250a6e317829a824f0c440934c938092504a647c5af2aa1322e1349498990f012496e4c858b2a0f542ab85cd0fe2561263dc1b5036e025491d4c7787ba166c3c6885f035253848e74c6f8b2e04dc1ee81a898db08549784c698b3e1762632cc610c161cb417591da98c3086435886a298bb16cc2ca85cc98ab31bc636858c8e871d0c0e04c4f876a0ea414f4c4b8b7605740e04c2b8e9248aa5f1c5c115cb1d342ef4a3f880e527a4c6c3bb0756259e0f7829e92b30af4160809529bd243e1e894c4921b166c0d548d789fe3d82462c5ad036d21c63528154909f19fc35f429b80820a6c102448f8912123c2c6433d8c7e00a430985510a8e4fe4219433b867a0e7c19d4127824e51ea24fc053093d1fd6912925b26bd1f8e01a862108651f660328f988ef31de412a823b1f211de672a823d1cb51dd672a82311ca51dc62ac85570a8e2f8a10ec1a1034608723a9c51f0e0d1c2617e81ea8c0f0ac419b8b508b034cbc9244545a772083a0a9c06b01f5037e309846f10b5001e0038c1702a6037c26ac06327f9037e1db83c11a7e037c0a984d50c0e019c15d808300d2089c2a28de7194a361415594571bfd151669f80df02a6135430380670106019403480fd0b02161c06f852b076e0f0415d82271a7e151424987091bc61dc4682850115851c2602682271a7e117423a8c9d18ca35f46f580930d6a03746f84607abc205649b18493249215166938d3508ae34aa26ac1532bc2037c11381a1034613546458d2f0a8a007c21595d10c0d151664583b703b6562446a82ab1a3913561e08581076e161c0cf806900ce019404182bb0a562af4572875282a7037c0a981591c8a0edc03383c100c60aec2a284d500d216042c380650a56067c6b6870912b21d4e67a82ab190d1c263b8845f08ea379a2a2c0690b02161c032852b033e261c4c6854512a113560a9815900d216042c380df00ca14ac1db80670782018c15d8e45044e34fc35a95a109aa09a44af44d582b201a403183b700ce0f0415d8e452b421c244c3898d131210fc62a41539a7e57840a943bd8c4200d43ba40df89aa037c03495e111ad08a60ad8cea81bf001c60b80df1a7e5784114815909260ef46958d2f0c0e128caf28c8a8c0f06840d1890d121e007a1dec6071bc611646e24229abc2037c1138d3f07820ebc1db83bd033e019c03182bb045235f46f18c9d27b20aac08487ad0fb21edc30382dd0c5a4c6c9508493050e31542778201040a0994192422980c6322c11380df076e019c1e080630576019402695e11a7e06740d1819f0ea628fc3ec80831c8a042424980cf0ef2371414390470c2608a23a9c423044e34fc22c845f1b8a3604682862d2542124c0eb93d909de31a43d5875319ad1f6651f80830ef747544c340df81be34ea3bcc19d03460a6c0674229806a08a23bacf8505fa50a2384ce4507820ebc4b8895f04d20a7226ac007182d062e01a862103d1054e0ce81a30d3e033a06fcd3f0d76352a003c2271a7e0f040d083af076e0ef40d1807901be062c00381532b7a1de40ed86b509aa1aec3ba842909264e2400f8e4500da0b0408d89670e12097413082af0642105c64b8d07262d1de669f80df0d6a001c0a995bd0ef6135415687788ef735f42308d808ef334fc003815309aa0f041db82bd01be01e43ba8493271205647228709023601ac63084612b3d1c260cf80f71312521c68384a71bc513566f884611c11054e0c580df00f234fc1e083b70856574c0a981591c8a01bc15d86b5023656844c944b780de48520a9c0df28a634fc06f86b501be516c215818b2ba656841db83c10576001c69f8493077a4d9c6e4934916260d7c697846d193633f46ed84a5066e2d2a003c1531a56001c0c582271a7e10acae984930e1212dc90a80fd0fea349c21595d30346068400f81d90ef200a4040876501f24c84a4484d4896f10ac0c595d3096e014c0278c92896f10ac0c595d303460684384801f03b2001c06f8d3f0926089c35a84b68e13001c06f8d3f092610ac0c595d3044e0134039806f0e121ad4ad084b718fe099c3bd802901021d9c3b2922501f210c42f286bb041e366a3bdccfd0306367225bc70909aa12dc6e295b500524b1226acd6909aa374a25bc77926421eb43d787f70ed612dc04084a50052326a3bccd4f1af2135601387d928b1001e0a9818b044e056472284d5009a005c6f195d300e601bc00344d582b2005c722818b1a7e037c03c83c1076e1354ae9806f0576046c4c386b52b4113560ac804d1c8a) (q (ReplayFast.packedGroup 6 0x4b6a8a8c70722a156be1f586eb0b4e1d12a36c439029248da24ec5a5093a160c27d4f219e423c8c22c8f26a89701f47444bdd8ab215445ee4223a89651b41c682232b5d571e988928aab8b57141c18ba6ab8b0dac5ea546d844651b4ae0cb3f05ae2f52a36d46d2b7b0f7c96955b9850202dc9f255b58c52189419355b382be056c54f55af95ee0b5459f55a983ba076c15e558981e65622ad0c6310939545619095150401567e03192daab3b086415f52bd8e5e4af2acdc2b325e14b863a892e0ab3305ac0b2801eab0f0ff46d24dd78e5a375aabec2c10576196c11552618b4a4982ab4c00901e9559e0058086a53f4a7c6475471813651c27c8c5ad07d23e42ab2c6c9241e1bbaa5bc6fb296d557e265858ca5ff0fa40a192feaaa71e64aa8c785032137e664e83e9033a16b440b8cd31bf23502a94c6d50262553aa8ac3210c660c929fec40927f935d61738d74aa2704c4aa24d57828e394c19382eb1aad29162dd853b1489541e1ed94c4a48709bc13a80672485540e8e0927517ed540601c814ca997532c5b954f98b5653e2a65c2d1299553e634d8744a9d305bca6454e780d605caa70c04325ed537e2e181d2a99b475c8e754cb85962c7aa58c599026e154427154a78b4a1252973c13725cd52561c28194a90f170c0b781d2a37710148dd546da8da0b2c5b954798e920552286c6fb097e14e40b1850ca8db088c59f54218f2652c29fcd46d1d02415c1219074a6e7055c0c8529f863a55128edd1ef081d1d0e2dd8742a3b3529c0cb4ddb8b32376a701c5af2a8a0c743a24df58b320f3c6edc1370351356e03180670575088e111944a861f0eec187829e8d130e0c1c28adc84470f9c1118689071a10541c683e707660ed4a7480908d131a24615822292cf04dcaa7468992ce088c1da84110d3a0f9c344873e92cf480ca4a4419880a1062111cd5b0446259c2018bd495d70f748ec496784460ed41f389672929291625f87428447356c5ea94cb290e09ec9fc94cb071a2baca43827b01fa29141118655253e2bdc03d8c1723b529161f394871bb6532c20d8387071a2bac0ed827b181208ac6fa801700ce291470186b92842305a6edd48715d6532c1c6819f070e09ec07e8af71bb6088c32a929f00f6476e60c8e8b23b609241838e7ca53f0f9ca4c94de9bb751e46ed81ca95d70f9c20d94cb070e0e34a66948704f60aec3518c0907ce03f435b86b928660a7c96d81d9002e380c0ce9373148b291456d89e715d60ff41ee8da5253e1e5aa66d1bd2999537eae28086a99b532ca43827b057603bc0cf86a307ce106c13d80fd0d6e50cc6ce94991832044469854cba406521aa64c2e706a9530603e85590329521ea43944a9bfb0f746fe52c587ba166c96254b190ce1ce2a54c1cf00d6471aa4fc3e70286031c0d8548d810e526401c81b0a90f2dcca43838d2919526601b8086a92f30941298c36a92b52345b954918cda182aa46c2cf15ed521e6ad83e7082a2f52a3fc037011151ee0698e50a8eb194438252e787ba47643c99512a07f018c973424ba8ea092c11f903ea8eb39fc1198e7ca8db51b4120823f1d1551b683082571cfd5196a79954ea8b31efc3c5545780ca05e292ec3dd24b9512e6ad8bd4a88f00dc14e541f84420af2a0ec0670455380e0fd86af0d62380c6935413880646f2701c72d1c0508b6033822ca573019c95c53fd82d6540a9fcc3e72456033418c829ca7b3102c8ed41fb8d3207ea8f1c53b23c54f4e0ad8338a773055c0e753b380fa15640cb53ad819a4c8a6b1c5a91ac5365e2d48d96a7270fd41b5840e9bfb47648e781311bf94e0e0b681cca6fb1694a80536787760ca29afc3d10e694d3e3a7907ea6931c2c6a649f184f60fac34e87450d130c6c14f4687879e0f344f845e78d12179c343533381424c8e0f782a0a62f1a7c15052ff83ea0c8297ccb7305922cfa4b3c69f12cd055634d8154a5d30fe46d252e18f2e06f26adcd5b25bb0b5c59f52d183be3822962c7372416243294fc85f0f1a166c4868737014219fca1952838ae2541a6adc69f1ab5497642f878d07ce166c63b890d0e6e0eeca66525980c6022a915c0cd036148561ff81c2a3ab217c39b50f183420ba48ed4f858b360f747c281a89c3b03bc70e504b8db21544a584f91828655927c2d20b239d3cd68e380951b913c6609e8143003d396e37783269cab0fe41c1958d1895394e1f492e89c8b470c0e14e3d8cea0a7a71cc4871b9138be0af81909c5702844864e2787760eb41e08dea9c3b03b400f4e11839e47a40bc4bb99772057453b4e0d85d61b4a3c3c7870fa13826174801e9c070f9c8ed91fd05d6182a6ffc3db0b36357c90587369bfb1b541944df9827a007a6fac2bd1bb60b026f8c6fb299137ae8fe904b078d379e1fc83f514ed378e020942c9bb701b41154dd785d60f1a6a7cd4f0651374e41d87a29b3b0f9c6ce4dcdab1a49da6e4c1cf238e371603580f49b8300640bc4dbda39607aa6d8d1cb03cd36ae04d82849b4b03542de81c29b4307e41504d9d853e366e18383c69b2f051c0dc4d8f87ce16b406681b906320a8263dc5a918f5362613f867c9b0b0fd48f84d81a38235f61fc81c29af30fb406682a29aeb10241e3498d83de26341904c9d87d232726b6c3e703de26341944d698b0612526b1c3e7028e03340dc4d5f8b36) (ReplayFast.packedGroup 6 0x5b56330860aada716dc3c5878d2382206c0e181090b9d5a46b488e5102223dc2b68c24f046a4462b2fd65f2da2044472c56d1acbe3e9ab57d6af1dee08f475744f98b0615d427c56cf85962c8ab66c2d12d970b5c58456c987660ea419156c79a5e044460b56c582520532b61c231048e3ab24a6c1d912995b062d787448137026c1e34b2187ba2c826cbc3e91b2d133e23c8cb88283131c0a042eb85d6133ab5fc47322b935d60cf8d74ad7b1a74ad75497a92e094412a8dacad773c640da56ad855a5ab2b5cc043087559c63828532946b0f3c0d5494d83ba0a7a372d671129a0b64372494d946a2532b5bd46909315ad63308696ad67195435e4f49851e0a347a456b18c4a18a419156af8476095488e56ad8c8e4aca701c3eb1c055aae1c6874ead53164c2c88bcaad4f152c2a08bfaad4b26044c982c9136548c6200840324610c3e1f3830ead470facabd8744ad4316ac24a569f927225b49738968ad3b0fa496883250646076478c569bad363abc1188e9aad37091c11d90daad170764b45487391a60b2c45f486fad3221cc164886ead330b5c16888b6ad2f154c5f242e9817e007a0a0c2e902815a5611d91d2ad2705dc0975691820a0424743494f8dda0c8a372c94f05a659c2267c6e5099d5a3e64984f7063e13d2b46c5930b2a1644514568b83b609b2b44d1712322119c774567987660ea41944a7386c2103a51dca7307020db451d5661acc259e2086c3cf079a0f444f940ff821a5a2479280ff1d0d5a2608181071c8d5a1e0349646821b3dc4789810d1ca155862db9561038139161fc8e44ad0b00ec92c4d9b8626366ab41d6832d0a08dc1278eaead0b3a6c12190daad0743fc77b823522392aeeb3a8abaad035a04792810b1d0d5a0608781111c8d59fe1dd83ad06512ab6035806d299128d616b8a3492bf257c556566d87d20674704d1fd1c120f1ab35c069023d419615782ab20c926de2a48553136d597e08281091dd12aee5268a590596255a556cabb2cbe59b45564abb95fa2aec16a898492bf59ac4af567d8bfe17cc377567bacfa59ec16882d9146d59f64a88957059a2532b3dca59059e28f2462c0c3118959e651e8a59058e2932b3bc90f07a247c2b3ad67514960b444a7567585920b5c4a856738b6e0fe43cac5cf0f2a070ab38ca3d149a0b544ab566fab1a070a8a5c3ff2b5929ce51e837114e5442688482ad22952f0e2a98549178559b616382cb12c55986b308a37059228d2b30c2cd05a6292aab1c5b707f2558a4afd66112e20b4c4af566b85ae0b4416c8aa8acd30f341e8897eaccf155403e84b508f914262d98508accb0dcc4d1566395fa0f6c5ad4dc180223702b30c2c9059a2572b2fc2cf058e25d2b2ec5a91941596e1fc8aa4acaf05742a383ff2cad54c6649953126021262af9c5a724e61d02a39c3dd0f1a217c4869473014257cab2cc54702ba595eaa98c4aacab4c04a5081b0ab670f1c19f82ba977356cc5dc47c187fa1f02b21c37303292ffe31986f09737590c5ff8b9aac871b6cb2156538b5206dab28c06b02e9593e3178204a9cf415c19b900681e303c4a73564d86fa0e0c5c2564b803a05e2ab3c0632ace03caab4c00b2ad15926005800901e557b6af69456ac8f00ec04340f18032004c07842f38da20bcaa7dc3fd29f548ae1f6922aac8b08dc77542ff8f720bfa513c135144d4c7e2e1931eac871b645c8564187960c0ab1fc13103c20bfa9cec1d7273a0832b1ec3d10e6d4de69bc86c92bf11b3e32e86ce9c7315f471c53d38272553a3e0c7990f824f4ab1dc3fd177958e634f8d78a7a70b941b393d28e730f5c39c53258bfe4c92b1bd5452b06054280ec3f1203958d61f18416ac6704d41ba8fbeac630fbc1e3520587aa4812b17c6310de957de05095f6a92319bca48562d80360054078560f8032004c07a433986ce0ce291bd23725ea13e2b05c5a50b1a122c27d4bff8dba2ffaaf9c67f05415776332807904e138be2a38e2e8ad704d41ea81992bba0bfc2b5960aa433486466355dd87aa04d4af98cc68def285caee8135200e1bdc7df5311a622583c5c2531186ee0da45d346f7a6221bda180c2e506013d3610a84070d45133626686d29c9f3d3408781111c9d3d367a6810b1de958ae7bf81051d2958a639682f1078d53b636f8597027253b2b13c36705fd5446200951090e30fbc4384a278272289ab12c37523b6331ab11c1d903b609bab10c1f101960a82b0fc2ed06b15876202961b87c2106aa55c59b2955586634d873cac2f0fd45de561581aa06fab09d219034d105e200838b082d5846329860aac1f0db45bd54878812521ab06c4051855582e3dd83a698db28fc1dd8c6caaa355443c75205a40a1f34b04c377081d4f2e01f93caa8e30adca385607843e0aea1a8c3510575581613d91fb053e0104b01c629040558063c988670fa918de21b8636abff0f542cc813b035157f63e695fb87ea103a904c3dd0b361e3442f9208abf317cc3785209921a482439b55f784ee0a8aafac78d0351505e0249416abe71e3c3dd82fea9f7058c2dd833929f60702af8c6250de157be2018416abdb00340098086a843166c1ee9421121957ae0209436abd3010401f8320abcb2ef4af0c6fb18095776540815b174d576e2018c2aaba700240a65515a4f25452ae8c03904d9573616082bd00da))))) (q (q (q (ReplayFast.packedGroup 6 0x51a494584ef10b13426684845f08d6370a684cde508b2371a42cc03b07860ec41df863526360c94a6c820490a35cac6d4470d88c634e2324c4a51695149e1348d3c888b09a422286490a4e37b2324c44504d208bcb8480f904b6362c9498061194e4d04966932105520cb4b9d84fd264e38a2293c44504d208bcb8480f904ca36b412d8d8b0c923434396870d19520aac02c835d04164b5431c832d0a4e38c2386c26904b60994222842b045e5c2407c8dad1b161cbc2c483c50afe15dc0ec94891c52191c156820d0e1a0cc43678e308e1b18bc35e46498e5e0174a1d832f264218e41058de11c511116b84929301f2099412d822f0e5e0ee41df844506aa406c3208c9b10b22144396857f0b0a33ec64480630c9234545a48d030a56018438693210cae343a5a4c65d06551926684857f0b0a1be419886490a5a083468182ad27aa343a42ccc9b0c82216467d8c89169234541989341041a340c15694891a1d2d269e28d0300c2329c9669321055213f49938d0e90b31904397885180ba50ec98c820f264236cc6dd82a92b9d1116117825b04ca21644169225088a18e43208b492e691116117970901f21cb4428901b04220cb4b9d84450cba149e293870c888b4a4c11780f926420844196820f05521c1c39784fd088a50e2b9dc2651a4608bcb8480f925aa352280dc25b1a3d2d261df83b904b609942298357085600ec397872d0aee16140ec939d0c1635ec31981f71b2a329466487d9024a148480d485190a2114c5a45439ab9e37ca5a4c25b2871214612d826510a22d24b9880612e6f1c5c6fd54399a5a018468f4b499b4601846bb485184b609945a4943910a250e4b9b97331b755cdea1c83310e42388a5a4c3bf0772096c13283572e1203e439783c32e6e0aec5a4973b19360ab4b9c8caeae771cbc64a82af2e723642b9bc3bf0772096c132835707865cdc5a4948905795cde12d872f05525cdc6cc82ad1c7e5ce632c86b2ae6f0994a1c97338e2e1c546d4570984d2096c11782651056216469e55cf8cae1aca9cec72f0e5a076421486350c15378615486b298b30ab4339939c90b31cbc2c483c50afe15dc0ec8de10856216431a86cf2e11216642c8d7718b2367a42cc42b0e5e162439683c50afe15dc0ec88590d9e182c32c95cf0e2e3772ae7d3a50e2e38fa42cc62f0c662164320871d1b29216642c871d1c6d3786ae797332e6a37849eb8d9eae6b18fc3208d7e9bc321649eb8dd10d6e3782b99c72f0e5a076421486350c16195cb8457318e2e3662b84d7092e5f1c8438a8dbaae135c246d48dbb26365cb63878db6ae131c74b84972b8e2e388ab84d31b0e2e390aae7d5cf1b4637cc9d2871d0e42370c6fb931b1bd1573eae78db30e3a38ecb848dd526361c8470f57098c26338c70555cf8c7e4e9433586112b9e35ec8e98dc6ab9f573c8e98da70e42380498d8e0eab9f35dc6ca87212636361aa4ec6130c2237629c8c6192b9e12f24b4c3e52e11212e033825f0115151611e80610a89212614781e89087016411e82ab0a891f6e033803b04b6022a30bc3e3036107fe31481ff26b239fa0ffc6b91d1e0ab431486bb1d1a3a1c0ff944d1d0907fe339864700c2128435588431096212441c87b10fce329c221823908aa11747408e831d1207fca34828709da1a1430b8e9083ff07fc7488c931d06517c73084d91bc65274723942d00125a04090972d05223a344b482d32e560e1c9c882250fb639fa4b4d3f312d15cb69f9897aae5726b49f9c5a527e613ea9c8d49d0626100c35d841a8fb708bc6498e831bc650b401081ff1d221874a2f8e6109b210d43ed883b2e563a3c72393911d1a1aec74a572b845e324c11e8e8b1bc61ad424c45458c8215121a8c3bb06a15ca609b95511bb55c9e34f86beae4b03542599672ae2704dc57587f12e255c8e2e08405039d5c860ad927706ce554ab8fc25b293157ae18d95eaae3b01949c647a98f520b6ab87c0c3093120f6b87883cae370cb407c9340ae33018c04453a3804608ec9d14161804e0582b8bc05304760202966c64d25995c568209057046a3a02b89c53718b9594e1f19652ae2315ec2ec570f8fba10d2ae9c0132ba5487690e8434ae1b155c2e8570b82b60ff4ab057098e961d028e2c59d0ab64712b83c59b0b9220248e7570587ca1d2c20d485390a64d7ab81c40f0eaa1742b80c595129551e61f294788d23194c225467d8d2219f2373c6a10dce1d12b7fc3cb2c115bf62d9853f0b99546ea6a86df2a35569603695a48a1b16ec286433d80aa0cf225dc05b0975335e11e8cd699a706746694b21879e2c8220cc3e308311c260188708ab0b0f54ac244cd85e21332292c0730a495bee1e080070cfe0ebc15156f9804e411aa11c64128452156035885492b356a44ac4ad982ae2b62153c06b054d3ece0308fb2a46701cc91956e9879e5ba2b14c1a12c515bde9738a9cadeb0fdc1fa8b50ad6b10ac0ed96b4ade73b2c2358ef6ade30c8c9f58320addf0f6c39a56ed87b206aab75c3a906b12c861ec8b20a3ab0f448ea56e9a3b606aab5cc6272d715b9e2db85b315455b9627794a6adc713b4192514b81a6452ab70c5b712b55b7e1fc8c4aadbb01c497756db8f1a243405083e705460eec63b51bf98ee24341dd91bea52b0fe494a521581a64852b6cd68b0ce15b5e0088009019d) (ReplayFast.packedGroup 6 0xa6c12c822f067a367c9eb80290eed0cf647e829b19a20cf433b8e210306344c38b8e431977148c6644677853633fc18f833d0312060c66d8cbb0cee1c5c6744cff8e5a1cac5ff4cd191fa37640c781890306372c6688cff09e2494247ec29b04b223f438e8d9e91fb0a6c12c88fd08ce5212664c72d274123f6233863f0e5a1f5c94992230e1e1c7427e93a11b7520a63968c508e1b15fc21481d90c6a15dc3978589078a1b3c6cc8ba10e1e365214dc29b1a3d127e6c18ba11b2a18442338055273a012467a8ce30222364441588330cae4a4c3b58d991052020467b802519920c6427792ea8537127c41580f9088a1c3414d88fd045e2e84620870f0e3631146199207065a0d3c9868c14a40f1cb43a99207185a509461e449f888a1c3414d88fd0c8208bc3978589078a15fc2bb81d9093e30a4214863517423104308870f0cd631143678d07a55630c25bfcc3108ea30ca24fc445053623f4320849f18821c6c619872d0e1e31145bf8459185a314632e851f0e052dfe11793d6893f2e84386429b8e1a2e8447e849f01f220ac5bf8467045e0a6c320949d0cd50a6e38688fd093e1ebc3b580f910562dfc2338ba10fce4b3427e80532746341c47e822f053623f4386822f071251d438386110e1e338c709429b98a2338c3088c7d053638da628ce07053631aa38ac63508521cbc2c483c50afe15dc0ec8ce70c2237dc71086cf0e2a390a5bfc49f01f220ac3d7876b11fa1904386822f03b22e8462884290c6a2dfc6734f998e1e431a5bfc0530c1e18445bf8e3708f24e8c7cc4ce799ce11e43354ce78e5e16241e2857f0aee379470786cf255931463868ba1093e03e441588fd045e5274628847908e6371a24fc05311fa08bc24f847908ce339664d93211c163794a448ca296ff1844707449f8e1a1cb43958ce71a8a1c3447e8b7f00a64e7c419876b105a4894a4e849f045e4c843208211065a1cac387933100524d34b8b86dd0db20b44672539fa93a08bc62853318e5a37749038dd499cb2f5c1c68b9e97431cb43958ce696ff014c47e86410e1a08bc9908b7f1c1604445d0831b063238ec6728611004a3456335939f2e2d2e860299321193632bc31a84290c820844196872f0b120f142bf857703b22e8471f86cf1be6370c9d18c79053638d4683882b25264b340af8d0f00d634526e1c76525264cc49664ba180a64c84396872b0e1e2e8268ac0530536025471a92631a0e04944198ce50ed600940404b7f91fa326c9ce822f0c82014c108870d0e5a1cac32b8dc3272a4e8c68a8b7f1a0e1c3ca3a973b05362ffc63e573b8e5a1cac5ff8e36a8eb0c6c71b8f99892631f25bfc8fd045e1c3432080530422326c9ce86571b864e5468a882b25262dfa68ac05327460cb465a8e1319020444040802519d20c6414d90c71a0e20ac94992cd09fa057c68a806b1f314e56320872d0e561d943b5929310664b3433586fb0c22339c7214dc3a73a195c32c872d0e5637ec3878df719cf0c6c5ff4ba197fe38ea5bfc6fb25992de639783c307721964a4482bb0d6523f638682671a7923d6143939d00a619647148e0502223e2a386c70d088a09ca386c66d0e1923865bc8ba106d22dfa386c1d90c52584467388e10e1a1114397872d273a182c47e8dc311ea11b46f248f58e5a23d43818523031e37a247acd7f07720efc1ab8dfb066223d247ec8fd08b624527c4d395259923f6117872d1af6193447e8ddd0e061c1427e8523065a149c9a0932b244523f66bd83b9077e1be4198835711f9339ea3a88e10e1a11140ec8c370c52339c9ce8f891851339e61083c307720efc328864f06ae311415e8ce718793e262179611185a3084397872d0c165cec6228f890a4e5cf629187029f131934030822f0e5a1c0c7c48704ae7730841dc83bf0df20cc41ab88f5185a115461856118e5e1cb42159610ae6b1c8438e8e20ae67008c0128c4cae5f18d4396872b28715cb638e8c40ae571c5c6224dbf8e561c3cb998db709da59f2470c8e11b3e4e74a3a866d1b5923862228273088a3094b958da308b635dc1e183b903b218a4470864f057a36cc1568b6491c335dc39783c30e5a0ee43058dbf057a36cc15688e09b7f1ae46df572b8e5e1cb40ec842b28ea36b43149610a8eb11143328272a87313b4377470d888a09cc336870c99cf0cc442cc2ad16a11c360ec83bf07720d5422282730c52113c397872d273a182c21583bf07720d5448a870d10b231146fd845b1bb9216647e8331066e33ea386cc211afe116c6bd45278a4e30cc6f4845b1b95149e2938c2908ca370a293c45708e230b2227c72d28e9111612d8265088a149c3868859089e339a993d3271b9611ac7004ce799ce0efc1dc83550afe1614295870699cf4f14b9594692636339ca1c8da299cf4f14b9584ef2636117c6d3871d19ce05fc689572b877e0ee41aa972b08b233fc6cf872d0e561c743828dd90be61bbc0bf84f119a15cae1df83b906aa1cb43958da31a0605fc66a871d0e0a37dc2f9970989e21bbaa1dd43b1b761c74721543b8e2e5cb2a1cc71d1bed4c9e23784751b8d4c6669c84751a614b5638b8da6a0371c5c6cf48598a4e099469187171a911c36386844d10b12146b97885090b3099438684530a4e2144386826508a65cbc293470d84ca111429388590e1a34b242cc03b1a12)) (q (ReplayFast.packedGroup 6 0xac414d801700aa095424f87e102220204011860718fe36b23f0c7652e36370a303d1d318f1127e158829b1b1a364463f91d118b50b8633282b11a0e4e7414d86570c0e09541708d8d1b3231fc08888470fc2361c24f87171aed0b866838255273a195c1588769002e044417097168ed319946838635053600944238c7f218e338438b8d0f1b5d0b86683939d0cae0a6c6498287002e1d943b480f925261edc9a092cd05c20db437d93951b75211e68386350536008cb998d0f1901181e683939d0cae0a6ca0b8c450e2e309418d86068563341c9ce867f13720ac46448e3b185a0a6c6838c930cfe0f0c1d882a3002e10a431a939d13720ac46448c370c1e32bc04a8639087a32546108cc1047a151432b82a9188a211c60a80c51b8932561588d070cfe18d4214872f0e5a3252657cc370e5e1cb460888431842325696386bc99130ac414d8d07192619fc1e183b105464e7400b8e191c86196c6578c89193e37b46bf860f10853226721829b1a0e324c33f83c307620a8c657939d0cae196c15880172446128c64a8cb51bb2211c9db8c88a447005c5ed4e438cfe0ac435e4caf8536341c0248cae9c330a6c6838c93018a5a1a657c063022a021a158c29b1a0e324c33f83c307620a8c4dc939d0c72005c609864f0caa3304062968517b60ac425184a1195d33066168c3d184219cc25082ad26a24b3a4dcc67f198226e2640cc7319021c5c62f49b99a0e4e74721829b1a0e4e7400b89b90c9e19545ed8ae91c32128411d8d7e9c3308ec6c849b98536341c64983c307620a8c9ce80170d7a195c06289b904aa2ba24dcc57f0b0a14a470c8ded1c62044427f89b8a40f014c088823b1f15330633f8d07273a3304721cc131c77196435e4cc19a0e19fc9ce801719825acc6a18d2d2d2a347a660cd0728d2162433f96e5273a005c327865b1a7a347c660860f004a345612186410222345271bc2ad1c59344e9228d8c85630ac46f94a5b9b460ee41df86510caa37ec6898d7e930f019404342c5a92e2ba2158c03b0d4e005c14d83c30afe0ee43ed9259011635fc64f82c500ca0ac45af898703a6035452d4e2d8476042c02994509c4708f468f4e218e1e1c6c70988291c0137a632d86b29bb332a411e8c9498fb31f43878c809b9f0ab45af4dcb80b6128c9ed4dbf853638dc63f8c7c9b5b474c71a4d958e5a197cae44d1386ae08fc9464d0f808a517264cce371c361c448634649855a2af20ebc1d708c2116c6e341d79862115461440178c92005c0eb829b07860ec42bf83b91a0e324c9ce86550c9e3264a6c82bd1e6a03dc69683c307720af46868c31187a308460882ad19ed34362308d309a0f0a6c2c48577092e31fc24a4cff999230b46f284771bd133266648c3108ba30ca664c46108ca380264cc29b0b1215dc64c8c93092d32661e183b10d3e0a8a324c6491a792de69558c3108ce3792324c1d7002e4aac3248467186119260eb80172556379200bcb7900c6075c0328067002e0a6c39783c30e5a0ee41df81d9057633ec6848c991bca327c6bf8d031bda0aac314940d0c160d7c6fd864f066e19246f94c9999fe075c67d8d09199232646454cff8536023a67dc29b192632640474cf7894604244c44c9987860ec4a6c4b4d87720efc1af857f03a62d3467b8d0f19f6322415584a704722afa5a6cb4d192a326467f8cb4969b341c6bb8d991b22141c19982af1699341e9618db31c7e33fe11c850715b133a66f68cc99b9e11547024c5188ea11746f641d783ae332414d8ba1807601a404641d783ae304c5d08dcf11eb304c0ec8635088a362c14d8c93047623d25d0c1d708f211ec628939d19d21c5c3878dbf1742383a674c57f085607642bb872f0b120f1431a86cf1c2531463968dcb19d231446ee4ce98e2e1c3c6cf8ba11bb1337e215872f0b120f142bf857703b2375431a94690d9e13b466dce3f0e1e38ea664c1d903ae30a431a857f085615dc3978589078a1b3c6228c13186e30c4a348475186613b4303c70f1881075e215872f0786162439683c50afe0ee42bb83bf03b2332423981d7088a1b3c305865919b601cc0378069182a0d7c1628c11184231143038c3c99b7332423981d903ae11142378b7918421cb4397842b0c1619642bf85770b120f143678c4518660a6c1dc83bf089a30541af833717ff30f461083c307720af411e8bfe96f30a6ca5741d7999211bc23986330c5e17cc3098421065650d4026807300ea01a460a8c21186630e46208c110c822de461e86730562075c4148c4483af075c36383370be233463d88212999334f4609c1d90c5258425ffc2ad15711e9e396865d0f4d1ddeb9a8db70e3636a219ec65f1b465cdc6f6429b8536491419e8d2c888b1cbc396842b2da90cf619e8445199230a43bb829b04ba30dc31f8259184a08bc396872b19a21c746208bff0dde0c7c26893e31825334614d825d088a0cf461b8259184a18ccb964cc985360974222833d186e0964612939d0cbe5caa47ec67728d11dde14d825d088a0cf461b843d1a0d19de27796e2867b0a6c12e8259067a36b421e872d0afe161433b8e2d0e2638c466488690a46060c68646778536097412c8dad0e5a1cac5ff831f0312337a19ec29b067a4e7432f86770e3a1c8438b8e232e5e390a33bc29b067a4e7432f82591b7e36ea19ec4670c7e) (q (ReplayFast.packedGroup 6 0x44729cec08d02414e561238c3c835b0f740d652c388024b0a9c5c3871f554d9e20186a2a6a3030414e534d90365c32998c37d0e4d4c361ec8ddaa5870e1ca2a510b8db25bba86bd0d7048a0924118910aa56f129c7b844d3802e35846ac84d31add4abe00b828f208d33461e18cd0a55b129484d52abad86411a954c597097e04e4a8d4eb1848e08c41248eb0a51b0e0cb745251856e0c22911c0eb290d482eb848320a3e3450489584592265368e1ef8da2996b32d4ac251d98c2600d4124939aa23b03ac2145043991e13c4aa24cd1802e0a7a3f4ccd10fd13ece1ec829103553e1e00b83c307620a7a721d6df2386565a71dc15d202538de6ed813723b138c61fc87558eaa103a2e4c5c91c33531c40d4dfb826a06426fbc0172831379613486709bb30fc40aa473f87de1a7439f4dd3abfe53cc26f4dcf8186365a6e2c5a71b871d2434e953c9b7f1a7469a4dbba3ae565a6d7c38d012136b62d680c30371369e1f881b89b470e1c95b4d178df640ba66fc3df19bd341e2d69542864b0fac1924d03a0de3a04233907499f7116c7454ce785ca0da437d94fa99c3438411d8ea299bf0b9c1c3832499ab0f449c94cc185ce0e1c2008354996b1fc42e84caf84965c5264ac5bf0a51322632f900e99030924118911c98f316fc2954c0b880a51f24f2c4032551245613586709093186c42444dd894219cc26e4601851a50822fcc28f031513763228c9488574ec426e44298816471a0ffc42918f2420c48a8c7903fe10ac22c90a4885731e4215909283ff10ac84990af13ca116c30085f90ce21ae411786bb21523a1c853826b04d2098c30c9071208e417401a8061181607fa63cc9150c0217e46448671122a3224640842b08521ae435d8caf08da115484c8e8521361864135826920de410c01a828f18f207fa657c22f191210ac21490812116422423084a10c8a19cc741826320b2325603082ad27164c82644c42b08523224840845f210d322622a846b212d32062158429212211548504c799ba64da2622c3e703de4d9c8f6496992d22baa60ac2e707ce5432609c40b039d2ffe1be953293cb10a484149e38f1e1ff426e49b987be106a4b4d20b2b5523f636a81311f0923d633f80a12589136626c8434868b0d149dd484786ba17ac3424833827204d44f2482f959a04dc4f147e580ce4e323d0c04f020e11e4040476981f24a4c7c382108e33015401387a08e2b41241238e888e1b0f8ca5e46cf87c631ea331c61f051a4954a1f4443888642c4851845f2129197e32f900b0a06427a32fc50109fe4042303c61b03fd127e0628c928887110c85284632125110e23a845d212d0f162ce85da867b18541248ce2856300d4219429b8b4225a20ffc28f048a07a200bc01705623804683939d0536505c19e8da70636383c38d871103fd0cf638c872103ff384c3288e04802f0a6c683941707620efc47e82b11a0e4e7414d94170636005c32f92af1a0e4e7400b86550562381200bc2b11a0e4e7414d8c93002e0f0c1d883b91b060cf4702864f1c160af4156869f29b22af435f930b047607fa19ec33d05620a6c6838e13282e0c6c3878e0e867b0a6c68394170636341c9ce86570ca2197415880171bca383c6c18e051c16184468b43319c361c846d742e187ba47c4ad54253847a094c6bb42b19a0e33ec1588d070c6a0a6c17083311a1e110c19e88f51a0e4e7431c8017053637bc6f68cd518fe193c32a802518ce37cc71b8d7e867b110c14d8d070c6a0cc4687941706360b84158939d0c72324c1438429002e1cbc39681d9067a37bc6fb8cd518fe18440128c670222095468a8ce71afe20bc96387b71be60b74ad3817d0552327c681834b2a750cf60ec8d070c6a1114198870d1a0e4e7432c829b282e110c0ec863504aa04442bf84290aee1cbc2c483c50d9e0cc418d82e1056218e46498287085e005c029876901021dac41987151f16337a198c2e11a0e4e7431a842905361cbc2c483c50afe0ee42bb83bf03b20cf46168c25182611143678659186e30841ab8c4506622ffa19ec2e11a0e4e7424f86550cc20cf224fc11105c20a6c6838c93050e4e7424f88f51bda368c6bf864f04a2014c7c58df2893f044417082b11a0e4e7431c801705361994a4b849f18fe181c6338da31afe008c7168717055a37ec32b8df28c0f19940888d07273a18e414d8c93050e18d421480170e5e16241e2857f0aee076436786591902211c3038db31c6e35da303d73100a61c5c7c58e3e893f0a6c6838c93050e4e746f78d8d0cb2014c7c58e3485c3110c683939d05c2197c39784290e5a18d496386550c0e525c331849f0fc338fc38b8db2893f198c0888d07002e0a6c24f8c2728ee5ccc24986bc8cc70ac414d8e251c5231fc8e88c728c0f0a6c683941706360b849ce86551a7a110c683939d05c2197c39784290e5a18d4963825519b6127e02a82b123a233d43088dbe8887341c158829b19261a7c61c42e1802e341c9ce82e1093e0444158829b0886193c32b8e251b1638c463f823b108e3eca221c11100aa341c9ce8639002e181c6c884a108861f943fb95388c0f04441588d07273a0a6c00b823b23a638d47148c7f0ca2181c71f80231f65127e1e183b9184230dc32782bd187a12846e742e1802e0b8424f8c21187a08f48e9449f8cca10f4683939d0cc6) (ReplayFast.packedGroup 6 0x372c2678c908e331da47028e25186e37b4088861b048e118438c463f89ba18ac24986b70c7e1da47028c3718e637b4714824723a11da65bc8b2a8c7f005c3b444dd802e137424986b70c7e1da68238d65183a357462b8d6b04aa474231fc28d18e631ac6068c67022232ca26ec01710462af408884dd1ace38946598dee89bb07fc55e811109ba010c00b828f1aca357423c82550c1e338c31f8055106a20ac67a931d004a38d42518cc51922025426782711aa222c43b491c919e5133e397865b05721aca222c43503ae353400b84cf088a2af44bb8d65051e389255ec017183a0a3c61c49779a9a075c21a84cf088a208c00b847912ee359c30a80271a2a344a4bbc82308f2005c307828f248a354442186bd29123242411d2af1c0d111621e8017157a25dc8238c310492009c222882292ef133c4bb94890d7925de55e80170c56133c4bb8c1d04924914608801707860ee413882bb242e30824bbc479022225dc35e9489023d2af626780170e5e35947028e25186e186c0888247004e07a43d1883b0f6e0b7415493692e7238a2460c5890aee126a26ec017118213746b348c1851e0a3463a44458f3e03e455e8d8303b6111431888c0957b014c67244cf8c56005c39684930d6e5ad41388b25099e411c6188c6b1c16360c08582ad251d133e1e183b9057a133c11e8abc899f005c6108d511b22133c62d4abd802e19045938abd183a35ac62b8479055a008c7164abd8c2a0a3455e8c0c964f2abc5548479055a30f2592c0171aca381461b8c731c52362c7588111051a568a315c01707860ec414e849319a110d60eb8d3d11aa353400b8b25208e371c35b8e0b0c76476400b90470492371c310803507720efc684932708e620a46188069086a30fc0f58c6b05ea00dc044808d01fa045412f8ca31b064fa46788521081a518221ac017208e188401a872d0e561e943ee8e211c1e18ac37784d108692306707870f11812c9646a8d4d1a521adc6a18abf0c7611ac8ec4abf802e346a55ec479004e345246ac5770b121252460ce131b2a360a42cc619006a0a3cac741d783fe353439785890e5a15dc0eb81db0caa182c35d8b2489bb0a4462b41d79a9a075c35c85890aee13749aa86498d761252269c3c307720af400b83b1053e2af442c84d30c9238042368c328c9311c42348c3089a72304269828f1a1a19246c644d38b0a15dc27a80171aa2134c1568b60918316142bb84f5155e2c9c68684d290b3005c1e183b1053e35ac9ca8c3d1c3e382c71a8477155d137642c801707860ec41dc826b0d760af414f84dd187a387c7058e3508ee230455f44dd802e2d8c46a8d611b0e30cc26e8e1a96c7005c8238d8316c6381a46ac01711aa308460e8c3916c70ab414788b7157d2356117801708ee044446a8d8d1ace0ab43238053289e058246ac5890aee2354b088b258c4e125246ac0171182235414782ad1aa121661e183b910520af41df83b926ca0d7c68f8b2510b23522592d36519dd21666a1833710b12afe3379610957b005c6e38d7b1ba230a46ac8dd509bb0a3c90341d79a9a005c1e183b10772075c6968b6319921ae435d82bd053e137498580fd1b3251d47c48abd1af63754a5982ad157d2af6a4b8abd1b06363422a84a1051e2c92a4bce0b1c6a11545574abd80c20ab47c58abd051e11547035475802e0ec41dc83bf27124c6c9db832906be0e4a7c4c2311b0636446c684a1051e2cca6ccc01707860ee415e8d6b208e354425082ad16d5137600b84dd1a1a354411d8c1c9a1b08c41238c2089bb13746868ae8999307fc696872f0e5a08bc13586b90d7619b4337860b09ba343448844dd9862308461e84dd18712d8e6a681d71a5a2ac413581ff0e5e1cb4336866f199251d2558c5850afe14a400b83c307620ee435c86bb057a0a7c5588d831b0e36646c8845d094213fc5ec4ab195622d8c71a82ad157a2afc21f8ac29c6b005c6b5828f1c692d8e00b8231058e35848238d7309fe11745b14ab1802e17e41188d611ad635cc27f82ad160517e65588aaf087e2aca227cd7f002e35741e183b107721ae435d8231057a37cc14f8def055a0a3c55441d78afe16142279485069e14ac69681ff290a13f4227832d0ca21cbc3968f89293a52bc326806126821eac3d7925b0fce111c2fc826b0716075c38586270ab6182c007843a8bf31aec9a986b9292e52cc22a85f91c0d52ce6e384a11ba952be6c1846108aa30846bd826b2bcd52761179353292e08c46c184551af5525e00b904708aa35627c4c0171a36347c1188f88a90b1cb4a3ec6510e0551d6488860aa8bb040494754518e5a0ee41df835706aa1944b9e520b802e1cb41d8872b077e189490595f0a3d300e49454129825247a41d481b4a36f12cc8db543587f20f3c2ca96d3035550961ba8e42a833130c2ad84f4a7c70fc42d793eb09121d1291ec1ff05460a7c04a923ca62707fc203827b05ce477487881a32df657a400f8aad2c0d4ad61dd83ad06414a3e124828d251d3e0e7c1904685d307fc05982e8959307fc05d931290670df41c18ac8905f20cc4174c83892658bc3a2421d83fe08740ac40039906000c95a530f801a4c3a9edd3db1d1608ec83053db84aa08f473f53d78a0e42529ddc3cf27254ade85492b72125406680c881aa47303ac2059238a743102ca59539f8b86)))) (q (q (ReplayFast.packedGroup 6 0x37c02f825300b6113402d83b9077e0d543d382c5086a0cc4709846b1bb90cc6198846b25a90cc621a901a858b016c1dc83bf06aa1e9ca1d405b802e0efc1d88b790cca016c98d872d077209bc20a93b70e160d54a1d87050e0e17cc98492a084a7017c2278665000a005c1378005089e094c02fc4f7058a019c27b8527000a113c06f924507720efc19881d7045e134c00b8d2d1a36350c6988cef0c2a017c67a44d38a4e15fa198c57f197649142a2822f0c76134c3f08631105a2afc92d863d076215dc65c8c5f24fe313401c833118c606dc99c463d806e510a31dc4d31a8618c431d8d2c8c63005ca4586308c7720ac9499381191915163328451006e1512318cd550e2e35ca2c2d5790ac113de27b844e8aff1cbc6f44527889e49142938b790a4e0b162278665000a005c13a82c48a4f3534002844f248a005c1d883b9077e019c27b84150e16149c9bd832100ce005c1e183b1011e022410a803711c20a746aa8c5f051a2caa293c5c70552005c07e8d2d1a3634c494784bb18a6045464644f7a48a34b422f8d3089eb165ca8d44d38c7a18ec71f41d7a1ba0d6411240df81be113c00281d70e5a15fc2c2886910a10cc609280390fe9075e92280df889e134c0eb844f000a005c269872b1a9a0ec41df88510eee037c9f5832125e9037e00b80df0e4230cc6b08d870c2a009c68a8e0081bf005c6d48d55184a35dc6cf864100a6037c42c8db30d6e0cc2129c25315d1134e22793190772001400b844f0cca09bc12983bf09a65c741aa8ad719de347c1978d2289a7001400b83b1077e0c8456587730e5a15dc39585850de21bcc31884f6889f34f40028d4d002e1cbc1e185890e5a0ec42bb872b089e1decaf884d30d760a7c32484f50a4e208c3b993890929208e00b83c307620a7c5658aab104611b42308829051e35649aa8d5c905337449aa8dee8c9307fcb4594908a4f13d400b8c25183a2af46b88c4089eb005c27a8c25048a307227ac017048e09446aa44d39a9a0014324866f0e561cb43bd95f10c92189c31186b909ea491426944f5802e0f0c1d8829f0e5a15fc2c2852709a621a42c2857709ea005c64c88291aaa30740c78d6090531cac1478b0d155e2f7c1228db68c9307fc397872d0c911dee0ff80170e5e1cb41d883bf06465ac490586498c92584430586550ca233fc3368ab114b630b2324c6032db1113e69e80051a9a005c1d883b9077e1054227832324161dea227cd4d000a34f41dc83b1082a16242bb872b089e20a43a786bb092a07fc032872f0e5a189c01e93b708760c54336855b28a2592c305444f9a9a00141dc83b1082a1dec0ff83b90e561cb46a695f1000a19241d884150e5e1d3c46a88b10c4e00f421d8315238a113c33688ef0c15113e35c9121290a0f0c1dc82bd011a113c0318b4c916322c46a648d5a71222c635d88d48c93162439685770e560bd4af8877310524e24324482987720ec420a877b8afe15dc2ed870a8ee7005c3b98d551ade0bec6624773a54e0be417e8ccc8ed34b9c5f0463f80ce098c9c6462b8caa098ca0e44cf881a4aca0b0c05302c111162da8c84886b1cb439586312871075e5bf847908f6380202dcd0919d100160eb8d4d086a18ac222803d00b619fc24986b70c7e0014055c25f289100162c4857f0aee16140028c7318d61da423a8c5510524c6c63e400587860ee415e80170b1215fc2bb85850ef600148238d6508ea117c6b084cf27bd0016421802d051a02ac7028d8b021e0ab47c582dd000a56dc3da40ab86c21cac68f8c3f0f461edc3b9879f01f218ec146802d055a4c84583820d05b600141fa82e101551dee7148e0b08ea117c70f8df310524c6c66d476998e631ac22f8c668c7f075c21a805b0926353435b85448bf3166cb744545957e350c69e8cb918a5016e21a8445007a1dec02d84dd84be023202dc5f903ae10d455f862b07860ee402d82a9057a0aeca448b2b051e38946f78d8d0c2a151202dc1d7086a111455f88430ef617e401e862b09ba22c43b4863f00b60aac7c78aff051e37ba02dc1091b1635fc02d84a3263922c6655828f16551dee2fc81d7088a2afc1e1857f0772019c032806303a60aec4218ae9010632343b481090ef5210e12482311b151da67028d830c2a210a2fcc1d7086a111455f862b078615fc1dc88b100ce01a4032806312ee074c15d85f90ed20aac4608823051e33dc6f748c1960225c406a8a4a8ed32c9465445f9957e01a4033897704620f0c1dc8063057615fc032862b0b0a020c46087690a562aa42fc82ab193d230604183c300ce0ee403182bb00ca00f400b872f07620efc99786bd0d6617cc32b843b06be13bc19483929163075c21a8445157e00f431583c3077218fc38c825f011225dc4588e051c4a37b414788c1057630bc65448b183ae10d43158445157e18fc38c825f116200f400b808912ee1af498d872f07860ec41dc872b077e230415d811d0d6617cc21d80c309de0ca459282ab13d6208c147845f1bdd27ae5838afb295627aa592cca308be327a460c115118125de6c58d7f08be360a458c63f08851da6411828f18a2386a38cc03d011918fe9e386bc89bb510446044cf90524c6c6b9870f1add111621a862b03ae353400b844509ba18fc38c90471aca359c60e8d5d08f2183c12a8ce3155e1af441582712526) (q (ReplayFast.packedGroup 6 0x17ec007801d0c12076496b86f104962324147905484970764883824b2001248e1478fba91db22bc20d424b851e092a457c08703ba077c45783c703b2076caca819d0bf6003c00e86091a320a3c45691bd25ae232437888e784963f32457c413115e07640ed90d72d16234630185fb0ce122ee49188b38db6318a457c4132d1622d2442cca319c1180607582ba810f001c8fe80870c0121b686d823d21fd1ce6876828d1e7d18061ef860103b607740ec92910e7222ec436904d0d6a0b1c15e88d090db22ec0ec81db2522003c0ee801d04620a3416390631e3a234435a86308e7307640ed92910bf6077430486f10e721b6c46481e3209a1ad416382bd11b51ce60ed81d920ce08c4828460187c60f7c2fd860903b21ce44368885115e22cc45686f10db6180243acfdb1ffe0be47e9486d87c60f7c2fd800f003a182443a841325ae21b43788c6690eb076c00781dd0c12076400d9623012232ecaf886bb019e045483b904d20c6431415d8f7705f20aac468486d87c60f7c007801d082609ac96b886d10ea23b445d88e7258a0764050811d0d82522414693fa8c031804828486d8bf6182437881d926091ce61f183df081a17ec0ed800f003a18240ec873904da09c420992d70de2319c662934b10da21d2633c1d918cd331620692c511da21b60ed81d9260604d47de8fc900a61ad4b568fca8e730f8c1ef83c910da221445788b30b3633143c988670db61ce2662c8b30b364d2c0d54087800e47f404383e3001e006c07e80cf2d01021e66280fd001e00540434cc587c6003c00d80fd019e3314b1184131e5e043c8574cc587c6003c00d80fd019e0f7c1358cbb81221aec30481d91e5241dc8268c652be222ec17c90c4997303cc93e48938db6224a659c00f002a006c0ce80cf02b132ae35283ef1299328e12382311d69327e1f0869f1299223e09a888e9933167c9e14c91a8e657f2646c6d5060531f61fc88a898f753548eb96fe98e304dc09c888898bf16ec0ae8b0c98b7153c71b4c19a172141c80748bf87aa5892443c36706d62392439c19d0e560fc48fe423390e608cc07e800f002a0224b454873846608bc63885fb0c120cb41c4838b110e22fc60c86f118b655e420481d920a203f4007801b019e07746a2819d03be0f1c0d78fcd0062317c437887298bf076c83381d920a2180c0ee8015057a48d484e93410f56489492d8849218a124c35a908d21564a1485f4c5b846617ec304838918321bc445f80fd00360e2c00a8c5b080e562262dc1db20ce03f4b168f7b10de0aac4694c1981fa003c00d8c7104660e241c58887019e067400a8c18917f03f4007801b18e208cc1c4838b110e033c0ce8015117e306639583f123fa1024203962d01125a4245fc23307120e2c45f88c8910f17ec304888724261bc47958c19119322ec36d88c8983317ec30486f11e5622fe45f86db05ae2412443c00f003a052c78a824b110e22fe16b88e4910f04d416b888a849722ec09a8886846703f4007801b18f622b411980cf18bd08ce07e8c7118f608cc4568c1905b222fa119c8ad0466316c45681db002a0764a4c824a8467076c0ec8f1b1e3a08cc78f4c7b85aa22d260cc19d0bf6076c00781dd002a18240ef81d908020f8c1c383c7010e1cac68d8d1f18321bc411a8d4518eb22bc36d88b298e716dc2de8bf698e3028407e800f002a31ae044968098cf4c144444c6585220a34826492391da1b744914c638db223a262fc22f01fa003c00a80872d01316e0ed81d918af4104118905686730b9419c4c558ca64e9a2bfc2c10afe0aea629c2c12b521a5a628c0170786334414e86b70c6131365a08b3925ce27d2620d55115d530f62029704986f56340e04c3384b65072618c43f297530be3528d78985b170443444ab8b7212c421f84aa8cfb0a0c33e4c29896a1742612c15d0a825582610c40b01d6072a608c40b03fd30360448e8096c70f8c2d1902516c606d25efd1c7295218ea5bfc5b311a92de62a08c5c88fb10fc23e4b63ae4627ac64b4aa9aa9e2aa462545cb8a6e12fc2e58b61a762137a5a6c55107065ca2593d1c50f9a04c43c68aea8f0f065c3c3840e964b47048d941ff8b8249ec0ff81ce961b0fe457fd55303812afe1c18abd87a2390a558c78d10be2bac8ef87348e830fac3a04aaf879e0e0c555d1db1bb5214e36d837710a504ee2cc813b1ba529160ae8a4495531ff43cc4299804e08d402995d704210a5614a8299078d296e11d9320949700a423680532b7527ae04a803f03fd25de8e38353875206da158c031244a496c63882b0809f013c1a9497180de492a4acd0ad1efa041c74948e18932321c82348d58b221732458c3d1298a475c66a48698b3e177a0ffc1ff23911b3e0ff86ce90b307fcb5d485183fe5a72414c1ff2d45208e0ff92d08feb07fc70447e183fe59b23d3c1ff2be51dee0ff8f188eef07fcacc477383fe37e2385c1ff1aad1a5e0ff8e1c8d1707fc6f5464983fe389a31dc1ff18f518c60ff89588c1707fc632457f83fe572a2a2c1ff2a2d149e0ff8d2689ef07fcac044d383fe1a2a227c1ff0d2d10d60ff957a877f07fc91d40b183fe02c2153c1ff054d0cc60ff92d8858b07fc963425383fe49ca06fc1ff0c15007e0ff801e80bf017c7d684a32301017e25084a51f41016e3a3904329e100166a68005089e) (ReplayFast.packedGroup 6 0x1f2c3e691c10f1a46cc0c081a899e71a6cb874295802e0a52678c3cb2849136601984d886a30ecc1a84cef80a64e8a676c0672e3d33a600b941a99bb005c66e4a5b80a6296a4c3c039130d3396200938a8fcb097c3f24ce188be372a373c5ab0dcd19261da864899b7005ca1746938d263622668c0171aa1307600b8c1c999b52a4708460b83f6182a664c4072b652b6611e9422840f081c56c485987d22162662c373296d32ee1b98e2e997300b46854cb3802e366a324c3c30c91327e25785d098f71004615494d85de1b4a498d477054123be2c98af891b7155c68048cd84f658e23aac7550b9922961f786a529ad222e062931690fb233464f88a5119a07740ec8c7b129a0a848dc83ef07da0284477887d1116241243ec8ef0142236c16883f7018a225443e859b06ee5ba246dc8951262236a63dc69f119924763959630914b229448e89089117222c498c59b2c02243248ecc9f1199229646681d9116631ec45281a504520f3c0ec869f05420284498859503561e34440891d103646da63dc1dd03b231ec44a4ca3a3aa1f32452c1dd03b207a444a81d903ba07a41e78383114a565c3e587cd0fa247043c694730f9232ac1d385950b6e46cc8da81810b99229665583cf03b2180445294730f9a31f42074c7b87da033414e41e987da4d42054c02d015207a2463d0651945230e1188249224d0a961528cb1121122e61b182e52c810a9616b82a507e2233434e894c854b076415288b3117232c463d890305ae231a459c3ef1b7d0a9607e88b319620a9465988c301ae5a6446948c392020b5c4614cb3854a03f400a81d900361a6c07a8f771ece3c4c14988cc854b07740ec83ef0d3a0a92658cc9f010d328e7b482ad1ef131ee46688952ada2472634c1df03b24dfa45cc8b918cf0fc44544c4d863a0e42555c791010d24b61f595d492530fdc46e48bb880e0d7a45cc8b90e8e168407e80150036177c2e08cb8917303f4459c00f003632ac06748a98e8e05521d3c92d0453003c00e88a90452156c0a688b3074e156c45d85fb0c121bbc7e648b3926a22a4114855b117214b2114c8a9045231a4984852d8bf6003c00e860903b2053472d4349881253a2114c935115222542fd800f003a18241a48895115224d445982290b7e22e4261852d07ea31f40b788f891730d8444a85fb001e0074304814d0dde24a463d8c4c91670d841e7840f11921f3436a878d15d604c48e288b8911f1b5444743498de2052c8e288b284530d8444a83cf0c06003c0ee801d0c121c141a4834f18ce31a411486d5062e24d446483f718fa31ec46e8d7518a22332114c36118d20e2445485bf112a2aac2ce9419238a538c0989355126a0f3c0ed81df03b22bac45a878d18f61f34466840f07ee31f4ac9822927b22372555cc69001e00745554c69915222542fd800f003a1824378814b238a22cc49a4c67915216fc6344aab829a24a462682d3116922ce45983a71f0924a60ef81d9270d23f619188fd064122a644a8c670c12180c381893512520e0c2cd81dd03b231ec46688a90f1a217c48695ab0faa028433f8aab11dd22a61e781db03be1e0c3e69597081e22a41f983f706ae0d7c46e8157296a52ac2a38195110223bc03d8389116931ee1e782d7110231d43e69597081e22a41fb94b511b931d63c6885f18e3243414895aa98cf18243018703112a0f3c0ef81d9126a24a447c8c630b360fd437d93bb2dd20b8446487cd0daa1b6c3c688ef15d604c419483e7119a0a4c8294c6386da23e2555c3e70549248e1e883771b761f5248ac8092df924466328f2905220a3c78d48f398f60e7ca7648e985ca53b2473c40f0f9e1d6c0ed81d90aae1e1caee872691c716dc93b48d18b264d7a464d4cd081d22f61e78aaa91730f3c20787cd0f1a37d449248af918e0b2446c489b90be5502449c5b70aae22462c985cc911f04c48e2488d8a8e317a443c5512e5118060ed81dd0816180242bc0a7034d1c962a588d4874f31c444788e8866b16bc6d3428b881e215c3924193910e238c1ba88f2810f224444680870806100420283f30752180c3048705119a2374454819b04f2076c0ef81d9058e22d41c6968b064201e444989110262056c1b985592046405c8178cf903260cd41458785074d224e00a801d02e52246043840111f1223604384051152021c20188dd119a09e447783d3080223e4172819b080a0fcc00a801d02e6056c44680d119da4b82446c40311ba100447c815b003a0054202817303b640141558f5a911316dc90a484389ca4d6a125c6db11dd021e00280868453076c0ec8e2310863592043d479010e092c4448229082619fc36186030bf62452114c229010e07740ef83c703b20a3c68c422983ba005400e81df111a52941ef88bd078e067c44d81730451223612585fb03b6003c0ee80150c12077c44683c702b232cc3788115057622e44648d93055632c2446c5fb0c120f8c37888c911ce003c00e814a9113233420a888903b2076c86b822f11a1222604383df07c624d445a96230cca4aec45788891122223444985530b265bbc431875b266122be477800f003a052c45748ed826a3f72457c1d9026a248a456c291051e3cda125c087115e23b41f183df0496318c2fd81db0c1207643788885115a0a3c8834c6383b607644648c75051e3a9c11d90e48497))) (q (ReplayFast.packedGroup 6 0x414c310803524e24044028846d048e0444add42078006423c83e863f1d26081c856895908da094408f8964840f18fc749907d04a242b48f590cd0006423c014846d0222309c18940278d764352001c24d1d26009c8608003062a41a2001c2570006009c86093892172093474985312e3a197c297901102c2414ca2f907d0472081a298c02721820934749852984d2090212bc24d1d264e5c01390c0849b000c01390c127120934829945f217241f49f5871f21a10936001802721824e2485c853102c241a4001802721824e2485c9271031e41f2120c16120a5080e80889eb1ef9009e00193eb21a21c7400193eb21a2009c829946909de0932013d07d0406000c9f590d10c22011c120825702c241a412f8e93004e14a42779505218e212414787a324b620ec41686850bd619aa294c24104be3a4c00190b90a5214c60c290108a53076c02381252a6a01c41a58179003e170c29884e9248a14a2298c04719a649e212bc241041e097c2988e9284830904749816120d2095c298c4670625095e0b0906903b6080c00193eb21a2011c12b84ef0876541457185f30bea15942cf86d90dba2b9c4148aca84af000c9f590d1049b1c6c85c424180061f94107c16120d1080e001822f040641f41079053049e08dc74987e520d1083e31a8d0e840708bc12b824d04823a4c8298d0920d1071e92290688007080c829853100063df40318049011a083c86085310bca4c6c868820320a60994691409b81ea071c04d45e5841e430429890b90406414c390841d0bc91c864da90c08bcb1c6c868453180063df410790c11f9e3a4c01285310e42427c2f28479215917968348e9321820cac2f2865921991c86749853120d2083c86082551f9e009423390ad23a63454866860f0e42431a2f2c64100a60ab442d8e2d0c1e1792298c20f21823f3c0128531218e1d9484f8835022242b23b2c0032b623df2298c531219a1c8635b90d48a63083c860820320a63f3c8568255004a11e40888c2702fa427c808818928d641f2101c0031efa083c7e7803102c241a4860820324b620b4ad8909f067b0cf4856420384921d92001c00320a6083c8608fcf0062080a115c849051e4952101c16120d208ac79682030627491484f422b849218540808093051a02a2101c2490926431c424879f2526209a001c20f21823f3c00180251d26080c0688312800703440018e9304560c4e12d87db093e0472115c0031d26083c8608203a0d2326c3d787e71312083c8608635009214c4101907d18461134390420380d20994228820104065a1c0a0833106265362001c20f21823f3c0828255031205f483e9011000641a464d87af0ed61e84856400386960964a358071044a08ac84f82a90c72196c2338003094e43324dacd1f2171262684f882799c242b2107cfcf041e427c9cb8e9324ae01cc694420fa15a189c4c4864f041e0c5483481611bca414a107cfcf104e3df408484a31312193c749802508c2303c834820f04c24d4a4c4c8271efa042425189890c4e26d41319358936b3df425181091d26047c23089b493133df486682af20d20afc0b0898920a6047c08e8269093d209e7e7882700d6018c808817d1d25209e4139053187e09a4133820f1d2530fe41390530092351c6749257213e50b4b0193e7215a0f9c83490cd187e1a8c13d840b0d3e536496d9432987f0ab42508b5f08c20234749482782c241a418a8e932b860984107d07d031e062485c93891f9d05860b0909f041e3a4c9cb90c1187e3df4a4490cd055a209c07e8115251e3cb2413c827211e083c7498161213e335e01e8d26987f083c7498161213e209c8479397218242b411882ab1936517408487ad1e5a1edc24982dd051e431a413d0ad19ae3df40b0909f104e5224866482799ae3df41078e930462191c61f8e171e5a00dc08a93bf104e430261fc161213e083c749806908d630fa66bc20f1d26058484f8069215a335c61fd2572181292e9e490cc841f30fc860820f211e058484f8d3d020a292a61fc20f211e188401384731a85083e0298161213e08c410790c1187e4c8464d90cd29123df261fc0270f56496c3b2cc3f109217967968493218d083e0138053046234c46a28f7d0556013c3b3876524b603e4424820f218e1794249943f1e5935160b09453213d34f6a298f7c9a6334c485c8477215934c60b0909f0c4e194c9a1926d1f9e34a60be9010949708c43108a4b2159084623690ac82c305841088e9308c242b2108c1610422423c1aec455215908460b08d310c9a0184118803d215a117485c931b271243447e787090f3e03e41ae82111efa018c046826b2531308e808907d02fe3f3a0b0c16118463a4a0b0d0ad004e34c411891d3022243340b0876724b634a2698d0c10c2a34c469e8e93004e350e68a90ac9a7b34c4611cc23215934c6860845f215934b607c935d19363df2611c64d04623e3c7be8d2d218218546718c2310564d747964d2d8462474c86686b921a934a642486b5218d209e9cb928b213e4c2c808823120fa209c3d58cada44a32b2693c0690111348e38e907c8e431c8485c4d1f8e4241f268dc3f12d81346631286230e790d4e0e681cb0ae20d4a689c31b286d342e006800902f1342601d9448984709246114cffab0a1fc45bc4cf9854233dea0b849899eb0ddc3aa4181879e) (q (ReplayFast.packedGroup 6 0x102c48084b31556003c0ee801500361d3c0b98d4d0fc105ce48285fb0c121bc40b9919c8153080c440401d8102021c555801d120602a4101887a815307740ec81e90c0202a200ec081010e0074078caab0c0221f448482c911b9007645a80871556020443e828703b6003c0ee801503b2006c00e9579000a022413683910fc2102c0c9401d916a021c55585a3010217042ef887d050e4d5c0ed800f03ba005400e81d901e21ae4044856104da32741c8840918a6064e437890881e322d40ed800f002a07640448270815322bc48140818102016e6558087116a02a464e8aab054a08442d7819300b6588c1c8887307e2101c34d92270e8e2424aa28d1b0daa04c4078405b916a021caa2813115560a9410892131956076c007801504d6022402d811503be1aec35a8c8f1efe41ac86782bf0daa0164832864701e24aca0efc05b193a551409883f10b5e32ac55581db1a36489c36a84f10d720afc07888e511fe234c481837d0aaa44220c9c0a9193a55140988aab054a08441f888730b5e32ac0ed81d904da0e44203869b1a36489c36a8747032502a60ed801d03b258dc054826d04e2380c35d929e81530074b1b954507e2003c00a81df03b202a419193eb19e602220c9c90901e3083c45b88d9079a0e0c47340a98d36380a040c8b5010e2aac0548c9d126a02041c4890911f222c449240a9916a021c55585fb0c121bc40548935049603c20b9c6db11c903c655581d921a6414443e828d051e0a1c1ed8f2b218a1ccc11986bb10ce084406196230fa629cc43b40a991f2180c30487050002076c00a801d032605cc1c894e6810f32c444a8909116a021c114825703b221f412683eb048202a4a7c869b0dd6319407896e88153076c0ec836118c609bc35d80a8849b0e0c43e83cf03b2103c3e6878d049a23ac2ca869b18ca5bb2126c87d03b2093412dc3cf081e1f343c68135034d095e484808704521d3c0ec905510fa0a3414792c5074e16549464229921208a42d085fb0c121d1c0e394f10d3605542be873d125a1252126c69b18c909060ec905510fa0a3c34d90c8847f1bec000420f859221f2043c20f047e021c1fa88f8810f021c484423f810e08cc108c90918fa24a43008880841f0a1c43e42078b82071a101c2d710f9071e2d092fc82c3437c0b09123046a3bfa0b0c24f046e3aca0a6c3e9118903c62ca8599124102a6007801d2b5e0e240a68c688137230c82a40818bf6003c00a860900361bbc428852c80a70a4c82340518b2646da027c2e50ea100ce205891c804f1b0433a86c2800709cc01d826e8003009c8608003211e000423590ac8003009c8608003211e00047498029188620b43b38003211e00047498029004e43043098255274a013c8668f7d291200cc84f40018006423c01390c10c26014484f8053000220b4019cce321590006001908f000241a40338081271a3f3c0198053004e43043098839244a496c2198ca509a2434404d907d083a0ac4829409b80ce000c84780272182184c6a3927f20a6435401d8633040237dc143865b2cfa4334398873b0d06431a040c00120d2014484f80272182000c847825b20a632b4416833c80a7009c86080530492414a029c00120d2019c01d95de80a300040e3402f85da54fa000c027218208f4000909f215a009c86086410006423c3098ce3105633646968f2c800300bc0008f7c805f000c84780272182184c02c885b1495000601390c10c82000c84786132912433442d80012735009e0139069048200bc02980511d26000c847862900764e5c84f809b1f9e020420e808d0ce24344031864f194a3df481090cc81030144749943d202200bc0298027010241a204dc0511d2650f4808802f00a6009c834945f010341f41ad832f04722b5a017c02f00a7014474980270a5241a2017c02f20a6000c8478629289a0d7484f4051804e41a4001908f00a241f4029845b213e058482986292bb1014e028907d004e41a4029802f20a618a41338a5b28164332029c02720d209043d7876b0f564894013906900a241f4001908f28be099c7e78ca521a257ac6778f2c80a3000c8478029005e414c02980510f5648940c790b90312060c7e79011024a524c868861d0861014e001908f08b611c484f90b926ca060c8084051804e41a411f80530006423c01480510fae1f7c949876d031e020485c818301fa026c8089365213e4b3427e8854813704147be405580d6026c0784051804e41a402890c70d6a296c86640518006423c0148619086100be10780278006423c01782631d2608440288fcf0006423c017825d20a618841318e9304c241f411781db004e427c02a8cb91e5a02a465687668153000c8478029009e060c10140278006423c01782631d2600a4130907d04ba414c054876724b6181c01390c68153000c847802f04c63a4c014822f009e34f2028c02f04c63a4c130818920f900be0178e9300a23f3c0c4817d20fa49c4808402f9a8e336c8298207005e3df479690ad0206000c84780930c420a3408e80a9048a4c2c83e402f840e3cb46a38cdb20a6019c8f590cd215a0a34001908f021e00bc1264207806e019c8568207049b495c84f420780ce13746a38cdb20a601447e7865520fa081c98a90d0840f000c8478455048a0ef2028c20700a21f947494051a15a000c847820728be) (ReplayFast.packedGroup 6 0x164c2f785ed0bd21b6c42983770faa151437e886310ca20443ad87c910621c9c2e882d9096a19aa3ebc427084a066c2db91fe8f3b16d448c47898b6a247a3b9c4cb02ce04f4a01471daa8e220a341c5190a42073a2aec5b70ab90d4e1a9863b81ce038c00f455d8336109421387290b2647fa298c40b0482072a20cc3a1081216a40e591c702ca15f418985310ef50e86073957285630ac444b439b884e10942e683a110320e741cd87f8856310640ae86750b661a0c27e82b11216157449388ab02be055c49b88fb0c7650122aec421084e1094394859307a247fc1d0855d1a4a34cc0bf84ef197918ee1f89545046601bc38e45098b2624543ea44a987e21a6c16b82d1119e237c06691fa88471a949e784f328610e8621384250eaa0e841d191fe85630f8c0ae8157056206d42d4870b11450ac60ab815d084654ac158442387c6051401f88a3036e101404342b18262055c0ae83e3081a057c2d982b1280e228c435889f0b523274971921f113a02dc00f84230b9a164c3eb88a68847109c2118819103a20043c285090c761be444c838b2aad0ac6211842501a21dcc1588879122e12cc25485d08ee7055c009806f00da1c740a88cc111ed1c762108423210213bc84a450b89e6421220cc675112e1c7421184270b66142c402881d0b9a17442c987730832241ca95879c88331f5c2d98423084e142c405878912165514098819106c21d2420c47d7a8f222823cec87f0966246a3b9c6750b66108c213850b100a20742e68593126e19d42d98423084e142c402881d0ba2225c405878907e20e0c0c88195026204446d688828e3b108c21385b30a16202c3ce819b03820e8c3b985930e3a51e449b477b83b24dc23bbc0e70fad0ef61f1840507791d9612987d88abb064c2ae8d328e17101404394088d07225c385893703261a0c49944a98fde12a2341c5b311aa206c3fd86828677082419d470b8842109c2d783f10cea16cc2c8877b0ff64a5a33ac1931265135e3fd84e08327135c3a685e10a6a135c0c9859f0bbe16c42e088ab033651e433a89368327064c4858765124e225c21087e30e1624dc3a5829b104213c427688f1026a3f02385c59d0eee24ac394859b0e162f8c45547e38e9a17823b2c7e3124e1d342f08c9d0b4650240d287770842108c278904309de1d94478893702ba1b6c8198e7122ad1f8e3bb892a8fc301e49a547db8e9a21a23bbc59f09ae1dd62df8ae48d07108421386828e77121406f454d95d6166c80144d79216064e3bb87751256064c2e0873b1155064e489892b0a86064c44b81990b3e177c3a389370e5215342cd84d7115610240e781570ee616e448f4773884e108c3b947778b3e064c2df88970bb64c2429a87768eeb1dd4495419392261f6c2a689270f22233c984892b0e7622ac0c982d71105064e2e088c51a0e0ea40e881450326073a3efcd07018655523edc7db0e8e24da3edcdd9126d15362a686848faf038c0ec8d068e67217c3c68aeb111e473a256c8070959135e49384d7125617743a38733126d1f162cf92de8f4f108421394d50dbe4a9232dc9270a9a244a094c48d0251135e2dd865b09ae5b7a3d0c1390f0d1deea9181b482771b7409d4777924e10842138599026e278c6fa477591f608fe383823e8ee71794401850a8edb53cc6ed47658eca22aa3b5c74d2c351d9e2e085a30bbd1d961d388968e7716ecb6f85470f32201432d473387ba1d3448583f925ce0e0c49388c90e421b54593472187a2565a38ec1c107f2242a38dccdf11f51c2e0cd8427084a16ec2a387c51006196a367c3832ced1a5e1c190d88d0b108421386d90b2e4a9448746758b2e19d2341c6d90b2e136a33ac421084e109439486d9297e203232dc42708460574285463f8b86538a31dc07b06f2065a309c3df25951386270856909c50a6619b82988c233204436460b8482074a304c6d50e4d181e173838925fe4ff400f460385ce542419483892901180613d83ab05da0a7c8fd8041003d17ee1c288328bd70ddc479432585ce0c9219cccc728b20ce22f2c425084e1f1227ac54b29aa13d4432856d0f921c922e4c3ed018247ea2a2c3d11b0a4d7a298c313202a027a296c5c10a53094c0e740a9806a02a2293c40707165522094c19d0252163227fc69f243513de11d824721c51376685845089a7140c27f9026889f03ac15f443580c21fa49674433a04e40bc27f902a8417082c09a8139143d082e5008137171501661558059041510c608a9498801f003c4f543bf801e30420ffc00f03fd0ef60078bde874f003c5b1435d801e4c4a19ec00f24790c4e0078ac885d3003c17442b1801e1b3a153c00f2c210a96007885884db003c4144263801e1e9a12bc00f0ef5094e0078776849b003c3b9424b801e1c2a120c00f0d2d08ce007863a8453003c3054211801e1512107c00f0a4d080e00789ec83d3003c27b41df801e134a0eec00f089d076e007843483b3003c1df40b1801e02c20c9c00f054d05ce007884c81e3003c12940df801e037a00fc00f003d02a63f186212851017602e9346810f15c40e7400f801e08bc30185fb03b607643389290810316acb0c405b848e3ada00ec23b1d4d006e3ba823b048e3e02007c087010203c400740158b26154c2da84af0b91003e043808100b6007455585c710fa02a443b82cb11a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21ae203952e90b70db4648476f8ede4da242cc71d244121563c691be90a71014a41484d87b60e9241dc373205d20b609a83d510ad209e1e78c5a8d2f301c34b867b101f271416b8b3c901b01f425881128d2f271433d880d07a220b440788270d2d20b63c88a2f10522152415c72d24cd209e55191c11b4a2fd2407c3f915451dbe41d876e901b203433d4193832631623abc1930ead1dbe0c9880e8be3064c2f8471b87da179233dc76f17a219d433d81790e9a271451794e50e36209c3c591c1105a368c42a48279abe2cf238dca8914a22a44429807d1bfe12c41ef867f1dea57bc361826b0e3519ee33a8a2f02f21d344e2867b01ee2a8c413884d1f521e5c3c68d5f165212c4597467b82f21d344e283e10d3e1afc361864f01ee1acc2fa867b0ce20a7c20b81ef04d205dc429882710552156a558b9890a752ac535485188060f8413d9361240521365b8927517e920c61ef94bc905b2eecac38bf490573d9472f807d14e920a6205819f0d3e0f9c13d81fb2866375c7c380cb041e43c4629476f8cea27143b78bd1064a03dc3a68aa31efe209e06980d516cd138621784e08edf1dbc33a481187d217923b7c3a717a11a3e2cd8cc68ceb3014603868f0ede19d44e282d7138a203416c8b3d0816164c0cf83ed04f6204440d882510be1f4cb1e8cd50cfe47ec7c38af31776031c1e38a3f05da0902406c80d138919d633a8bd08ff3033498b468f980e19d44e287f9145e20845fa805110361e34904958507ce2e62114c3e7045207bc3478d34904320345e84811a36e2fd2406c2d116e11fe63fc8a2e8ceb19d4602480babc20002403c6f3216d1f1e07782328ceb271433a8c070ede1f1c40385930aae174440d885f0faa2e6464e855f21451f1e4e28405033e28bc403880b101a0f843e3480d97ea55b4a558b1090170f7c3fc827b2b7a32cc14f88f505391fe65fa956d167913e62b184f88ceb301c3b789c50ff2155c3c88675100f12cc5fa46758b26174433a881b298e2e6233ac405237a19d23fcc59316e228bc3fc94ab17320f7440d878d10be357c4868737167a028433f9323059e2bca401c5b517e91fe60288bf48f131654516476f938a1dbc3c48bcf153e088c5cb83f92dfe1f2c8e08da517e11f5e1b58dcc8f13301c2c989c515461e24b928bf48f131dbc5e84101a86a040408796728edf30144e2876f15461e2460347c7a4124d323e0d20910351dbe4e28aa3180e2dc43b788888f1316dc3c48af300f61f045dd815b24ee0dbc3cc87850aae06523e0c5931126206c42f87d5100a2e623c4c5930aae5c2c4498bbb10360e2c42f87d52b7a2e623b7d1c11032224a38fc5931c32224a38dca5105aa290a342c5570b26157233ac67516060b54561467585960b3c559466b8aa21b64a5694c28cb754ec1128071280d17962d19025036a00fc2b7c4090a5a025493d454d8422180226dc4010716520a215c5af1b85109e3e09276884b0f9c0f782e711f910862af90ba82f3167c5f1412b825605e220fc3830ea90e96a6288090e4905e6038817880571e3401543a3a3821f2c40c885d081e224438f88d082470db43aa402b83260f742cd8aeb0356048c015876e873b3eccad5439b84f630ba192c74d0e190ac62d282e908724fd20c9c6750f12064c32d83a31216249c3428937100623c415886750b2a1084213872508560e6c40d813106c20db43fd88fb064a136a0c9c6750aae109449584c30326170c20f839d0749109620f82b10746242c33a85950a7e0e0c1cd441f8f1219d21d2c9370cea1e2439482b10cea16540cc8427084a47fc29a82b107ba1ca433a85950332109c21287f90a9a1e2c42e8131121a473c39b80a10daa19fc9be4193832622aa1d1c6750aae19d41588595084e10941d189370e5206643c491fe8747201c15886750746249c09b878908550e8e0c988ab0cea0e8c2e184c30f120e762d381931156067c39582b10cea16540cc8427084a17348ff8c8510360e74478878d035256bc3758131091e13ea1d1c2b10cea16540cc8427084a19ac49585cd23fe321440c881b07460e741d288f10f7e1e340d486eb198a04c438d4193832619d42db82b10b2a06642138425126e1ca41ee854d0ade1f1c2f287d702621e4c432881b0a6a06ac8e7873701421b5420f867f26fa249a0c9c6750b6e0ac42ca8193100e1f5c2e683a3073a206440d956123821e340d48131198e49dc0bf88f111f60e6c3758cdf1215201e2ab86748327196c33a82b10b2a064c3eb85651a6d0c9636a83248cd719ac33a4805870e56f22a6c2b10332109c212854c90070ac4213813a8fdf18ec8e347e9899238323f2c13506fa47923ecd4f3296117b61fc96768563064c1588932835f10142e185ed1815003e0d781450bde003c119806f0c7d1e9e2e181e903a51e7665196fe8e3b02dc064801e8dfb18943118d1a8563155c158466b8b661e722f7c5c3098616a40ce81cd238e25dc0f483b9275117a62e1863b039a17a44bb455d9c321732215c421084e164421588d48a1713c428544a99c621742158c8970562157449b9479121612a438e45ed801e073a2f4c0af03d1157649586750aba22ac2e185930bda220c2f4890b077a101449394a90f4e093447845e98d0a17a44938c9d11e117b62e1911d11be54ac4858685124e597416488ce8bd3) (ReplayFast.packedGroup 6 0x434f8495263622ac94e90a4927f040493e9691006e02240098069251609949858005098610441c583e10a661a7c3c8932d053e4b5c97683c12c1524de47f85c70ac901561dd805491ff23fc0808791082224d4261874908220e34b48869f0b4a5884044801300ca01a496b92370a5d23fe3c88101071a155c47f4935aad203dc2e194a91e6a31aa499c595125b1644515492b89664ada307c92b01a6183a495ca9701ae2992494c019001a583c3d3491fa16208f482f48fdac3a0402045c27b1ab6022c01d944691ef068492948af9d5a08f47754871a4b60792317c2a30c5e0a72390c005078d183e06a8b6a8b9f11ec2378ec88203040447b85ce820304044d945cf820226cc08085c71786244c124c4b3178d07e64578ade82471c943f88c6e8203173c3c88101024607e46a58d4d23ba20a4b7085570491179e1f391e083f3048c08085cf07ce1e442e393490e9e5af445981f910fe5b842d589f106ba26dc12441e78ae635a2091c72110e21c840f385350f220404b8085cf02465b842f385cd104a1f4c3078383071241fa091c1e70a6a1e4408081228e43171c3a785cf2d7a15940f3460f8c1e0e04944460facf6565c39088fc8bcf5b84124d701123d079e3c881012e02173c17a82870b8e24a434f874f0e625af49e789b70daa42cc2f3883f0eb224acb7085cd103a1d6c1c1872720e6183c18d90490492079a495c5cf020224a42e3874f2d7a26dc3c88123aaf25bd4091491f923e1732494c5572175048eb80894b137e269c1e785b50245247e41287d3123d249e1f3898c923f252c9dd89a68203040447bc5c70b9e5af43a788ab215d228e2e3874e8203173c1f388f70b2a0404451891f04f61a7ca19829f014207bc51a878d103646dc16c8a40924b0fd453c491f914623dc2ca8101079e173c1f3891f05a2297c9c982d914ae28dc173838903de330c19086d5026246d43c7878d0ffa206c67e856d0e49247e47b85950fa21f248db891e9147173c41488f7079e165449291b7104a1f4c168881b0f1a28d405085cf07ce1a7c99188a3279e0b6415182a1076a09f40fc831b27261e9c07a8aad1571228e2ca91b705a2206c42f88a2924b173c414891f85a22daa47bc791114e23dc51585912e4a277a47bc5cf0f2220a447b49138aca428a47bc2d113f923a62d5826c914f1e44512489587ea22fa2e7c791112a5c0445389a9132e25044d583d5095e16d42e78819103647043c6885f03560284aa089b107de23a44ab888f11ed229e44a88a7137e241e25789ba91eb250c2578944914f1e4444a9701114e16dc1fc85cf104a1f4cb7f97010b6e173c41287d32ce603441fc81bb133224fc4cd8553120e0f3c06d875511ea260c1c0827b147e2582453c89511d2256a44ac7911226225425984b517822a1c48d8a1c912b1e4444a891f0b6e229c1f78a1b0b2a173c40c881b23821e34444892507aa06ac050888f16b9249644a8b88914f16dc49285950b9e206c42f88a6924b27fc50c88091421247e44a8913150922563c8891f07f2246c49285d11a02209444a8a02924b246c1fc8553143a28046d291c32dfd247e3c88913123e0fbc4ef8595079e24842e8881b104a1e343e981ab0142223c538960907ee2992490c5531519247e3c88913123e24842e8881b0f1a46d409a8a709243165449091b71036217c492855323e62a2a492c55314cd24862a98a86923f27744e789d51013550440480509237165408049198b26165450c49178b2a28ca48ac43901961262489c8ab11d1242e16c82d1158d242636d8b9491d355e4474403384f600ca483d6ff277624fa44ec5c70aca2272482c3d1079e28ca481c0cb2c4233e2480d093214a11642339083007a3a1a47fc14f1f8a428c25a820a91fb0f3c4a448fb91f623f422c8cfa91fb425c2398e8491f7420484384671d0523e60d0955e913b053c4db82df1f8902e644e80b9003d0b7e16f8947026a267247bc98524ea26aa47ac9a3132a2554479c3f92dfd23c61c1966491d70fb40da47958b6e1e52474c8d9072241c246cc38306e62362473c17102d2007a472ca5f121e298a46fc39120fd23760f791b891b30df45bb48d3a5f62e1c36c8b80919f0dcc56a48c98b6a26fa461c5c70e9e159485d44f59386268409c89c9138613d44d048bb85ce0d7a44ec89d003d22de2c98591138122d638086ff175922be16c82cf16b9137e36c84de915712d42598bda914f2e24aa08bd691472dbc4878b748c17102c30548a186d60dd45be489f827213d244ec33127c922662ba809e912f4914a4486a2912b1f4cb7f40c7816a031a447c69d23f5220e1ba854b0ea922061da94a9066121fe2e1840b238e073c0b3824086c70d8c36f85448aef170c20281cf02ce52a40cf949f06623cd490f86170aee0c2243ec36711d1016e02d90e490f7004c004815090f305f47ef48778aae3012439c69728f21cf2407c55721451cf634b880f10e61684a6d869b0e8e376439e89c50bc2177c2be9283092a5b5c98d92db2d2121ce34b8207101d21be11088ba9043055c10a835e825704ac15d480f980a20844078bd090431a5c34d8bd1138a0fbc3c8882123f621bc349d3cf116618cc1f7869b23f6010413d819f1052102ca1b891d18c21b34107869301bd21be0508a2f286a2a8a063c0c7003d21b61e783cb1409)) (q (ReplayFast.packedGroup 6 0xd7639591dd06ba15e44f8405980b220ac34c8211041e507a02cc27b08120fb40ce91fb053e3e1c05a8059078e0aec077860093ff158c85d436f82be0dba4f6c23f141d27ae11f8bb493ab10248e381cb0ae227524f1cb8f12522fba4eac3a1083205941898861022e00e40d949cfab064bacaa249b782be057453c48038b66200a307c3ff184906061e785950b6e0fe40c085cd0eaa183cab0436f80f60dbc0ca489b9136206a4b9c3cd079625ca4dad3b3178926c635b826c935716d45e349a9871a57ba4d1c6b12b39267620392ca8433088410c83929337065c03c811a933313d4529469581ca03a400f46098c12346a317c21527ba28fa2e4c01700b1032e395819d07e2101c17383c705024af42d78221043e09b40ed80cb04ae1a54301457f879a2d020c6c407033a0fb413d80c10b9220ac317857e83030f3c0c681812b2e1e2c0c38b24831b46d41e78181031a565a4cbc395147641fa4cac3970bf641fa4c6d4a514151f56a5687d493132a9c54e8a7110fa29e24c1c5b5166525de3c6930c92c3595494849598aaa2d924abd70b177d244e2e3891292ab0df46fd4945826e2dba307c17f20310a76307829c84b70dd412d41818b2a06022e5c5b30b951f961ea87e4927f14dc5bf467b8e6219ea21ac64d086924d620685fa8c271004309452d881214b2494c53b255124961fc8924911f0fbc44748ff804a21ca218c063086123f613d8a3e89b3187426c45cb8b22172a44ec3f9186d064e323819291333e1c6ce487988de2b621aec3e706b921561fb83f914c913d62c984f4906b155c1c183f90aef164c1e8875489eb0f441de44b7879e0ef220fc7f10e490ef62ab841e86a716541e78754868716d454b43318aae0e0cb81414383d2073a080c5a90b8617bc05d8976815f170c3b98101017602bc31d81e9039904062e1877302860d4c0f4863b0201050e1f4814303610c66b668299ad9e2d72080d1c7076a22644bb40cb84ae0cd205cc205008a010419a408bad2251fc93e405584de09cc01d8088804b040402a802529c9016613d80b8804b040402a827b00b20f842e388cd0d3e3e1c14f8025240652941c59417126222741a1858b294d009608080550d3e3e1c27f80cb080609ec1548059081a009404595bd10520e346ce95cd25b6496462484b71a3a34ac35c804d27b61934959408b8202016402a88cd0e920a62012c3e104f61a7c14f8f8709fe032c20192e513ca1ae40458ced26ee480c1c98d9d0632001c69d8c171a5632fc0128834853b264c4ad80db137d07ce0f986b280ab040402a8dc500b20ef414e94a50aae27242c984f4853b0ef414e8100865f217c197429d880a24a42e1819f07c2302ca5484151e6a55a4198829c877b040402a8dc500b20ef44ad854d93921c7c4d044f592b610aeb8589a6877b016408080551b8a170c1de829993922684a55894a80ab015408083e12c3602441da842b1b5e0a6434e854d05450a6602c810100aa586c2008405053110ae080805909ea10ac44e44f580b213d202ac05902021d2442a8055294a0a6645b829912b5015642a887902021d2402c83e1033e170c2028c0b2af2073ca5484152a7615dcb4f88fd0d763e1c02a8d9c91fb24fc9ed487982021d241f08855071a07bc8de94a5076a5b2414f967d0d76490a42ac05902021d2427a45e3a0be08ec744432fa9d6215214cc9a7136e5c2a12cc64b05310166080805929ca0cba063cc6104f6096410b925f1a6a031cb148210865f01642f1832f215d214677a903902fa3fd239fc8792061178e34f873f01ee04041f080590122178c14f82652c551cfe02c88fc8a9b1a7439f95eb2371111e47f852e867f19bc06f42ef8c9a111a16dc70f233907ce13f8e3c8173087c177821d078d022e13d81f3042e083cb1480b880b3040402c840304f60f842e3869f24363e1c14f82db240655e4a52838b2b9a5814a0b833f12620ae4045834327b60abc69742db8202016434f921b019609ec1f0829f0806480c43f833f25b6356c16d96c719650b6eaed854d096634bc16d454d928a2a5a19fc9e519da5a4219ed2e513ca0cfc42842f3844224d216dd203080609ec15483e1081a0a1c1c9822f12aa59249588c51078e1534179800112ae09649b386b7067a403482e804d05b60cdc99b495784f6497c69a86b72b99255613d83e125ca279435b8259053d25165fc8bb50aae250e2c9970a90a3100c13d83e1078e1adc7c3454d80d649021a1d20304f60f841a1885119920d14abf948926cd0bbe17782210a99250636e8a9a8473417c11c9072853b32cc14e493fac8e4a4249bc183206d24c62b8932892571a9449893ce91033a1c11d905c8f531324247405982020f8402c80f72c1e55a42e184050d3e3cd444082a2892b34045b543338bee483a02cc059011e5a42197c4b3096a0abc1678b5e855f12cc25a8ae0845b17dc2f99670820b3e540828ebc80b324fc080849507c2105420280f7045e0a1c49b88ab080210348388f71201a016482e9231257208b449590a900020abc1998b4a80b30aac19787a900b124fe080849507c2105420284012b8e24de080849507c21054202877f81ee5a42089c5d10efe044a49ac70106b523fe26487048a37132428d402f82d200ba28dc6ff1299125608088ff126e104449a9691261624fc2b8857d0a36) (q (ReplayFast.packedGroup 6 0x551c34d95af130624ac1fb89f514560f344d8c5910779260e48e95af07ee25e61e78595155e0ef42da8bee923b10342e3874f123a25161f3827f8d3e5c9ca6c86c304fe4cf248ec14d123a24ac1fb85e8925716d4512491d821a0fdc2ca82c913060ef245ec013273905060b28140911b0b244fa44b78c76046ca2b81d2876b0f9c34f94d9017a0ed413e8142819b12dc5a284b7019a264a356cfb314e5033625b86ad2d96033447f96bd13fa1f8629f8c5d10361e344a291b48d5b12dcb6588ff0b661ab44fe8b7507a20e946b18b6e8d5b14fc1f38c5d103620943e982d927762dd45638b5103de287a25bc4b705a2268225bc2d1096e1ab23dfd333146912de34c83f7019a0094206873d0b665c0425b894a819b1a74066922b264624aa3b7c3cd13e91d1601b92f68e770fac37bc6eb29f11ab616886ad0dee009434b85b307ee13d406682cd0d3e4c8c4b646f78dee0fdc16489790e0b16d427a46f7acd20fdc4de85b5077a327445b46ad85a227241fb869911fe16cc1e8970107791a6620696a48d131d3c8a846879672357c515462f89f62fe425983308bd313d451945cf8b8e155c4ff45a794662d04aba89c88b0712cc580457f865e206a27dc3d10afd0c860f783e70642330c09886d50b95108e34f93ac883319cc3b7436b8b660fd41e8859306d61a62161c55518510366062869f19ee222a02bc0c3023900ae06c8057005504063bb81008487126493284370e7508d611a8ea32206090c870424f86760b0a11bc3ab0d5908d611a8237049e3ad211ad125046a3c0219dc33b0b9e2a7a19dc46908ea11dc76643239dd65a242318ed885875bcc77440bfa8f216ac05f93cf0d4a031420c88a505420eec1da827d084656bc99180bd06360c7c34492830936160c191833b04a60b0a211c0bf114a09f41da83bb018a1a9415084190b564f3ca1892830936240c2c19469084613b419d832304a639c45254419817e0a561f786a5279e222ca6c83bb076a50c402484191a26505c14a946888330fbca6c827d018a1a948fd8121023a020c07d433b833e2474191827d03d10b0e1618bbc864704bc31d81d2817b02f46d042c38e0e57842af87712299075e0eb8354852b0fbc37595af064619fc003829482ab00240a540bf967e02fc34d95af28f230045ea838302aa585c45e95471461055605f83eb0d3656bc60094f90daa0554aa395791462301498681370b3251920aad479017e0fac5ea83cd0d360e0cad78c0102aa596c45e8a3105860cea179c3eb29f21b8c374869b041e0bcc33e88e8867716bc0ce80bf2cb60b9c1f58aa516e60e0c72a840701964af42078c050f96470463981c10386055c068835f057e1c044d842c385520f345528383067503c607894f885132a1c924413ba27645142308ec2825323e417440bfa8f22cfc5ce8bd5017e04a409d839106ea2ef456a80eb146204d40cc840b07ea0f4c14494df02ae1efc207428985ca1c1caf08c051b7232ec3c183d30f720a243a840bf825204ecae283910dee04ec09484192b8a0e4456a85e90b4e130c34d907705220a3c78f9041017e321c9808205058624c427d8ccf0bee17cc91f8705152214ca2f4c14f144e3efa094cb3f173a04ec05c95c5072204a41e9862f17a910665dc8418825316bc39592132b064104405828f0b8617a40949076827731ec09d444f85a60b24562413b889e04ec1cb8689167e2bdc5ce888d1461113e09d80b9072e1a2457b8b3f241a2e72131c0eb0742308451f81650502007c042811e82772f54aa38ad9042a2e74518868701d6113c4d18a3f290e1abc1d68c05027630042d3826301e21adc3a24687aa8e1a1cb268b9d1462596c5f48559026a096c3f0878695c701e40904ae185d22b2a40ac4090742072c40a811c8ec704d40c8876314812b6697c8bd495af321c24c4117a602504408b4a4b8e0e2ef45fb8c0517d2578461847638ec61e0240ac16505d1109e93b84272e421e5c38887b90fc91efe3e587cd0f9e1efc3dc878510291f5e1fa87d6902b1f9440a87111495223609a81e3111a3efa405c70710162ef256ac2c916e52b2e24c849b0872121c00f488da94241023e1c38311191a8635088e88c5f585c5528bbd18e61f5a286c4070c5d0dc69b7835e81730fc42d7952d01710cee56595030f95058e37d837102c614343e1833a9597565c20783f714c104ee25f85390275137e25f84de86f70deca9341438b86050a564c38b25752ac61ee8ab095735924b8c41df8dc6077a544ca8908952ace32a82be86270fa46a0813d062606da555c23f10e52a7e8af919108e23baa548d249065659aa545c5bf24692a264b88a878cb2491415f404f87ae013a20cc177083129065208cc68ec715a43b14a6794ce15a4b854a738b2658f2535c1771f6d299e1fe86fb0e85182633286bb0c11295e3a4901c9487290c3c54a4b86ea37ea521c80123c5290609a9550883323641c8900681770e8420c80e304661dec0ec83ab01760c4c12994f694771b7c9e9405988120fb40cf827b00b128de1c494c8943f0b9c5084a1d87ee5bfa50cc07b2929284642f878d1bf9280e1be8b829403228430095fb05ae2c624f8c8552dfd1a662a087548c030f341e58b1484af0b9c1c481ef064254a4661421b81820e240f791ed256a09f412b80830436542a2bcc48323fd) (ReplayFast.packedGroup 6 0x209455d91c10fa616dc34383f903862304346c3cd0706103a343cb5516b6598c1d2465b8aae1cec32d458385ae160a33ac98509662d4a32dc5c70aca184607b829d1ee50ed660c909482670f8420b40bd85ce0e1c63b8b748147028c09980bd168a58345ba94a50dee0534a528405237a196c1ef841b082a067c2e385c318160ed40e794a901c6059c0f482e902424e3401d803d000a155c24c868d0d760a141e3830b27e6159430889e125ce2b02099c0a3017a2d14a3c8b750b26171ca3c86870cea04ccb7e881b0ea21a7c4fe96db070e1bda3a8c5410b661cfe4fe89932ade2c22099c24d02661bda343c3df035e00944fe8993161255b45b540bd814602f45ae45898522044a09fc5ff2bf1028e2c48687080a028c09f83e1082a1b5e06c888b04ca53f209fc6872c1a028c2e386d7027e282c5cc85b3173e2de4091881b05322e5209fc5890d0e101405185c31816073ca5480e302ce07a41748121010a04fa36bc5892a561a1a09fcb15058e2b4a08cc0bb0eee04fc0e5945702311a9602381428d0f028c05e8b888be31ec42f84589814602f42c489a10f2223fc34f8b89141651e42ca8b79173e206c40f92e707ba1e3442f87ed172a06ac0d491cf014204c436a849d171e2e34217843f2ccd162605185890b97268458a8a0b2ada2e3a2c4c0a3134202f40518b8907c606bc4398541244216b440b80b7281216242e3856328962e320c4c73f0312060c7dc45898eca40fca034579887e45c2260c26f0006593a25bce7b1d8a05fc7354321a8e61e0a14cc5a50f1a217c575890d239e56ac09880a10daa19fc27c849a841307dc4a74199927625ec973897e814b1bec4d340a3817a028c05283210532155c20291bd13d20f7c2e394791466529420a8a0f0cb6082425b819911160ed4515831b0abe1b6488f44b7858e27d2220c4af14410c86a958299829a286a052c0a3017a0a64a3c80a4861f1bec5da4299814a286c39d8bcd13660faca7c869b178e12cc1678adf0532363c187832111fd09e62c98591193a2f2a052c0a5143626cc1678adf08460a62099c405070e2ab4ab940a5814a04cc012869f0f221a5c4a585410966035c16789e92646028413c8112826716d41ef84b7035e110409944b78b6a101434b8441026616b4a048131096e46f416582c712dd12de4c08b41167212cc36c85ca888332744a5832f859627d213cc07d144104ce09989f4814b229c1ef80a5144a06be2d69409035e06da099ca33109a28aa052c6970b6602945fc8bef109a2cca052cc9d1449028e05180bd014a04cc2da85952c1a1cec5e185cd10361e343fd8bcd261a2c8c9e786a50daa50c421794b08267029405180bd02650666a528405237a031434f83b5122a4a0c45e84b68267171c099874f0b6a16545eb855707ba173440d878d10be1cdc4a28fb3164504ce20291bd07be16d42ca94a50836105432d83610266155c2e6881d0f0a066413c85c3039e52a40ab8167032a0ba457142798b8e157c82f891f055a1ae485a419995f24b9c578413387be101420a94a5237a067c2d281330b860ed460581cf2952038c0b381e915c20ba421c81490d1a125c9168dab0b124a1a099c5950e0e00040cc8c070aae04cc94b41998b2a2de440d81330df62efa099c85f0f1a0f744868737014219fc24c9283024210e4a54808c814b02f405185c7178e1014a5291bd0aae2ed432d8aed0412417c1638b33076a158a051c0bd065e028c05294791365029605182cb0b2a46dc40d87fb07d651e4a7c873b16461b545e6896711fd028e05189c9136616d409189c307ba16542ab85cd1032206c400878d10be243457587370e6a0284098867f0daa127466f89bb134e0fec05288ff087e37c2052c3df07ba1ca40cc898104f21d441718c7714220e3464940a38b2a46dc40d82cb0b8e028c47f869f0a8202943a7813317d6035c259807d02260b3c050932315f104ce20288ff0a821a7c0128595033e171c34396db0b4a22642b1827d156215ec6e440a5804a173a051c595236e207c3f6881b10be1e342da8199033e171c5a088cb0e520f74091890d15d61cdc39a85571672028405280a3026204cc33f86d50dae12740028b2b085e599c21f84410cea1d5c2e19261098215e2197c0bd137e2f1ca3c8bf906de1504197436f937e23fc59995750f1a206c1618bda865f0f7c2d98b792ade206c40e8b330f0a0cbc1c3838d176a0dbc576468798ba206c3c681a518de25dc3438bcd071a49724bbc3dd0b2a317440d885f0e6a1b543c68aeb026220743c29713179a270c5788cdf06de2eda25ac6970b665a9c62e956f103625dc4e040cd896a55aa05ec0cd017a2d124bcc2c91629033605e80cd12f22e3c4de9547141526f62da83f709ea2e7a4bcc3cf0b2a0fdc4bc85b5077925e605e8b8e923b15542e647e1818a1a7c4de40bd819a247405e46f78e0e00045a886fb16e102f60a689fd017a25e41f58b710dee1f824bcc0bd079e165420685c70e9e2dd45b896fd10361e3442f81ab14e60a444a28b08817b10342e3897907ce1a7c4a280bd28621d3ca7c96bd239925e65848a3516ea1a6cad795792dea25e251ac5570b2a28d4356c81b0f1a217c3564a358b2a17342da8b6a923b24740664a1f955e2cb24c1c1ef111524764c1891d0d3a5af44ffc0c5137b5adc4454983923a)))) (q (q (ReplayFast.packedGroup 6 0x1dcc7c882412b721e9a03bcb1300ed005e13f8171017a028c2a083df09fa06fc30785930b2a051c20083870746542412b86eb1466358c00b42578b2216542c794091455051e0df8147193a183c2ca865b141d051e30785910cb62eda00bc38705ce0f7c0ce8d97028e3e4472980b721d2005c309901f052e0a142fe93452586339466e86bc837f13f4a3c81bf0b8e327430896fd154e206c14c89de837f1504a3c81bf2dfa206c3fd8aa70b66160c54e83a509be0f6c098922b14a905c613f80bd01461a1c13c81710c1e06042c982c9059a23bc12b8c9d0ea207bc44582d11291095e307856908465a320b8c68704f20fdc2d98171193a1844b7e881b0f1a0b3423e869f09ea291c3df89dc82e31a1c13c83f70a8216cc0df96fd10361e343fd82cd08fa1e4412b8a9b02e2275a12bc3e71bea27744e5836b04ae274223ec68704f20b241fb85b3133109e623e860f04f2246223ec5411506164cb7e881b103e1e3442f87ed0eee1a7c3c48a7f1ac6274c8e7890d15d61b54050813114fa4c8c24e8a7b147a10bc257807f08f91e262d981230f22274a3bbc541149a1ddc64e86ad8d5a274a3bbc3db0b660e9453f468787d653e437587770f121e44343860f030224b2343c77707ee1a1a3c4c3eb29f21bac3bb87890c1e16441648b388f130faca7c86eb0eee0fdc34383eb29f21bac3bb84fd0b8e157c34d85411c060e0c8394777950a183c3a1c591179915a61ff8c4b23822064307893f0b261e24b5443a382620ffc2d984fd0c1e05742b48aff0e860d8437c94552dba3eaa13fc0bd014609fc1d188770eee51e42bf89d928f22a84b7381231532171c2ab8299252d21de13f83a30ffb54ac43945539292251c426893a874702f413f83a30aa654ac3bbd4790aae0ffc2db87fd0b2656b42e6970b01b6206c3bb8bb48ffb245c1ff95ad0f63036c5fc477787be0b9c1c38c7714491d962ca8a248e0b206c3c68bef144a4c34599455384fe028c05e94790e0a27242c985570aa51c16a3c85b7242a470440c87050b261cfe1618bea8d331a64382c5572295154e1ff84d6874709fc05183a32a56154a2c1d6f713bd154e49094790c222a9c2a9873f14a9154e1a185cd1036217c3c683db0e6e107e7d989de874702f4051802514aa0b2c4ad417186a60d840b8427f84fe160c05e80a30e0a1cf420f876507fe16dc3bb83d10f620e8c93a855317b11ec62bf83ff0b6e56b42bb82c901b60d84597817114451dde2bf83ff17e6036cb4b95ac8ecb0ffc2db85c71b9e21dc3b295ad0b9a036c40d885f17da243c5f947658b2616445fd441f8e7a1cec20f4751830227ca34cc5930b22300a13fc7050b0602f405185c70ea21d3c13f86990ec909fe1f3827f11fd1d963d885570ec91a662e3874f07d2327434c827f0eed1ec62c98595059227ca3bbc7b10aae1dda3d8c5930b221e261648b368eef0ffc2db956301b60b2427a8b308ecb0b24ab180db16651d4639d8699083f107c14a89330aae0ffcab180db0592287c4f74699804a155c34c859105a2270a34cd14b0d311c162c180bd0ea21d9405e8c9d0aae24641ff87048ecb5aa41ff8bc30e091d461ff873b0a932f342c885490e0b56b406d8bc68b0702f40518aa30b061d42308c5930b2a27722c1ca850c22160c382869f018a4c8c48a875782420474031808c8e0b0fdc1648a530e0a293a3a8c611150a1d4439fc3e711fe5364062873e8ea3155c0df83f70ea22a6c3828a8e8ea30fdc3a885cd0b6a1b3c54a47519036217c48782c914a51cfe13e86f7823a537409046ad949a0f742c9955d0b9a206c3c6885f1f661cda346c3db2aba0e92308ca8507ee1a6cad786110d0f277c5578a9c8c232a1420f8583804a59d22bfc5930f1106fe2c98591153505c61f3857f112102f65a280a302e2155ca3c81bf2a560f7c4fe859514ca16dcb8585cd103602f45a841bf94ca06fc30885570b0506fe5328687112620648e0868d11fe0a740df468d8d0e224c40d885f0b6e1a3417383870b262c241ed96ef074a1b547298b6e8d1b1a1c2ab85932e162d42343d47916e9196e0ae855714cd184601294a50ded160e2db873e89af0a74ad641718146160c0b884d70c22196c53246758aae164c35688908c230fa40618dad1b9e04c42ab861107f216dc1c184f516da164446a9563103a03443c2899a8c23298c52f88e50b260f44270c6d910c60e943fe951c89af05c442a869b2b5e107c26b818113f9135e52f8aaf1399107e1f594f90d36030c68841718b8e29642ab841f16b6164c449970b10362d1c3c687fb10be135c4fb94c3121a56ac8e78aeb16aa028433f86d50262169414c9265093a4a0c0178485086e2b2c45a8171209e55fc224824289af2d6c1f48dad1b9e04c45aa86110db21a7c2709430883f29642db83eb052a1a6ca7c95af0daa2d5420f88d51b5a33cc40d8131085e135a32dc5b707f2060427a89fa8c2329642db8686883f29645aa86110b6e107a308cafd16aa4c344fb45838146160c01285cf0146228c2e385830aae0094b5e855f0c21160e2ab8751193a196c33a87570302160c49e465b8ea2327432d85d11032206c41291c10f1a1f4c3b2885515761a342db88c103851d964c28afd16b6357c4fb47518cb61d4433a87570b6e0fe42c19669116e0ef23abc951096629723a8c5d11032) (q (ReplayFast.packedGroup 6 0x1b4c10740e584f61a7c8dc83e729f25af41ae831b063e157c53540cb8aae044c2db80cb106a044c06588931036217c2c980e503b63274591910b1799076e08980cb1126206c42f878d01ca164c591839d1435032e08985b705ea005c065838304960fa464e93e10262317c586815702b6076c2c88c0329f22edc5fe831d05e5076e2db83f9077a558c06881db09f5092e065838302260fe40c085b70ede1d54496873b0bd1032e08980e505ea005c1258c9d27c21d0c2db970b0b9a206c3fd8bd702620fa40ce872b29f2095c5d58bcd0daa1b8c188831d080e032caa7868b06ae1c045e8424b81ca092c2ca8a1a8497039408985b70b9a206c3c6824b0e762f5a125c0e51646286c9868bcc843f101c10f88ba8257088445d41138006039409593e102623274089824b07a2164c54e84e10505092e0018a4d0d1a29fa095c00301ca044c09589df14aa0d0c33a412b80061ab2089c0e500060bd400b8a85154e2954169824d149103962ab94a501ca164c095826d2a56092c6cb80a12e1610ac5da8bb11156035403e81128497164cb8585b7176e213458c412b855e09b4072800314aa54ac001895b1b2e02842c9947905ea005c20185c7068622ac54685cd05aa01f440d8a490226217c0df96ab01a25bbc09589a30daa181412542af81ca000c52a83db153a0d0c1d24283953a541c52a426d8aae5294072826d0b6e164c2e6881b10be1e34b858a0f18e22c62136c55701ca164c00183430b9a206c42f878d000603942c989df14aa107cad540e581ca09b4a52952b28f2155c5df83fd139234045fc426da94a0394a3c8a330b2a155c4ab40e5a8f2000c553409f8502039424380b3013d095e2f985f50d4108e69589650841305dc71d41f7abea206a0e4cc33023506668ca90390a0245f20c4d247274d05b6230917e829315cca7f40a9831212da001c0a909fa173c00185c7029252940b641498006171c0a4816d8e761d3a0a4c0030b4a0bd400b80a90b6613f4205819f0e92504c3838001029203ac07680ef0332155c0028a89011e34cc69b90950a0e141480781c902da333415984830bc623bc8ff4199815213f48864149815213f417a80171052102c8e381cb0af6342c0a48451023d052627e8dc11a1632742d285c72bda033c07f855712de158cb47871482570f7c4d1812b03ba052415d82c10d5e0b1437681f70c6d05261dd82090c9104ae1ef86b929720afc1dd82830caa5ac406f400385ea005c09580ed081605240cc8215071228dc12982572ae2000a0ccc149294a171c05484fd0256155c2af836b0e9e34e417a801701d620a40cf83eb0d3653e40cc899d21660c6c159904920be0a3c11888ab12b905262e382f5002e052411c874f049b0fac34d94f90b561ba4371820f0cfa1af4336826c8473052417a8017025603ac05484fd0aae171c2af839506d61d3c0ccc3eb0d3653e42d586e90dc6083c35e867d04da195411c82ae829302a427e82f5002e04ac077824d01d6155c41485b30e925a342e6881b0e0a1e3442f836b0966154c1d195ab1f660662095c0a909fa155c2e3855f05ea005c41485b3081604ac0a481db2d1a173438281cb023e3dcc1b584a50946019485a93d5212904ae17a80172b723e442d683e9015213f42ab85c70abe102c0cf82a903960a94129804d00e201940958707057e417c2f1965f257a000432584cf0d621adc474874e82930bd400b8829015216cc27e840b0b8e471c0e585710afa108c3a783eb29f21ba4371820f05820afc32489a304420522211c5c70aae157c17a8017282652943a495ed2cbe155cb4685cd1036217c3c68553088e028424d867f2b560e8e25a897e86df158c9fb4149872a05221b5c5c70abe203a12bc1f52ba24ad20b6c3df0fea184c68541499a165454095c3bb025502a6054816d05ea005c205887301d646f461094a509ba047a054c16d05ea005ca09836f0b860bd400b836b02da4e7c1ef81af0816023c0e780ed000a16942689479273e00941ef840b033e0bd40f492d3029205c421c922d0a6a148412b830b063602841e382b3015222ac464970111ea17343f88446855f171c15783a281533a1c44090832126411c22d80a884af03b41ef81e925a6052412b922c86df0bd400b816d273e00941ef81af08460dbc2598906888f2434b76897e86df155ca3c968d0e0a17341b7892a8847155c48943a392d625921c3d24500a90dae605816c850b111c29542578636012a0dfc3df135105b617a8017037e03ac2e3814d105205b40ed857f0e9e2fd42da8a2f0aae2c842e6881b0f1a06ac050811b0ac63ec48ca829700d20a120edc3eb0d3653e437486e3041e19f415f86bd0caa076a0b6c0eb0816537ca43816d02ce0ba412b811b0f4e021401d8039072a4ad4abe428597ea0a1491a42979f6246142519194850b129425191a70cb2461212bc28127c906fe39e855705ea005c0a381bf10fe55e401288c30b4a052421c922d0daa095a13cc6190ce620f4340425784ae164c13c88650f9217342e888ab119109e68e788d11435095e5df8bd713920fd431741bf85ea005c2e1840b238e03b4409887f0aae0faca7c82f5002e1ba4371820f0cfa076c31c85c70e761a6c398800d0552159485990b50ce606fc340883710821aa20dfc6190c364214931904882e3130ca3641478816) (ReplayFast.packedGroup 6 0x9fa05ec01701460334aa38bf90b6a02f2066c0170146232406640bd97ae02f460140cd9366270c05ec3f70a6d005e05e8a65017a005c538811303b62a9c2c980cd13be56143c6881b12421732066c0bd03b62a9c08980cd002e29c4a958a85124209b20edc0bd0226005c53881db190a277a0edc0bd0226076c54e824b0199076e05e80cd002e29c42c88725103620943c687d3198e27c44ef952b150902f60ed80bd052a2dd42c983d7059627f409a895903ed0b2e0ed80bd019a0a545ba85b72a560e8c5ae837512b215da14ac1db052a27f40c0947916b90a560ed80cd017a16dca958b5d13e21f443e4872504962dba0edc1db0b26005c14a830707ba164cac281350f1607dc8e0855524ea2f6a14ac0cd03b61cc41a18593002e0a541658307971e0c6c5c642cb87fe16dc1eb826d06ea1554b3780db17b50a56a95839c83b7076c00b8295173e56143c591c124ea2fe214ac0cd0b2a0ffc2db801728f20a541ce855706d60d4a0edc1db019a28cca3c8a1b052a223213fc3cb1105076e066952b07fe16dc00b81db04fe092c5cf83cb06ea1ec4b37424b8186092a13fc0c317ae092e34d8cf3066a4f8c93241db819a54ac1ff80170496076c5ca85910a9656b406d8b8e84970ffc2a441db87fe16dc1e589f106ea1f44b3787c901b61c945f740cd83b6033453241db819a076c00b89df12b629c4ac2878d10360b0c54641db83b603343c882cb14a9076e4ad80cd8b6e09fc18381db049623fc4fe8b09019a2d92125c0bd19fe27f20edc24b077a09fc1838889238220643cb878d0b4a076c47f86970b4e130c2c980512296289429a8ab083b7076c2c985412295076e1ff81da860f005c1de854c83b728cc2ca81db17f109fe1de827f017a1c7c5ba427f877a0c1c13f854d1112470440c83ff077a224c46d8bf8860f1e4400183bd060e183c2c9844785962d02183c3bd060e184a1dec3bd088e51e44c989fd12362d72223c3bd088e51e41ff85572d4a452c6808764888f0ef412588ff1b8a5af41ff84471112470440c82d116f2286a223c94b1366111c4d043bd877a264ca3c85570746125213cc03504f10ef61de94790f220c621dec3ff0b6e005c4d0947906fa1e444d98601053a59ba125c24b077a1a6426bc0bd16ea227c5b743bd8496270c4e48017113e2682125c24b077a51e418c893328f20e8c47f8557229602f44fe844716b90ef6a3c824b129606044d9424b849651e41d18557077a164426b43bd96de0b445e6424ba8f2000c34d8d1b0daa092c1d185b7077914de1e589b0877b270c4d9859112e60ef2125c3a311fe48ac09884bf1386155c12544bf8b2224fc25f853716c118662c883cb0e4a1d5440d839f0f725902309c953133e164c3074611872602420dbc71d036d06ce98094a103651816202948e8bfb55dc98a45b387565baa27ec6fb1755072e9258e7100de072a18ec35d13e909b61ba83f70aed072613681c9063a13f4a9585410b66164c2e688192382000c5c480032dbe29c227ec26d0a8216cc18e85930b9a206c00184fd0b8e282c14c812317290c761368003063a54ac5c4826d0392000c5cf8a711caa0a54300431d84da000c18e826d00062e2413681c90006282c295c18114e1072613680a3000603ac2f485410b6607242c985cd10361e3408e8e2b14150726136800303920c76a3c8b9e83930724136825780062e220e4c26d0146072400180eb0bd213f412b8b790b2a0f3c40d8b15173e1e3434d81ab01420a3408d8499190e0382136c50904d9046646283a91a0e030c08c426d84da0c74a9585e92a8e14aa18ec31d04d9173e50d8cf113bd0c7667f8a2509fa171c2b18a2115120c72136ccff04da51e4a958a3284db13f42e3826d2a8e14fe3a785ce8a572f5c6788aa684db33fc50d826d2dfe1f443e4853e839303ac205923904f60314445852b11fa1ac40e482ba8bd303ac02b45e78186015c03181208bc7031434f86d7282916ae07394070b07019408f43fb96ba0fec5d5457f8a122dd2223c3d50b2a111a2bcd1ef252915a61f688c48aa70fdcb7f91d72a8114fe512844129a114f62f985f525e514ae34f888b09c20314a19431d8a7a0c7220fc597083d14162d28aca89eb169457044df8b2e137a158c0090561138e2cc8966867714d419d44e181b254c2267c597147512de2ab8bdc87470fe41d141af87c606ba019c19f006512d605e8b42802f0bd400b427f85ea09fa063c3ed018d0ac600682b0893b55b45fc449b9e92411a0fbc5b703ee1732180c3d303c60c02223c5b3088d11f61b08c6c888f14fc67a442b91561742211c9bf0aae327c4dd436588da3b8a180c3650601107e36f94d52546138a1d1c3ff16b90e765ae8bc506362f1a1aec35d14150dae1bb897886bb078c4f4434393fa28945108a330b260c6a18ec4af0af10c6e1ff80db095e1e52188c6db0e690c1e28489c885e74e7c5cc42c596820b5c4e442af85ae2c52141c2d7166509b61fb89fc84af000c505424d8cfe001c247424b9a022fba0dcc71d0371082636c8a1283f7139424741db896603543ca41138b6e0d0a072d6b10ce1032e13d88a48007032c1f382f5002e09ec00185c729b21a7c47f802511ba179c8fd91b91f0e0394089874f1a9626741048996822707ec13d84032b7a20148788cb306360c1c38386310b0e))) (q (ReplayFast.packedGroup 6 0x2f40e4805105e502f602880b90a562e22012c0c509fd00560128051002a172a012c0b9004a005caed8051017a2e7a012c5c7002a014400b89a114162e2448d8a71171e55b458a80250d2614fa05ec8ff0a8205ea05cc015141601462ab80bd0172014400b80cb0b2a56143c6881b0b9a16c488e81128197005400b89df273e27b451740bd8172014400a80bd0196283c4a18a32817b02f4065c59507aa04d40fb40bd802e032c2db8015141e27d41b3815b07a6227405e41018abe3f1205cc0b907aa165402880172b0a04d43c681f7103617342da880324462a5a05cc0150172014400a80bd002a005c06589f507a60dd40e48a2f144a488c4ef8441095102f6a3c8a1a80a3014408080bc82f7005c47f83e10f823172080d4ab13920a5465a40bd80a2005405cca33002a24ac3424051a8f202e405e8595020201440bd82d7112a2c620bdc595112a269a05ec0b928f204040288cff0e7a55e40bd891b017905ee0c0895a820333fc47f40b9a8f200544a58a1b0172005400b88ff0d26173a05ec2d714a902e616b89f480a3005450d89b3164626acab740158aae02e402880150006005c5cf85930f2217a4028952b000600540bd80bd002e2c5453885b707f2558cab082d30eaa0404068815708fa2b4a080c0bd002a000c5388b9f114216dc2bb40bd80a254ac00a82568173551c028c017119a005400189a1162a014416b8b8880a3005405c801700062e3c2da88cd162a2684a3c81af173e21cc02883db0a8220741d2878504f22e5205cc015000629c405c8017002a000c05e88cd055d02f600a80031712155c0018017119a005458a9479173e0f6c2c985b70172173440d885f0e6e2e3c5c680d504e902e600a80031341005605c80150b26226c16191b717b5005600b80150bd202e446486848173005c00a85e90172233416280bc802b085c05c8aa7152e005454640b98006005c46680b907e253e434d87310492005caa383f129f21b544668217017a155c11081010ba206e425982828373270c464872482030404aa383f129f21b5400b88cd017a0f2c1ba85ad103620943dc87d3081e092c1cf94872c8203bc09881b884430dd454e811302721862080c3f129f21b540018017119a02e434d8731042e02f4136854102021b9c370820f044109b643985e915450406136810104ff0b5c59c424ba726000c50089a6842f085c13f824b017a0dd41e595970fa21f242db83f90aae15dc2e88bf9095e2faa13fc0bd06ea0f2cacb87d10f92108c2ab842a81e30fc4078421784fe16dc05e83750796565c3e887c90e4a06ecaa38217180509fe05e85b706ea0f2cacb87d10f921c9400b88cd16720b5c4e1427987c616b4a048853102e4b8c098836126e614c20dcc02f037109d603e84b30b11092637386e1041e155c110d54509e213442859049216609e485a4101839209b44e140bd817a0404a9585090cf606bc2c981130e3e24842ae42178e3e2a72080c017017a04044d98809178d04062f4810083b71e4459141018e3e2a1205ec0bd03b651e407e8217177e040455381af1555085e00b88cd28f22d0416a84db15f1076e05e824917ae0df42ab83f129f21b5400b88cd16460f4c00180b91bb202f407e85d1103620743dc875b0c12076c5d5839105ca0c041818adf026209bc13a8335042e51fa0edcbd70aae0df41f894f90daa174440e875b0e461be400b88cd164602f400b84070ba220743c2881b0f720f4caa2813105aa0c0c0c88adf05c62082080c8e32382206439f40bd817a54acaa38bd6817b076c4d940a384f6101c415820f04f6101c41586a304421724108829e802f09fc08080bd002e028c4fe94ab16e90406080952b002e06bc43980bd014615fc13fd4790203040405e8017014627f42228b6a82030b2c05e801716e20c6413f8101060d0c6605e82cb2a8e0c1e47f831913250b2e0e480bd002e028c5ae8b6b13260f2c1ba84b329a2206c41287b90fa65bfc1cf83190ff258fc915427f817a135a066d2570d7902f600b80a3017a033407e827f0a1223fc19795850f1a206c161805117b509fe00b80a3017a0c1c06680fd0596005c05185090179033600b80a3017a0bd413f80cd063607242f194ab0b5628bc4fa86051816059c31d82e902420b1c04289e88637164c464894b2b0a1e3440d891d1375033613f8017019a028a13fc017014602f413f8307835e14243fe427f817a005c051827f0232154c4d9427f802e028c05e889f0b26270c5e683f70f3a23146838cd30cfe07241d4970f0d4a2ff205ec017014602f407e827f063651e45198cff11fe0c1a18dc79128f2111a183c49d168109fe05e830704fe02f400b80a319fe0b4450d427f817a09fc183c0fd059723fc18c427f84fe02f214ac4b317f109fe00b80a304fe28743e887c91156534213fc01701462f1c259837d29a220743c28319245604c44da426d827212fa05ec017017a10141368595002e028c1be8557190a29042d893b884db09b405e9479146509b605e952b03b751e44e440bd802e028c05e80cd819a0fdc1e58a1d0f9a1e34ac28a25144212bc19840cd802e028c50d89ab190902f605e8017019a04660808118819b005c05189b3143a1f443e48422817b005c05180bd019a56143c687cd103628745e689ab0e4903364998017014628ac50d83f71256) (q (ReplayFast.packedGroup 6 0x52d49848219295605a49ea811682d3100c0b4421981d2160c1bd4169847a1d3435f83ad0d82188c15e82190ce1045e5698a71171e2e645c6815d00fe10fc805865b1d09016e203811702d20d1420d83ab038a0ad4a52834b06be0ae4427805a86970e2ca52834b09c20604835823120a905a607483a7038a0ad4105835d0716529420383bb07860acc15b835f02d219fc02d41698b4a1cc435e84f5024a131c0b485c50b1a04fc27c4345838a104c08b83a7080e0d141a08720868b07142098117074e101c1f082bd000a0d121f0c20b022e03a420382b90d6e0d7c17684f4822f07141c58731056a045c1bd86e6822f06941c594a5080e0d2c15d89e5057e0eb408b94bd0d724a441f0435d81d6205202dc969026a032a00ec05b04620072105c2b5034a1cc4a52814f0de6082c1ae85570ba2149c24e45d1a94a1cc42ab86f3034a053c09b90008a4f04d4800435d8416167c18ed5210bc1082e0e282b50e9a52943988557239e218c3ad86f3034a0e2c1b0814f0aca12dc3938ff7105e19a410542b5856a1d3438694a5141652940e2838b056a53940fe870d13ea0d7439886db220e1bcc2ee831c83fb07f4980803b02410c7639886db063a28bc4f48a210ba22a2433490fb21ee04fe09f931486f70714a52953701d20dc215ad52b052907162039483012207143a68294838b4b4c1f28091038a1d340dc41c58dc60ad496983ad2972034420383ab06b2055c9d083c90122480c293874d02f61b6c8f9885d10c647043dd81c5073e0dea0e2cc7303890dee0c0837b024d1b8e048874d294a032a15ac2b50dc6101c96983ab06ae085415c86e687c30f841de94ab08891b9e08f95e302391b8e20394f4856b0ad49e64371880e0dc225ecf8d27e212f2370c62103d50cfe336833e86331bcc0a7831885bf1bcc0a782df25823f7236bd12b2266116c75e44a9892a12a427f887d0a111b4e00b83f700a11abe26485c303d2007c9348532896b12d416884948d5b04dc24e46a98e5206e2352c2d100a11a861c48c148d3302fc0dc4693a07a3c140be8ffc8d1b40a475e8185227d1a2e340845f1ded1a1e1c188268d0b411cb6896451d591a06191816d08ea117476e416d88f211dc0b6432386465a2423d846522e519f62b9942a8cf70e0c467467586520b9c1ca465fa61210ea269c4d322750c6e0a7831a8cb74c3c22846378c764fb22bac575281d18be2a3862e8c631ccc3e6462f8ec6159c52046198b421d02309c2532c3e007a231d18f2356118c8d8461189fa2f42307c6fb176118265fa89e317f1180617481208bf326e430845e9808604822e8ca25087e28822e7c3cf2e5117361e78b4c8b9716fc3ed45c98db61b6458745c7826a584c2e343a7834203a41748158853f32fc60b817d19d508f63a694bc843b056410e83c1075e001c33f829f242106be99a8c35047a307a09ec1af0279090601c80370c2d04f62e58405074e0f8c2e694070e16073c2b8921f007e295c2e787c7048204f42e445cfaa560e9c01984db00a20b3e16781808b9b05940b588588b970e9c2bb45c98abe1dc42ab88068b8f0b9409a962684db1d3c13645b7802e169c2dac3770195169e05e80328b2b0e0c00b45938c4e18b43614591acfa4c522c4c46d08b644522aec46d0ab904ae2038701025515fe1e78e548007000c513444f8006113a05fc003017d15de001880a8abb000c9c8455780062e6a2aac0032cb5154e001963a8a9b000cb0b454b80064c422a4c0032b8915060018de68977000c25d453f8006269229cc003160914de0018a608a63000c49744bd800612f2295c003169d142e0018b7a8a13000c5d344ff80062f2226fc0031801135e0018c04897f000c4ed44b9800629da259c00314d912be0018a808953000c5e9449d80062e4224ac003170911f60018b1e888f000c59a444580062b3a220c003156910ae0018ada8847000c56e43e180062bd21ebc003142d0f4e0018a06877b000c4f343a5800612e21cec00317650dae00189f886a7000c5b4434380062d6219dc00315250cc61ec8856865f277cb6f8a2e86370e5c419882f1f7d0c6696082df20010c1e0a7802f0ac10c0e0be8fd086030fe42fc42f3a01a113484942e3841e0b0632482c0859716ec0ae853b148a2aa43898afe858b170493d8d0503fd0b0e396872f01bd070639c828f05223cc2015c02b03810abe32f93d700010a560018a30816302c4090427998e635f213ac27514d21b6453742758db62502136c00317361bcc869424f849e0cec1368a9f08da45aa136c4792d7d095e00195c10065092e00192dc8447088c00194ca8493000c5f44105820a04240888e568447000c4d7897d0592263a110c22115de1b6c56642218db21b7456842178b824ee20fbc2d71681072638380008373000c604418180062bda0bdc0031549049e0018b3e822714e4089890e824714e4089d2a309bd032e0018b9c817b000c11140b980062ef202cc00301aa034c5b4405380065792028c00316e500ce00189c6804b000c5fb401780062f5200ac5af23ee016409380328007000c00b8051002a072417980b901960f7400b8015017a00940e4859500a229c45cc8b150b6e048c5c78b950b4a2e342aa84af0b9a07dcb83881b02621b543c6885f245a2434ad58c8700a5032e05e947900a22e7a05ec015002e) (ReplayFast.packedGroup 6 0x2c401d8bc48393290c6ed41b382de521c31f8b49263d0506251909a807751e412481b3007628843b48bea807716b40a082490eea00ea0d9d309007505065e280b1828202c45b282d1137505060d980b104922d945f583f705920b341e88b2b15d253bc510920502822e320d9c0b103660b245b241b38492536c595414180e207bc42d8bb0816309240588beb0b4200ec3a3951e816300ec0a083f9049202c45108aaf07062f8431892948163092401d80b105ae26ec0a69309171a17ac5f041418162092454694b505ae26ea058cb2b01621e4451040b181622fac124803b0b7e4b9ca87855b17c102c6a6d8248805716f41fc802b1af901ee34f86c280e30e24212403b97ce09240388547144201ec5e283830afe2a342e081b317d602c4973859b29562ba45f08b8d042e26eca5a81c916ca10240a083a107ee073c8e3863b05c25ba40ab82910075085e2cd82d7165607bc1f3821702621a845d882e50a8a0b84b7486d50cfe02846a7421792d20b4433f8d3516c906ce1248be700e2288403d8bc50e8e15fc5468c2d049101ee0388a2117ce151c124807b171a04d41ea837d03662a340ae965912aa31041cf878317d61ee4646829a836701ec5c6837d00e2288409a8be70a8e092461e972304b62faa03dd4a5039101c60e481b3178a09242d19409026204f454683e3065a2f9c10b84db13762f9c2a38a8d02ba04c4574808f070a01ec50c96591cda1e041ff92ef00e601c48e08e851cfe585421a4217aa22016c5748b65070a595a0d9cbe703662fac1248abf151a17042048811039e52a45c681650bd62f84a87871d24de051427382c483672f9c12483f10bca2a34a8987c281632f9c5f58249070208bc2068abd151a072405885e50b4620441f68b8d03660e5c9068b2a81632fac0e48a210ed22fac510838117ce2af4546819f04920014a558b8d01620fdc5b294b523ba26ec16b8b2a81630e045f58be7157a2a3451094ab171a05042a383d1081e0b843e7867f0f0a02c450c89bb074213d2058c2490812085a01dcb2b016201e401d832103290d2e2b997108007000c35683d2868b51a4b78433b8aa226b217fc3dd110d0b961fa8bb0839307243078be685c744f48988455228d0ad64d182e2832302e40c8800f0e621d3c15a419185ca00cc202829501a652ac0dc82ff0b864ee41b481910ab209220c8c13507aa06443c1878d0f72069c3f280a70daa4f3c09342ff86d2135c029815f0c5d0b9614a817b05ca00cc05e80cb0aa631cc0e1879710be47cc00742e580660354012425b82ae3102125c5a324de06d4a3f806303a107c62cc88be83c3078424a83cf07a507861e583d507ad035e352801680b3016429b80d7067507360dd81b8801f06e400781ba81a702f4065400f83720bfc069800f002a005c16c82d103e2073425c852b03c210aa0f8c0bd096612d422281e183e222ca0e6c3f50d3a0fbc12581e1039a12fc1de836b03e307c443f857684970fd434e88b305420dac050825a839b0b941b383d50ad657dc2e3400f801e00561258016801f16bc8fb86d5068a003c0e680152a89073605e84b4801f0bd42d791f7017e55149098577039a0054b07963709e2003a1a2c4af09721504aa280bd026212cc45c91e72dfd073605f85b72a8a0e440e6873d00a61c1c935854722990736ac185c30bde273c0e643238b8610a2073c5c301ce4e0a17fd479037106f690c87e4837702fc01940d383761a640dc95db0066034c0ad80b881a702e41fe82ff037a561c069835285ff0dcc3cc8785298209220ddc69903760ad62d385b711bd06ee0dd82b505fe0c8c284853f0a8202f428596ff0f964704974839c8647005c01980bd01960f2c18ecc730fad0bfe05f874f056b1d240dc423d813a13aa10cc3bb2b35027e3a6809e82db464c8d1845f230505a6191868102da1a2c76d409f8806106c1d594b500b605a42fc87ff013e167c434951f0aea15ec0bb8497025e0ba2105d2472491027e201841b00b617e43ff8169075652d4105809f0b3e21a400f951f0af65a4a105c05b080617e404285e882d3016c20185f908360eb404881690576097c08f41698bc2100c91789b9029e13bc201922f1372053c2ee841b075a062402d94b50bba05dc80990a1215e424422a8a7481371b74514405b84164aec10584030ed60d84105952b02d2100cb82805b0df2026c4fa8b410db654cc29a87e28137082c1c583612a5605a402d86f904321b6c2cf874d0136178429a953313d108660b494a504160e2c0fe84032e0a2be40f1874d20a9026e105874d01360c720b4d52b131a529411e820b296a08641b084032e0a29bc1ee805b0df2412c534838b1472026e02d834d0716082ca5284030ed61d340b481fd2612195c9b5809a847b016c10c834f0416100cb8294a5047a0f641b086f9173e412c5ca9309173205743a69012847b082c20194a50ed62c5210cd2bb04175294065952b0d320a548f988650ebe1a3c14a41c586fa0e14222411799a208ec60e405b822e02fc02d81b8822f100cb828117038a0c9451941c5822e100cb8294b5154e52940e2838b08065c1408b8af90432172c5cf84032e0a1dac11e874d03fa0f242f0853506c204d41058b3b17ca078c03f8fbb271a39f2105c15d2cb206445a0839f0f06078c17f4117856a52940e2838b0416))))) (q (q (q (ReplayFast.packedGroup 6 0xe54114822f0b820d8407880eb0552156c0a386830276199498582670cde19b4161804b29c24e240a180cf015a03b4085c10b1e660a3c7a2410b851a0a4487c40ed93ea03b42588b2d163601f434340ed92f619ac4bf40ada08e3b647a18fe90936042c05682dc819f067c02a85c100a6167c5f1840b072a04ec336866f058603c41c8816d025a156c0a386830096050c21d802101d608a4a70826704c24c2c17a822f0552033c82380ed093607943cf87a301f21edc6538f3902160b720a1c7a903b903b67568e4b194e0a3443887aa819f014c02a859f17c6102c1ca813b0cde04b42ad80f10b820e440b681470d06012c21d8021271203ac0cf822929c219b4161826704c24c2c11782a908c2033c18583170dde4a041e3848928e25a040768ca71cfd03b63d587ad24b61fdc1d284a11d42212478340cf8b82102cb3f93ff0579012e1ca866d0cde0b0c133826101d64c2c1c882f50816067c114822f01da03bc154804b028605cc0db819108c23a5c754861f194e1eac92d81eb28c600840678e4883233b2482396f92222187c0c841b78c3a115422d90471d5a00d40c8cdbd194d05ce075930b02860b0c17a840b033e05cc30e81910b1211b4014904703d61e7c3d280f90fba296c26c917724a23fa20c8c61d05860bd4205819f1d563a6401a81eb0f3e1e9407c87dd09b2398c18494710c923b843f493210a4639ba0b9c0eb08160aa476390ef22a60444331915b1e821ae497b803f2cfe0af2025c395045e0e440cf830b189a0c5cab286ef25021b2c1e385330d8a1abca388157009612340b9908105e611b4742417382e6115422d90471d5a3bbc7768ef303aa18843258ca70ce617c20b9d08308c23a0a0a1c17302863b4c230916482e745e41b291568287115422d8ef08277102c07880ef00aa014c2cf8be30722051c0cf8395045203ac09d82b9056e32cc1388745011200f424c84970d6e15d209dc40b00aa04b434180530b3e2f8c1c881470ab605b40cf8395045217041b080eb0d7a19fc00281cf10fe055c28b851d03ea123c24680f51f0647a412f82bd2cfe1b54480813b051a3c8209dc9f502e6043c2589421166104b63e2805580a604b40758054825b03ac01980bd0721014e02980f101da03bc06880eb0816067c096859f17c62364119822902da0a94478838306e62e8c58b8ba9141a029c6af877d101904b6075859500ab04f40c8405380aa03ac019805301e203bc047808928fe00f424c812d02761aec171413ba3e2043c79e845f1e7504b692b838680ab014c07880ef01d604b492b924500aa023a096c59f0b82014c07880eb0816073c2ef928b0c7a00f424c86bb042d014e07880ef025a014c0d9948924ae096c3604053801e1cc407580332d0203b4205813b2406010c0a18052825b17042cf812d0bbd04ee07680eb081600cc00796810e62010ca708143027a014a096c0f101de03ac12d9257036604b4019800f2d021cc43a7813d24065382096c0f101de096c92b81b30d761ae400280ed0816067c2e0859f17c64b7c3a381cf271206dc1d682bd19d2097409d926f26b604b438e425d8b3e1704205882912060a840a1848b199906de078825b01de495c0d9859f25be4e243a38be30b821aec35c8005081606d409d88290d46581412e8d34827706cc07581b70d2e1c1ca709681014a04ea0dbc40b039e055c075819f10fe145c0219681036d096e077840b1a0652240e5820b0d7a170c1d6869b039e1054226950f0e9d074e398800e80a7014c34440f1864603ac0788c9728f21a5c54480530e0e00942b18c3081e303ac20580f124f616da078c0eb081603c493d803281e303ac20580f1072249ec2d340f1864603ac20580f10b82074c0828d0b251503c6191800f0e6203c2119c3850cf506ce0d986d6836f10e4a34848f038224ec4ba85cd12f506ceaad8eb908c244a20b9c93b12fe0bfc4bd416d87d622a203fc07f007505a60b4803a82d7164c21d40eb81d6047c0b594b506ba4e7c3838053184200ec73884dd0ac609ac0b6416ba96a05ac1ae939f01d61c1c029840b238e308420a8091075a4e8429286b90076158c0b6c55902d905ae0b9939f01d630841ae8d0b02d505ce1ae94b5001e03ac02b82950b36005c2a688bf019505ae08f939f184252d405f816b04c600ec73880f12d5609ac2b180530e0e118a078c74f0a9203c20b5c451184103c60299150812f127c6f180f4805f1cc4007840907e216bc0cf85a729f200bcabb946f01e221ec0b58335245606cc0db8c8302e61b34415835906be54dc04b41b78d365a820d9c16b0012004ca37840907e2067c2be848b0c16074c6d5806f00c620ac37a86fd01eb23ec01d40f18b4e0fc4a7c802f2aee1cc400784090e5603c42be8487036e4d141198335036623dc09282ed03a60d7c15980f4846710240648528836f1cc4abc800e83670cd434d8f9d093103c634d83f129f216bc0cf85a70e5603c42e188f925021c74ad086f481e3169c1f894f92aee21cc2af8771268a273c91a83b4805f0fc4398800f0b5e00bc0b58165036d00be01783f1006603c4119806300761dc42b1944a81e31cc4a02800e805f0fc4a7c8731001e067c395948702de170c2619261036612149ba80f1066a00bc380954d0e390926288856d0a1d085e837907108be41d2058c5590077) (ReplayFast.packedGroup 6 0x5c13680330d360b4400a40b78aae157c3b8846e80cb0a74230404b809601940a685a680cb012c032879105ba0d0a032c13d009616dc1cb802f269d012e08c87910b5a04f40258817204a06d405b83bf12bd012e08c85c107520744a54806501921c742b7804b2c1d01961f493ef075217040e78125028a07441d6811900ca16b409e8767031255e41c7823309ad046606188c50232341c09083a919a600e40ff4497847625ba0a2cf9d09d205120c4c499092e1aec71c818901e901962888065130e526493745118b824fb40e780630752523216ec0eb05b90d0e09e80eb0685034e06982948923167c9de4129892204a21f0d12b227e0f8475e44eb89d6420a267c4cf1ddd11ae23591688a1f4c3c94542ad8ce60ab432386aa85df018417745098a12457476483a722a5142628483e1070245c2284ced906d63ba2267c4cf22c5140628c844a89f317cc54844eb9d0e0e0484944c38db61f521e6ce83073e4202188c3d31d1903a60748bd10b4650243a685e10ac213bc1ed40e98b46328459e80e9154603ac27540e980ae03a45cc88f301d22e6406885a319422cf41e687cb0f9a470442f8d7d0b62159c0e38311180d03a62d18ca1167a130c07484eb85922dc21bbc3772b2e248c3e585671b01139e25284a11edd138633a83968903134c7629147073e0d9489e9355229d114624084511d060f1c745445186ca114226ece67070e398a26cc4dd09b20f4c1e38ec089bb44ac75e83d92281135e74084d720e1136675c8365225d135e1e9906c89a73b1489883d3228d133e1c083d322ed114684383d308a1130e2d18312897f533c9e88e71240112f625e8369073e3b5a25ecee707a6456a227c44f22f23bc41c091648973101c9d7923325e1026e04d8a08896b56d4193967d0ce112c630d862122c100d682396f9006a3b22227c44f22ae0e7c769444f87a6113a257cb0729562bea255c5c12a1e10241d081cf0ac2059427a449d876a3a1a240c4511d0d04d6514813508ff2e4c09b8a0881db03b44fa447da34a0d948ca447b871209a41934479a12242bc1b490a088ef04ac07d43ff87ae0ffa236c46d08ee421c1b4909688ef0f1c1c39080884741d48368cd91e3d0d0e1a1847d058e108a23ac0cb00e20602239ce452529034e09a80d288e301f40ca439ba28244ac1bd9132802b00cca92839b0e920052051c8b30c66028a1cdc39b00a111be3798003029e3fda236d09321060dec852446b9dea0e048be41179a1a045a0eccd070bce0762234c3a926d9119e25084a31f35054630b965302a111961c8934e864704441914463880e09ec6ad42d988c60b5c16c8ab688c72b7c16a8b2283f3242c0fc446188c2118c28185071f41118e46b8f5e88c33e8c7d785011ec5117e119845da0de41c41cf8e8088b71ae415f445981961b6c0dc44579daa0da47724455a2ce45ec1c08ef288a342941ec9082888b3a2c2228e84889f3b8c1b48ef0861303f43bf41df83be0c22213c557084d11161c38e8688870da47b64441853604b4849443f8b7e49821a5c34b18f110d6004843a87ff421c1ff90b088374fa44b8811e87b742bc84883c706d2106c86143cb87961e821bcc1370245078e1ed81e306f204e436f8761099d10ce2198435226a141c8a644358a02134a215cc93175e31fc3de4429946620b45a044278de63a42212c2e31d7d0ade15b807f1c6d048e09194c488371a44850440187ba0f6c4fa43d788020f1c1eb90a2880342141ae908287ff0b8c85243fd825a4252104c20917ad0fee49c82cd12790fbe0c082dd08fa0b1c1a1403b890200ea1f5c47f00750f86238803a87b311cc01d43d788de00ea1e9c46d00750f1e235803a878711dc01d43bd8a8600ea1dac46700750e9e232803a873f118401d438788be00ea1c2c45d00750e0622d803a86f7116401d436b88ae00ea1b4c45500750d9e23d803a86cb11e401d435d88ea00ea1acc66700750d4e334803a867304f40bd42c58812184a0a2c14505890cd623584bc864700a42ae4147828e5aaa190c1150e890c5eb7a83fa838f071c05f416d82da051a185c62725410c2630c8146840f081c05f42ff845e2582179c5a324de00e443042e5a7d21a440db415580260552171c46900750b762278539059a11020b9c1730d190ade2a7803a837b04d41fe815b037a159c21341bd86fa06f4520871106710ace74590a5020e3dd2157c28715ae07020e9c1d30e9d0a961578c8881f30a3c30d82ab05ba1ed43d9883901f2211a03ec07d00750a6e258803a851b12ac01d4185a05a45240c28ec080eb198403a8a8a84e30214041801e82eb0194a2b929b02e9098e34a82be84bb110c01d425b801a004c046424f88020e4a114d577249106460c88a1a831f151c1c1819482e705cc0c78936842f315408f41f58cc2195407a41b3836600ea0f2c019002603ea0dbc24f0075064609b8bcc830f41d48378f6b097641c20b9cee9030e39ca0a3c0bf0b4d04ee31692a0825b10fc01d40f1a8f2034c077d4ab037103b609a8137161d033e1fc8786819b1b644844055a78e0332029c0a51389012e01d80eb0816067c07880ef00a601542cf8be3072a0e44114812d0096492c3838561193a0bac05681dd048651fc97b804301ea174c19f40ad8d6219b4ac5404b825a0154029859f17c6102c1c8816d033e)) (q (ReplayFast.packedGroup 6 0xbc0078295000654ac019400f802e00540bd80b9001e1e5c6399276801f00bc007878d10be24348f995ab0142032c33f83df004a0a8ca19827d000600cc00a86f6804b31d40934017802e529401282950196000c0dd80ee804b000c00b803300b6014401f84db03020b1c0934017804a005a01fc025002e5294001803f0bc600ca01fc003037616543a78025000606ec5eb849529560a541f6803301821b6cb2e8ca1036213fc379858f0262154420f8f55233a0cd42614025881a0092015c65315210096012804f00a200540bd8531007e0f440dc802f000600cc036818106fe103c3e587cd238209e406880a3050e06340158294814701b40c082d3024d01b60178025009e0144203801502f631cc01f83d1042a01b41c494c902ae165444e406d87a200540bd8c730372000c0dd85b5081e22743e587cf02ae47043ad827901a2143422c86f901621c8a027c01502f600fc1e8802f000600cc16681810592049c05f80cb08ea086c14a402f807e005400b817b005e02e2026cf0b23360e7c8c5403f80060732017c3d1063900862d5808c802b00540018033005e013c01f80210b5610144dc85770d7618140b384f4807f00fc0268003006600bc2bb86051816059c290863b008a11b201fc02f0b2a074c01f4059808a4cea027c565009b000c019802f004216ac2bb86051816059c071801f008a01341eb84b72162428c842925706d24252026c0030066008401780150aee302c07185ab0c0a059c0b8801e808b00f42f44021804200bc1ca8361002a051c01f8267000600cc017800f009a0a542cd83dd01d61b4c0228017081e5ba43e6829128e6049a022c04d008a0a5201fc04d052a000c01980eb0da600bc00786c30cfe00fa026c015005e000c01980af0aed0116001803301d61b4c017800f007f0b8400b4021802a46ec00181bb0b2a4d3a00ac003006600bc01085ab002a15dc3028c0b02ce038c1388600804300bc00181bb0a96119200ac00300660364001803301d60fbc001803303fa00bc07585ab044a07141c98c570301000e00180c9017a000c09e802100b203f407b807d016a014401f8015009a1bcc26885a9035a5024a3d804509e213cc7b5841d04d6097c7b98f6d1ece3dd443c8f68809b008400180b5027a016407e80f708b23dea022c1ad07263daa01fc00309b60b3a010c003027a03f415480bd00424ac4b24815125b60134031806f00da01ac01f8045065a000c03e80b5084e3a1473f8e6d1d0e16a4326940904261ebc3f38cb71d1213bc1b48e82808b02f403e800f01961b6c748403f800602f405a86f30b525024a51803f034e15da01fc003016a1bcc2d4940909e6136c09f81b68043000c3868403017a0f8c969819d00420cf44f280c707250086001870d080602f41f192d3016a1aa407e8015033631ccb48824110960afc15d86b904ee0bfc0c084db001e032c2a98101009e1e5a00ac339000703f405e803f002a0e4400180d708c6095a001c03f01fa000c01080890016002401b877a802b03f42db8021269e1e4400a403f81fa02f42db807d1d020e4405b802101fa028c00a402181fa074405e80d303ae0e441cb8021007e011405380ff279623f403e80591ca1029e05e802103a203f406981b5007d011607e80d3017a008401f815526f500fe07e807d1cc25c647ab81091f85008607e800309a20a5405e81d7072e00fc0108009045e034c03e8e6104ca09aca3f803d1f763f1c78a8fc10c2a4874a4d403f804208bc01f8039008e011403e8e471d0639f40538621243a062a0ebc0d301fa16dc7df81d7007201f474041d7817a03f42db80d31f7e055407e807d18190746017800f0e6202f41c880fd0b6e4d3a0dcc555005e15320dad2b1029506b61be83730a1506a6037924c834f4de429740b58e92376200ac69b002a0aa411140a3a42616bc1f8819d006602d48fb80a301ad06261e182e31d2e08c4754416b808605aa0adc3c3070a0b8c76341458d7a0dc43594125897a11aa08cd0350a06463a029c70700a60002027c04f017104066d29277073903c60ad80b12c8502fe1fb83752b2102de3a78e94810f09ec44b82ba805f021c017813d052a03c40194087805e1024abc873d004a02c40e5856307f900beabc80eb010e1b4c05f802f01760a542ca801703720f3c20782990f99021e05f9579294a021c1c583a1005e02ec14a881501c602dc31d825305da53dc098938d0242028434c859b035a1e4c4338459239d02de0068601271a158c158408781d60e84abc802f081210541d5881501c6021c0eb816504a60ba4300843900720dba043c0bf005e02ec14a9579294a102434c8415010e1be43b880cb08b22ffa043c81501c60e842d982c502ca0214300402f8202021c01787312af202da080c02f294a55e4398874f0ee21082043c409009604f400189d50742038c08083130c0e05940434101827a55e401787310de61d3c2ab87710abe46a2017c02f01fa000c09e80c981e20a52017c033040e06e2001c5a70196005c26f80c90b4e000c09c802f029e55e439e853b020100be0018119005e06e208cc5eb09bd032605c800f0192137c2cb83628193003c39885a70951000e2d3826d019200cc2db81e1052a000c00b855502322a740f884b2823315e419881a9034e159c2cc80a1088e223c02c84728193) (q (ReplayFast.packedGroup 6 0x123407a86b9038e00d6a0082f30382008c07a9047006a133c0ea84b1051e190c20c93690d8a1b1c41f844f0eb218940f686f085fb032420d4229823e047403495e283d702f403041c1879a0da40f54187872a08cc19a4021862a008421c84ef09ca13b40028757093e4d6c0628327000e17ec6658db51aa6061c17e828f1615008621c831509ca30ec04f800526b6068c37b80210241061e2068397019208a40e08187008a106c19ac33506d20f1c89b418781920cf4046841b00c6061a19ec0610196001426c812109ca34849ad42cd8016004400c808d0c01098e06387df090e0762114c40d072e41c20e0c00504524e2402c8045282e189c27280611116341c33880cb0d761ae40608655282e24d4206839704c607049ad8d3f051e354a131c40d072e27d455b8caf059a096c13184ae845310341cb893504524e5c150d06d06d241ba114c2a1042e03241144339808a10ea19ad12f070e44a2188c05101823462153c251048a3a5a150c2a106d20f4c75d42a19d720e7c8944229823e514c02c822906d20f32114c059079a07ae1e98e84819b234c13a83f9019a2e7c1e58c028047008c746839f214d008e011909882c30a8408589808207032c02c88430241024e01180931dbe3bb41c38efe8127024c1b2839f230d024e8cb83b522e9008e0118311214d008e0b08103012649148448229224608ec92291231a7e0a9c2268b132076431c02e87ab24b60cd40698513019205f49ad94691ff23d3c8809343004618342f981eb24920bd443d4335854e113481d833109de05f47fc42a7a3420f0c8cb4229a1121a4492b80090375040e7128dd10c4e0a9a06ed1cb0e11024e0b08ecf1dfe013c3298627187234fc3489257248a0cac06980091d66397421d80c903fe122c77680a71c9a040c35c935501263c1c11780dc82c30ce476781611df20d747764161866a0324a348e9f0c2a148473c851f218e144c0698c390cca34fc9ad8e4d248a00b4759816100ba1eac92d81eb05ea1c3c784932f04510cd619884ed066a3c2219cc365214d0cd65898f988663492c22585f308690c961928387078e3f82192cfeb06d23f9218ec4dd1cc906760ce935b26e10c56065806085ff0d741e18f0285e7115422b83d3073e4562178c3b5070e3992176cedf051e3a62129d18906ca3b9a04ac0b1012a0b249f4909504a642c41c390a285c7130411b839085c331b4ae78c6d1bd20d6a162c39711760e52129c2e1012a0b8c16282ed0592448412942c5812a0b1401e82c7118d0bb61628095007a0b1c15f82e3822a02dc0bdc6bb02f50b8635c80b6812b025408f42dd85ba0b8477383851de90b861e183a722f90b768ca8efd073e461215dc2f102ee1c1c09793eb0999094e5b8825316d50ab60d084c726b5025616280b702420254249804f01ae0aec0b486b905ba0ab484a839f21450ab607e8ee91df23bec76d86730c8a12841d287f310820ab43558eaf055256fa16ec2dd009e0aec74383a721250b7602782bb07860e1474242cf9d360e7c87a42c5858a0ffa164c0d3007d0b1e0338f5c858b00ac019409b819a026a15dc0af01a6106a043d245010d0ac68459081094e3db2155d00d20160da4804406182e20ac420d80c7016a42bc1ed90a1073e0e1c74a90c3062a41ac030864d062a41ac155822f04624d4c82a864f2e4e322a155c0fd2d5a4acc86782ab0d6a3dfc08a9282856302dc158841b081a42bc1ed90a109de13b4022839f070e3a5486183150c4e0e0c83f826b284e4d4caf3865b132a0e54031864f046e0474b938602856302fc05b80b5018e1582151c07910a20d943494299a17a429c1c39098852b131c2b04287881205943f7427d84fa4232142d07120ea0f1c836427da1560f1c85f427784ee3fc211ed3ef047a1dea13dc951130a26444c583f90d9d09e60cf80ef039e01bc4b8840b276a519a13bcfe906f63f8a136c4f71d623a9212bc395188a0e42129c3bd00be0ef4096917082b714240ad850904a63b2c1b48eda842f448410b42538a120e7c1e99154849714bc32880d30509062695581892d3506ee31381ba8347013c0d191f884830f8412083d30849090675c83c322590896889823b1dad00ce0199085212a0da485140038922000a111c4ab0005086e914800281d303a400142138696000a103c42b000507fe21f800283fb1c6c001407580ea000a0fdc5cb000507c6179800282eb05d400141e18f7a000a0ebcbaf0005074e1258002813f027c00141d1aa3e000a0e6c8110005071631b80028377197c00141b98cfa000a0dacc67000506c6564800282f305e400141ad8ed6000a0d3c56f0005066e2f28002831b0c94001418b8ece000a0c0c52d000505ee64c800282e317740014155985a000a0a8c8690005051e1e28002827f5c8c001413d97c6000a093d4db0005040693d800281df4fb400140e3a576000a06cd3090005035e96f800281a716fc00140cb8baa000a064c55b0005031e2ce800281831d1c00140bf8b82000a05ec74d000502e63a58002816f178400140b58bbe000a057c5db0005029e2ec80028147175c001406d8b46000a028c5a10005013e2cf8002807f543c00140338066424c1b5908280670e141719080805f194c922832b057d00960fd9504802f32540014015841e1af2007c73d02ee1c1c2194003802e) (ReplayFast.packedGroup 6 0x49141178119003e016c0398513089a2c4c11780d3248a435c1ca8397058a55e41dc81a304520cac037847680b7012408c801f0a261134589822f000e034c922813f0266054486b8411082602e4548800504521124b3e81a300fe03ec105805b07760e4c194938d04da08d4758870f1d3904ce0249245045e01ce0478eb106a601ca00fc22f012a023c00f8049036d0466117816b27d249140589682809308bc32986710c52007c01592570ca6516c9cb8691248a08bc0c492ab000e19c498a8b130c46221401c831105364b040fd8caf045e0e54162821f189e257a00fc22f26aa08bc08c9245009e007c04a811702aa122c090401f845e04649228117003e19fc244862d044e05140249417040251a4b5e8211000e07fc32e96af026639c434b82ff02710516922822f0232045c0278eb102aa04cc039c07f1d39007e35e9245045e04649fc81170cb24f449e3948900e61de400f85f5086e18d460d86850212164c05e8395072e1acc0a291dd0a3e2604b5782d30675007e9e3800900264f440699245045e046408b843b003e06bc9304155845e0464003856128d2306ca334139a23208ec4574133ad5e0d7412a88ae823301a438c40f383420564174821c81df09ac1cb40e9816211c2048c383170d020608c918480f74fa412e4039807201ec0408bef01d22e3c6d18bb501de2fd404889b910620e342028b6b15da058c54b40ef83f601ea074c08117de01ec1be80e915da03bc5fa82f1144a0f5415b40ef81d20bd403d803901de093c04840ef81d22bb40408bef00f606b46158b3303c62fe2074c08100f6072c01c856105e228940748b13089a491409f8a97037a2ed411b841681d303bc04082f500f6072c2b082f1029e28945f781390dba0df401c80e9040e0e2c1358bb5089e06f4379960d152d03be03d81cb01021584178842f28f2069a074c6c303aa04ec079408180f600e40b880c7027a01840e580070a6a26fc54b8bf500fa05740408b8f06fa339c0ca8bb50f0658d409984170f1a28941f2868f0851020603d803902e2031c09e8a9717ea057403081cb000e368c0df8707061e05dc07b829d1ec501ee01c807b00c22f1c01c815501d228941e78383039614d45f780ef1bea04dc71b8bf90f1e01e4093816d0d3602043dd802316662e3c36a830480f72f1c0e58039137e074c0c58a2505062fe4a5592e705ae2e3c5f78b3307ce001c41481ef2e4e061c03d4283824e0a0a0e9c383009e00e454b80e9144a07441e78e4317e903a61c18039036a2fe40e980ef02e203a2131c04f03a103a60748872839700e405b41a7944a2fbc5fc86d90fb231ba05dd185070e4692038c263012900e60608bf9070a030405e837b070a2fd44f580c106fe0e141c780bf028e001c0028383033e102408094a90396073c0b28039144a52ac5c7838900e241c422e82a1064210e40128504807302fc20494a9020200140a3819f017608f401c81a7008e0c921c7cbf507a22fbc30488b106f22ed40e68a24870b0dfc06c838517de0e0c45880ef2af22ed21c2c0c117f10dfe05e8bc686f72fd45e381d397f22afc54b40ef97de17b454b403983a600e48f4971901dd0dbe26484c50ac10dae0698a88852b132c14a43638ac202521afc6b900c10d562528f92869712842538f94868708844178ffb1eb23fcc25d8fec867b01d491a807306bd041e73a81071ec10cd6b3b89c285ff0f0c17f835d0a0639da155c5fd02da164214fc2ab28f9077e0938d1903be081442240f581ea0a7a192c1c109d50c7638386570e061b441aa42f3a31e467c1cf8f1083bf077c10d42f180da02f40e842ab898a1b249cc40f581ea0e7c1b29096853f424c24e90a4850f3b5c1b2916c84ef21ec9bd425382624f02103cfd91faa0da47eb41f388120a1c0e740478086011c9f7413588fe0bd409c8134803f121424380df0892007a0c3c64f03e501ae0358207276e05ac290844480d701fc035818681e70c741298feb073e3fc2001d64925b603cca82800284a70c7417883651fd105ae003856080d7081c9db80070242010c21d85f7085a047c002806b1c824d6c065816a840f113423641ed800e16141ca41d5864a09da00ec2e7275e48cca644007800e0714003808f003a060674180c91d0e07041e386911d15007600380c909ca00740658873000a02f406084390346075402981811366272455f895a83ab001c00e80cb000a07140478c1710865a020e2c07f030f01f44b741758192305c7438843070e03fc4b88e84803b001c047843702ea19c432786550d7e5c9c2498c932d0200744b741758192001c04786c127a2025a07ace8b070e3a12062c3950466120204bc0c504a6025c1cf8f04818b46648be83b51de9025e1c38252806b0e5411981870735001e18a8005006a047400388430192031417e81eb023a047c01b825b02ea0714046806700c211b435c82bf0556231cb30815d16062d5c1698ac28043416482e836920b5001e01a811d018a01841d7858b000e081c33f94a72dca13b401080bd09c100d601a81a10b16001c26a867f2dca13d4031c06b053d00d60ea82fd00c200d408a80630eae141402286bb08d900d600283150242210c17e8121018a025c18a81c700c2032407a86bb0d7200d20eac2fd00c2001418a80c9018e003412d84c70eae16340628097055a)))) (q (q (ReplayFast.packedGroup 6 0xc60b8844a803f004c3328097014e001432e803107b20d948b48e15233e007c16d40318cca025c32e80051dea311c78883c71dae007c014c70f1e1d007e2f985ff09da55dc377856100a2086c24494668027404c0098f050052004c78280a7188e3bd4002804f00ba024c25e8ee727124d4c00f8073015239ac133851501a6050c753858d26b6013435f8e4f006212146f0822a8127029c027815480533bd42ff86550c9e194c328801b1d6e3c3477382f3066e128428381128027029c009919900524e24428401f827e01cc06981710286007c299405d845e4e1400d4029814e0494589919f0d2205c4922911b24ae45a4014901300fe060c428805d09a621ec3d5945f05ea496c37090468027029c809809302a6004c072c29b0071004e09286530a020f4c6ef8039248a495c3488b130656444c00981710a263e7c252916f0d6a008c112817d01f23f9c87995d310f6517c927806d07d20c343f480e50cf20cfa0aac5010169054e80980a727120c0a049c3d3050e029c809809327560a8a049ce33012e001406981710a3e144c9ad94692362123c7a99105248a054c04940a785ba029c0aa815923320f0c782415986ce0d7477a415585ba029c23e8efc814f1a44069804f014d054e893861b0526096209fd2570d2200240b8933a806f003401b81f0827b148413c41338eda138a08dcf7108863dba039c07301ce21ca039c43d00e601c407a407380e6038408d83812105046e0388e8700e70e7c0708071023601cc01c411b86be0d8a089d34126560bba070c07106c60254003866f0cda0b0c18a80e11086305c1cf8d2e81c301c409040d781ae0e0c50140d781ae28545c18bd70db623b206bc86d01ae276451683771409035e07080d681c727d458e8a51070603862de847281bf0ae4adf407186c602540038315010a020c08984e509da13bc10180710cde19b413582690586068cb0580e3064e222c24781d9007204b408d813d055e04cc46c80e10082037a09ec9f52c662c72099c327055e0bdc17c88ad10e9046e0718b8316220e0c157407186c6025400380830226080c272831500e20014247407182360d8c04a80070106044c10184ef09da139404283150d8602f4060800500e2582c01c811d025a037c020870717a22eec5178c0700021c3c38b859b0a89046e852838702360d8c04a8007022613bc27684e5010a031c18a811501be001409e8041007204b412690bd1e4e0a4459e898304ae236483a411b870e0d8c04a80070106044c10184e5018e0c5401c84a319521634245811c822710f405c811b022a044a08dc0b9022f10f423686b900720ac41b492b681bf0d8c21e811500c2037c089c46d0d761262073c12d0071037e1b18095000e020c063831509aa0014272858d013a03ec21e843704e212140568215065a0aa401c812d049a045411780fd01be19941c382991e4a044c82e40df86c6025400380c7062a135400284e50b1a027413884ef09da018405e8115010608bc07e843d086e0934242803901f602b4154832d042a039c08b86a7094209ac1348f4d093641c41c18b1c815b1c1c15d80ad01bd039e07382a9045e0cb410a81170d7211ec1348fcb1e9a2444588826b05f641e208bc43d05323c9c830811385224e3c9a040e7a1961ae485f4021950a29c4010811281af035c06080b881af0e0c55183cf012a2a9ca55837914e22a7400380d70f9a33542078a7910aa0e2401c812d05ce12e483740d78b361e3442f81ab15d6473cad581310daa19fc6b6829114a902e60308362804304c49f0401fad72052200dc01b009e02bc117801f0042006c04a803901a621cc09681c51d09010605f81f28037006c010801f01e9006e117816b03f6006a01ad2c101aa09d200dc22f0042007c00d86b90c9e4d4c092401b845e00d49a986510caa001c99d800900164e24b5c816b01a60aac01c80410042007c0798117195e4aac1ca839709c20a6cb3f9679046e0af4216816f02a6123c08d801b0946058201ac22f02d6034c01c80410042007c05c81f503ba008c0f38035072a0d34938853281734aac05c839f07a608ec88740b980e63a641188eaa80e712841b48ed0806b06cc01a82a7048a411c1b48e98808301041178021009e008c0b586bb03a1010633f8021003e08bc3148007007205aca34940d0ce2034c24c81d703ce193c0208de3090e14cc0f487e123ea070495b4035848e0944823832321cd0086117808f045e013c01080d7017e007c0bc825b02d655e4073808d05d200f424c80b900690086117802102d604ca010c04f01a602bc117813f0232034c039801f009e001c04780390fc2322c05a82cd0d721bdc01b8431058e4adc158802106d208c4822414588da04ee09d853d254104fe164822f000e007c23694690e32019c9484133812a023a039c139027e04cc01e822f00e602343ab80ab00ce127c86b40ab807a096c04a808d0eae02ac34a8007265e030c234950128d2138209fc09f027308bc047410d880204345eb4133845e007c236807380e60466185808f000e0252039c073041e046415f862b0caa101c1604119809e10c424c81e10afa02e635d80b480e7013c3118931093210c4af18067057e1ae405a405b857e101c15e83bb050247d4437404985b2260416989b2803f4914024822f003e2e849ed401f8092) (q (ReplayFast.packedGroup 6 0x4f41d983a9072a08cc0d9834505bd00a600a8031011e0104014873d00e60ef40e286911db500a600a808f004e0114a438395046600a41204045802a023c01395a5008a0134119824b26aa0902026c35b06921c042fd93530481011600a808f072a0e5c20488bb0e024d4c195815a808300c401380412af200540478395046606140b980b106ca3afa020c015011e05a439e83bd038a3ba401c93d112e23bec2528e588063009c018803d817e00fa014c6b926aa00a2018c0150182023c025800702d61484035957902ce0e5411981b305be4b24a3484b48057005404780a7002605ac0b780c4804f00ac0b58026805707ec00a967b0746257c34f8791024e00e42de8027000e03dc0158f711eee070c3cb802d061239444e483231eda51a403f9473127100b600a808e804f00fc00a802d016e02f4013895f2cf61aec060893125061e4408c80a1061227244d9830107f500b600a80b7017a00e407b80270d721aec01f893102324d5418492b709ce4a241288e8e8057005406d80d504f5009e00a80b7017a009c34f895e804f02dc01f86bd0182034c05e93250036005434b8a4915f22afc56f4025802a4c2a00cc5bb02ba151c09b859905960e6409997290e26072200ac031004e001404a80a3004a020c042802b009a106c548851326c6163400a8271013a00b200ac0950056106c06487e1012a00c4015841b152200642f98513004a020c922844d24ae021400a803d04de0814411812f063e0a140128031010600ac04a9257278a0054000871304f900f604a80310056106c026803d0032009404180850a2611341b08041071a208c1c4812f189a04c4022867f038e043402b805900aa25a450d405581d6249402a405981d600c403c80950a6a2f5c492878680af0c5c0868095006200ac20d80c9004a020c92b801504fa01545eb8969041101560188079012a14d43c34045804a00c404180550055010604a80270056106c01e80c9060e02f41c8403d8056491404a844d004a00c40419257004e028c9e280150ad20c4ca95970f05c62312018c01508a200aca29811e805b026408e402b80560054236402b80561aec00a8499005a00ac35c8015008100ae00a8478804b009400a802b0062009c35c803d0083045401c92b70236045c956403d804a009c35d8015093100c6015802d802a0c92015c02b004b0094013801508da08a40348ba1022a02349c693ef248a002c94880bd002a11b4924863904520254035816b000e00b407d831b025608cc1ca8284805b005404a816b2af207b4119842320e100962288015812a00540268005008a161c012803d0d7a0054022809509ca00140268587004a052406196c5052a0164059827113fe0c8495f86350bea17cc1b7801b26360544020803d0d66071c05e80ab064e0d0a00ac095000a016403c804d02a20114020803d0a6a068c12680150ac251a419c89ff0062071c05e86bd027600b40868057023a1d5c06f826f06c224444fa8e371671015e245935b02520edc1e08d5a805b005404a800500b200f409d82a9009a093435e8151017a071c02080450346158419c80310bee006c4ff9469263601e429a80c3029a015c3ab80df04de0d8406680fd005a0174470928f1e95017607e83871e8e4a3c87d402d81fa440c8d68f51005a08aa018c04d2af207a41164015809a0014126803d0d7a013400281a300b202540038271055a0474068804f010603cc2c68485090613bc68384370192093498d8041007a14d4353805d01d6027c0e380710072005405684cd21d61be499f81570062426479180d70522249c071405d823a0794111870700e2000484e870f212d0166020803d01e9013604a80d3062a0d8a020c09505fa13e419c403d80b200f435d8060807b016404a8007007a53f4134888a807b189c04a8059000e19b416184e5062a068c02e8095271200f468380590192085c0f5804101c2001c02682690642042a020c627012a0164003866d0586139418a81a30082017608f811d055a09c2020c03d012a011402c80c900724e246838627000e19b416184e5062a068c07084ed0cca10bc29a80d1009a01e4138832107d61fac40082430a6a133437c870724d201040ab824901c5013604a862700b2001c33682c3062a4e240908103055a018c174403d80c20162018c5b9095a0922014c039005244cc1a591428053119c1aa91388027007c009804f03a24fa423c401f803e009e13180b8803f009c0098139007a023c66b80892e32019c00f826b006200a4049805d0099024e13193aa80bb004c66b821300e500c6009808f003e09ac01e808919ae4cbc109803110e501368be918906ba4612014c02921fa3fbc88b8fa5231a01348c4402980520e1c7d48ff522364674823804d81ba326a014d1af1f6a449c8828ffd0e121934a22401f802600f40448067011e009c00f8171061609ba00fc029003d00c60cc83bd017500a6009803d2e32335c013803900524e241098297077a21ca014c0130112019c137808e804f004c01e946902e200c4014808f19ae5c64277887304d201cc360802705c21c1c040403184ca023a014d46902e2007e009901319ae01cc7f7817f2279004e05380130cca025c00f804d1dea0f1c76b8665012e00c42b0851f1e2249249978028809b0f641b291691626467c38785812339) (ReplayFast.packedGroup 6 0xd47b8401b802a001c002800d00161a5c00d8561003e00e49f4869112e20a6c22880ff1a5e210a011c01500161a5c2b0801f27d2060200fc00d088200e2009c00d01ca0054006807d081a003c001822f1d0e0e0c838839104be4c2c13282f520ba429482382d105ae190410683591b61003600a800f134e004c00181b1003e002c00d80151366256c1c183f9157e0034064873c8027001c00a80030362007c005819f081255e4a5481cf02021a5c0ab816513660e0c00980af004607340cd89a1076224a44e1871d0479008e00a9579000606c44d983830812007c4a594ab134201cc1c4801d20dd007e00a800b1391003e003800f003302f40a84011808e03d2007c015065a002c007823f0d2d003e007801101b20064003807d00da02bc29a836d07ea0cb4005879109f657ec3c387cf02621e149e093e101e203a41d493b91311006600c800f00220db4005800300fa2414afd87cf0f0a03a419b80e51d0e41c412f905c8033003c1b683f5065a002c00d80010a3e14d406c8333120a0064332828a8037001c01f401981ea4a842364011802a0cb400880528027151c03680c70055004600a800b1392005406c89c31162003e018800f065a18440058bd701b22f3403e855106e621f45c492e714364f8409881970f06217ca8381da801f0cb400780010e0e03645e6400f802a15442688373065a002c0009565001e1b6483d90b721561d4c03e909d1d220e1c98590be801f002c5eb400d802a0cd44e4400b800e014406080b4800f0054005800701a602fc00181b102ee014c4db900d021204440878f5b1cda567c78b400b802a001c06994790d2d001e00a800701a602fc0018019001a03dc11c800b080e004410a831c801b0054069873d007200344d98547001e58543cd87ed003603540ae80070026007c7b08f971f4e114c02f401f81963dfa00dc66500fa0a6c096803a802700540068039001e034c39e89b32c2a1e6c3ae80d50d4e0a32006c0150032000c00780d30e7a057400380bf0ae25b7c3cc8785157e0e0c0c7801b001a01e498782390026002c10a89a304e6272435c81de8033005400780d30e7a057400380bf02ee1c1c00c801b8706401a00ccbab09fa20ea007c015000e034c39e80bf150a256c1c1800d0026003a00bc15701d1004e00a840701a602fc001800b042a004418e82390a1e0412008c0150006085420380d3017e552c1ab823906a1003e05f80d302ee1c1c53c815f1a2d003600a80bf01ee0a747b5400b802a000c06980bf2ab221ac11c8218800f034c0038561016e002c019825d2d7205ea005c0d306620b92003c0070016034c012807a8017005400380d3017e032c2878012800f001c00580cb0025002e006800b000e00540b4807501a61cf405f8971077a00047b9829d097e26dc0528107206d003600580d3299e05a2005c015000e034c39e800b18aa0a9400a80d3001631540ad80bf2c924ac407b80070e7a1c1c14f8651065a0d34a2f87030d8a000c01c80e7045e0e240a588cd003e1aec35c8023001a0a6c4c082ed051e0f0c167400da08e45dc88a861b0325002e069800b0072533c05b86b90011002e00a800701a61cf405f800b072a098433680e70896020422d806480170054069873d000e005406980bf000619b4286844b00c9001e00a80bf01a605dc1a38341069e001c00682390afa15ec005816b019619bc007807300221ad4a5384ed129a0ad414e8fa48023032c35f81dd209e13b4092400f81a619b40b5400d81a6194c19e400b802a001c05f80d3047202dc35c80090071001e06980071ce205a2003c0cb089a025a001c027000602f4a728003017a001c01384030bf1001e00180bd1b4600340058003000e009c0c6882e8017000c05e8da3001600340038027031a0b54076400d802a000c05e8da30016001ca3c86f3004e06340a78179001a09d404d82210036146c16a86970b92006459b400d802a000c0bc8ff3021204447ac95671cd1002e00a8007000651e4013818d017a0c62003c003017a001c05b4009a56e139c0a08f7880070054001808f004e00240b4836b007d002600a8003016e06e404780270d7200bc0ad93530ca2195400b803d002a009c02d800e80070054047802702d6000c0048045064a03d4b2493530d622aca004c015000605ac0479579072a117a001c16b01a6009c2908c13002a00b40b58521162649140058007011e009c001801100125b5c037804101fe0dc44b7823327f24d5426b4003802a495c144800308a1002e014800b278e495c996400b802a00a40b5808f008a0c94005800d24c6010c98b4029802a05ac04780090052011607a81bb064900a600a80090022009c0b5808f010e4914290806f0766010401481051d02125c82b400f802a003a016c027119a00b40224047864a011c0dd4045802a0b644b7402d808a009c46681b5003617dc2ff804d005a19c49838395072e1bfc28d82eb29a64f82022c015004e23340da804b0e7a011400a8048809b54c47c88200808b005437282d912c62afc4b6404182d6009c1ca839711ce01dc10f4029804e0d84a8c8232801f0e54119800e804f009c01480bd080a02dc2fc957902d500a60fc8028806300544d9402b802a252c00a85cf138500a600a8027009602fc0478005005603040188029000e05ac05181cf2af2))) (q (ReplayFast.packedGroup 4 0x1f40a380c900161a5c0028017003e4fa4348897102ea0aca00bc0070012003403e81470192008a009c007028e03240028023000e1394277819c8013001c00a8013002e008402780af001200ac0a74009801a013c00d800b00421bcc00488eb004e0b5c2e44027804e0032004c00b00421bcc004800d0136009e07290aa8037002c01086f30012006c036809b029e04d47e6401b800e002c0068021004e004c00b9579001202bc03e801b146600b41d483c9075a00bc9f78029002a008420680ef28fe01a46ad8144805f005429a86f3026209dc06782751d2100b600a93c1005709dc014c0250021006e00580210036009e206837501210086009800307120e0c00dd07101ca003200bc01500161a5c0048013001a005c00d8a9d145607f413f401b957e300a00bc015000e002c34b83830012003400d890f0bd62afcb3b885d10c60fcc8e087850042005c0e74021881a0084197401b870600240058a3300362a9c72187c30792094a00dc00b00260024519800d03fa07da004c007007e001c00a8013003655e406c800d034a013c05a802500720a6c8498027022e002435c927d2d22022cb6b84630275009e00a8ab92c920112012c04f2af20364289851f0a42001c00a8005001a002c0018039248a0a6c1ad8d2f0712163437981a92156) (q (ReplayFast.packedGroup 3 0x240058bd7002a000400280090016000c34b8007179a2a1449481cd1711001e5e685970db224a45c493e10262048c1cc8aa88007000c0038015000201b4abc80af016a003454e86d9004a00e4008829b006e424c85591cd1572045a001d579002a003403e803901aa0a6c7438ab91ee10006002800914360024005800517ae001c01f8005001200040c8800115d61e4c43380050012530c5e64001801a01f4064800b001e0014004800129562e2400180228003001c5d48a0d25ce2e940a380c90e0e18440004009800e0062001c015000e0b9c0018389028e032400586970cee0ea400e801e800b00540038009001a) (ReplayFast.packedGroup 0 0x68001000601f40094003800a00240078bab000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36614 : (runProg 6 (evenMask 217) (s36614,get4 s36614 0) p36614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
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
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h24 h60 h63 h64 h76 h80 h88 h100 h102 h103 h104 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s36614 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R Z7291 u64 64),(R u1 Z3 1)⟩,⟨Z932,(R Z5117 u100 100),Z932,Z932⟩,⟨(R u93 Z1580 93),(R (R Z5846 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),(R Z6604 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z164,(R (R Z4046 u63 63) u127 127),(R (R Z7444 u16 16) u80 80),Z164⟩,⟨(R u93 Z1082 93),Z5263,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1843,Z6096,Z1843,Z1843⟩,⟨(R (R Z2755 u38 38) u56 56),(R (R Z6782 u16 16) u80 80),(R (R Z2755 u38 38) u56 56),(R (R Z2755 u38 38) u56 56)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4522 u103 103),Z7552,(R u24 Z356 24)⟩,⟨Z1329,(R Z5423 u103 103),Z1329,Z1329⟩,⟨Z2198,Z6258,Z2198,Z2198⟩,⟨Z3045,Z6871,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4812 u63 63) u127 127),Z7778,(R u12 Z569 12)⟩,⟨(R u60 Z1431 60),Z5601,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2321 109),(R Z6418 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3432,Z7082,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z7316,Z35⟩,⟨Z980,(R (R (R Z5156 u63 63) u100 100) u127 127),Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5980,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z6644,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,Z4211,(R (R (R Z7460 u16 16) u64 64) u80 80),Z247⟩,⟨(R Z1144 u88 88),Z5301,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1983,(R Z6138 u104 104),Z1983,Z1983⟩,⟨(R u102 Z2777 102),Z6802,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4654,Z7616,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1354,Z5462,Z1354,Z1354⟩,⟨Z2224,(R (R Z6306 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u60 Z3072 60),(R (R Z6936 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4837 u63 63) u127 127),Z7818,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1475 29),(R Z5653 u100 100),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2358 109),Z6498,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3489,Z7138,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R (R Z7400 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z998,(R Z5200 u103 103),Z998,Z998⟩,⟨Z1772,Z6020,Z1772,Z1772⟩,⟨(R u49 Z2579 49),(R Z6698 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z287,(R Z4330 u100 100),(R (R Z7477 u16 16) u80 80),Z287⟩,⟨(R Z1198 u88 88),Z5333,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2107,(R (R Z6176 u16 16) u80 80),Z2107,Z2107⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),Z6833,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z495,Z4757,(R Z7706 u104 104),Z495⟩,⟨Z1389,(R (R Z5508 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u12 Z2249 12),(R (R Z6334 u16 16) u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3207,Z6992,Z3207,Z3207⟩⟩,⟨⟨(R Z747 u16 16),Z4887,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5709 u100 100) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),Z6534,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3575,(R (R Z7192 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R (R Z7417 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1024,Z5230,Z1024,Z1024⟩,⟨Z1825,Z6062,Z1825,Z1825⟩,⟨(R u113 Z2617 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z325,(R (R Z4420 u63 63) u127 127),Z7498,Z325⟩,⟨(R (R u24 Z1227 24) u56 56),(R (R Z5374 u100 100) u103 103),(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨Z2160,Z6216,Z2160,Z2160⟩,⟨Z2978,Z6852,Z2978,Z2978⟩⟩,⟨⟨Z524,Z4786,(R Z7743 u104 104),Z524⟩,⟨Z1413,(R Z5544 u100 100),Z1413,Z1413⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6376,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3339,Z7061,Z3339,Z3339⟩⟩,⟨⟨Z883,Z5074,Z883,Z883⟩,⟨(R u93 Z1528 93),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6568 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3642,Z7248,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R (R Z7297 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z941,Z5125,Z941,Z941⟩,⟨(R u93 Z1591 93),(R (R Z5868 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),(R Z6614 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4138,(R (R Z7448 u16 16) u80 80),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1096 24),(R Z5271 u100 100),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u102 Z1956 102),Z6108,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2760 u38 38) u56 56),(R (R Z6786 u16 16) u80 80),(R (R Z2760 u38 38) u56 56),(R (R Z2760 u38 38) u56 56)⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4550 u63 63) u127 127),Z7581,(R u24 Z363 24)⟩,⟨Z1336,(R (R Z5430 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2210,Z6268,Z2210,Z2210⟩,⟨(R Z3049 u124 124),Z6875,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4818 u103 103),(R Z7786 u64 64),(R u12 Z579 12)⟩,⟨Z1441,(R (R Z5607 u63 63) u127 127),Z1441,Z1441⟩,⟨(R u109 Z2325 109),Z6426,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3439,Z7089,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R Z7345 u104 104),(R u1 Z39 1)⟩,⟨Z985,Z5176,Z985,Z985⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5992,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),Z6660,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4250 u63 63) u127 127),(R (R (R Z7464 u16 16) u80 80) u104 104),(R Z270 u38 38)⟩,⟨Z1148,Z5313,Z1148,Z1148⟩,⟨Z1999,Z6148,Z1999,Z1999⟩,⟨(R (R Z2809 u56 56) u63 63),Z6808,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4690 u63 63) u127 127),Z7688,(R u65 Z441 65)⟩,⟨Z1358,(R Z5467 u100 100),Z1358,Z1358⟩,⟨Z2236,(R (R Z6312 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6941 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4849 u100 100),(R Z7831 u64 64),(R Z694 u16 16)⟩,⟨(R u93 Z1484 93),Z5661,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),Z6508,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3498,(R (R Z7151 u64 64) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R (R Z7404 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u24 Z1002 24),(R (R Z5207 u63 63) u127 127),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1811,Z6030,Z1811,Z1811⟩,⟨(R u49 Z2589 49),Z6721,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u102 Z291 102),Z4362,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u102 Z291 102)⟩,⟨(R u24 Z1203 24),Z5341,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2121 109),Z6184,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),(R Z6840 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z505,Z4766,Z7712,Z505⟩,⟨Z1393,(R Z5522 u100 100),Z1393,Z1393⟩,⟨(R u60 Z2254 60),(R (R Z6344 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u120 Z3305 120),(R Z7011 u104 104),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z768,(R (R Z4903 u63 63) u127 127),Z768,Z768⟩,⟨Z1500,Z5733,Z1500,Z1500⟩,⟨(R Z2456 u64 64),Z6542,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3613,(R (R Z7197 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R (R Z7421 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1031,Z5240,Z1031,Z1031⟩,⟨Z1829,(R Z6070 u104 104),Z1829,Z1829⟩,⟨(R u60 Z2648 60),Z6761,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z332,Z4442,Z7513,Z332⟩,⟨(R u93 Z1286 93),(R (R (R Z5381 u63 63) u100 100) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,Z6228,Z2171,Z2171⟩,⟨Z2990,(R Z6856 u104 104),Z2990,Z2990⟩⟩,⟨⟨Z554,Z4792,(R (R Z7747 u64 64) u104 104),Z554⟩,⟨(R u60 Z1417 60),(R Z5561 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2298 45),Z6386,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3353,(R (R Z7069 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z906,(R (R Z5087 u63 63) u127 127),Z906,Z906⟩,⟨(R u93 Z1532 93),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2493 49),Z6576,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3651,(R Z7257 u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R (R Z7305 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z960,(R Z5140 u103 103),Z960,Z960⟩,⟨Z1639,Z5960,Z1639,Z1639⟩,⟨(R u49 Z2524 49),(R Z6622 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4170,(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1111 24),(R Z5286 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u102 Z1968 102),Z6116,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2768 102),(R (R Z6790 u16 16) u80 80),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u24 Z372 24),(R (R (R Z4586 u63 63) u100 100) u127 127),(R Z7589 u104 104),(R u24 Z372 24)⟩,⟨Z1343,Z5437,Z1343,Z1343⟩,⟨Z2214,Z6282,Z2214,Z2214⟩,⟨(R u60 Z3055 60),(R Z6883 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4824,(R Z7797 u104 104),(R (R u12 Z588 12) u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5633,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2330 45),Z6436,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3456,Z7101,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,(R Z7352 u64 64),(R u1 Z43 1)⟩,⟨(R u24 Z990 24),(R (R Z5186 u63 63) u127 127),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1735 u38 38),(R Z6000 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2556 113),Z6668,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z276,(R Z4274 u100 100),(R (R Z7468 u16 16) u80 80),Z276⟩,⟨Z1167,(R Z5319 u103 103),Z1167,Z1167⟩,⟨Z2037,Z6158,Z2037,Z2037⟩,⟨(R u120 Z2820 120),Z6812,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z459,(R (R Z4706 u63 63) u127 127),(R Z7696 u64 64),Z459⟩,⟨Z1369,(R Z5486 u103 103),Z1369,Z1369⟩,⟨Z2240,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2240,Z2240⟩,⟨Z3158,Z6948,Z3158,Z3158⟩⟩,⟨⟨(R Z718 u80 80),Z4857,(R Z7842 u64 64),(R Z718 u80 80)⟩,⟨(R u93 Z1488 93),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,Z6518,Z2382,Z2382⟩,⟨Z3506,(R Z7157 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3855,(R (R Z7408 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u24 Z1006 24),Z5216,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1815 u100 100),(R (R Z6042 u16 16) u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2603 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z300,Z4370,(R (R Z7486 u16 16) u80 80),Z300⟩,⟨(R u24 Z1209 24),Z5350,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2136,Z6196,Z2136,Z2136⟩,⟨(R u113 Z2934 113),Z6844,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z509 u76 76),Z4770,(R Z7732 u64 64),(R Z509 u76 76)⟩,⟨Z1400,(R (R Z5531 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6352,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3317,Z7024,Z3317,Z3317⟩⟩,⟨⟨(R Z774 u80 80),Z5061,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z5742 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6552,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3618,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3991,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u65 Z128 65)⟩,⟨(R Z1038 u88 88),(R (R Z5246 u63 63) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1833,Z6078,Z1833,Z1833⟩,⟨(R (R Z2678 u100 100) u124 124),Z6770,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z347,(R (R Z4467 u63 63) u127 127),Z7525,Z347⟩,⟨(R u93 Z1299 93),(R (R Z5402 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2178,Z6238,Z2178,Z2178⟩,⟨(R Z2994 u124 124),(R Z6860 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z558,Z4799,(R Z7769 u104 104),Z558⟩,⟨(R u60 Z1422 60),(R (R Z5576 u63 63) u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2313 109),Z6394,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3373,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z921,Z5097,Z921,Z921⟩,⟨(R u93 Z1536 93),(R Z5823 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),Z6586,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3684,(R Z7266 u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,Z7310,(R u65 Z28 65)⟩,⟨Z969,Z5146,Z969,Z969⟩,⟨(R Z1655 u80 80),(R (R Z5972 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2528 49),Z6632,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4191,(R (R Z7456 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1139,Z5292,Z1139,Z1139⟩,⟨(R (R u102 Z1973 102) u104 104),Z6128,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u120 Z2773 120),Z6797,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4627 u103 103),(R Z7606 u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1347,(R (R Z5453 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2220,(R (R Z6294 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u60 Z3062 60),Z6918,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4828 u100 100),(R (R Z7807 u64 64) u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1468 29),(R (R Z5642 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2336 45),Z6444,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3463,Z7122,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,(R (R Z7376 u64 64) u104 104),(R u65 Z63 65)⟩,⟨(R u24 Z994 24),Z5195,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u102 Z1756 102),Z6012,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2575,Z6690,Z2575,Z2575⟩⟩,⟨⟨(R u102 Z283 102),Z4316,(R (R Z7472 u16 16) u80 80),(R u102 Z283 102)⟩,⟨Z1193,Z5328,Z1193,Z1193⟩,⟨(R (R Z2054 u38 38) u56 56),Z6170,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u120 Z2871 120),Z6829,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u12 Z475 12),Z4752,Z7701,(R u12 Z475 12)⟩,⟨Z1383,(R (R Z5493 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u60 Z2245 60),(R (R Z6324 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3183,(R Z6963 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z722,(R Z4862 u100 100),Z722,Z722⟩,⟨(R u93 Z1492 93),Z5693,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2393 45),Z6527,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3564,(R Z7187 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R (R Z7413 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1017,Z5224,Z1017,Z1017⟩,⟨Z1821,Z6050,Z1821,Z1821⟩,⟨(R u113 Z2613 113),Z6741,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z315,Z4402,Z7492,Z315⟩,⟨(R u24 Z1218 24),Z5357,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2156,Z6206,Z2156,Z2156⟩,⟨(R u60 Z2958 60),(R Z6848 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4774 u100 100),Z7739,(R u12 Z513 12)⟩,⟨Z1409,Z5537,Z1409,Z1409⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6364,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3328,Z7050,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5067,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1508 29),(R (R Z5762 u100 100) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2482 u104 104),Z6560,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3633,(R Z7240 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z4023,(R (R Z7440 u16 16) u80 80),Z141⟩,⟨(R u29 Z1044 29),(R (R Z5257 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,Z6088,Z1837,Z1837⟩,⟨(R u113 Z2719 113),Z6774,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4510 u63 63) u127 127),Z7534,(R Z351 u103 103)⟩,⟨Z1322,(R (R Z5417 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2185,Z6251,Z2185,Z2185⟩,⟨Z2999,Z6864,Z2999,Z2999⟩⟩,⟨⟨(R Z562 u76 76),(R Z4805 u103 103),(R Z7773 u104 104),(R Z562 u76 76)⟩,⟨(R u12 Z1427 12),(R Z5588 u100 100),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2317 109),Z6410,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3385,(R (R Z7078 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z926,Z5110,Z926,Z926⟩,⟨(R u29 Z1556 29),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2509 113),Z6594,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3706,Z7278,Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,(R (R Z7293 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z933,(R Z5119 u103 103),Z933,Z933⟩,⟨(R u93 Z1581 93),(R (R Z5852 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),(R Z6606 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z173,(R (R Z4047 u63 63) u127 127),(R (R (R Z7445 u16 16) u80 80) u104 104),Z173⟩,⟨(R u93 Z1083 93),Z5266,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,(R Z6098 u64 64),Z1871,Z1871⟩,⟨(R Z2756 u56 56),(R (R Z6783 u16 16) u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z357,Z4534,Z7554,Z357⟩,⟨Z1330,Z5425,Z1330,Z1330⟩,⟨Z2199,Z6260,Z2199,Z2199⟩,⟨(R (R Z3046 u124 124) u127 127),Z6872,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z573 12),Z4813,Z7780,(R u12 Z573 12)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5602,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2322 109),(R Z6420 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3433,Z7084,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,Z7321,(R u1 Z36 1)⟩,⟨Z981,(R Z5166 u103 103),Z981,Z981⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5986,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),Z6648,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z249,Z4227,(R (R (R Z7461 u16 16) u80 80) u104 104),Z249⟩,⟨(R Z1145 u88 88),(R (R Z5302 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1984,(R Z6140 u104 104),Z1984,Z1984⟩,⟨(R u102 Z2779 102),Z6803,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u1 Z408 1),Z4666,Z7618,(R u1 Z408 1)⟩,⟨Z1355,(R (R Z5463 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2225,(R (R Z6308 u16 16) u80 80),Z2225,Z2225⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z6937 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4838,Z7821,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1476 29),(R Z5655 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2359 109),Z6500,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3491,Z7143,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3820,(R (R Z7401 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z999,Z5202,Z999,Z999⟩,⟨Z1788,Z6022,Z1788,Z1788⟩,⟨(R u49 Z2586 49),Z6704,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4338 u103 103),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u102 Z288 102)⟩,⟨(R Z1199 u88 88),Z5334,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2110 109),Z6178,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z6837,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z502,(R Z4758 u100 100),(R Z7708 u104 104),Z502⟩,⟨Z1390,Z5516,Z1390,Z1390⟩,⟨(R u60 Z2250 60),(R (R Z6336 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3208,(R Z7001 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4888 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5710 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),Z6536,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3578,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R (R Z7418 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1025,Z5233,Z1025,Z1025⟩,⟨Z1826,Z6064,Z1826,Z1826⟩,⟨Z2626,Z6755,Z2626,Z2626⟩⟩,⟨⟨Z328,Z4422,Z7499,Z328⟩,⟨Z1254,(R Z5375 u100 100),Z1254,Z1254⟩,⟨Z2162,Z6218,Z2162,Z2162⟩,⟨Z2979,Z6853,Z2979,Z2979⟩⟩,⟨⟨Z531,Z4788,(R Z7744 u104 104),Z531⟩,⟨Z1414,(R Z5545 u100 100),Z1414,Z1414⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6378,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3341,Z7066,Z3341,Z3341⟩⟩,⟨⟨Z894,Z5075,Z894,Z894⟩,⟨(R u93 Z1529 93),(R Z5774 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6570 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3644,(R Z7249 u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R (R Z7298 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z957,(R (R Z5126 u63 63) u127 127),Z957,Z957⟩,⟨(R u93 Z1593 93),Z5954,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),(R Z6616 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z190 u100 100),Z4146,(R (R Z7449 u16 16) u80 80),(R Z190 u100 100)⟩,⟨(R u24 Z1106 24),(R Z5275 u100 100),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u102 Z1957 102),(R (R Z6110 u16 16) u80 80),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u120 Z2762 120),(R (R Z6787 u16 16) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4551 u63 63) u127 127),Z7582,(R u24 Z365 24)⟩,⟨Z1337,Z5432,Z1337,Z1337⟩,⟨Z2211,Z6270,Z2211,Z2211⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6877 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z580 12),Z4819,(R Z7790 u64 64),(R u12 Z580 12)⟩,⟨Z1444,(R Z5610 u100 100),Z1444,Z1444⟩,⟨(R u109 Z2326 109),Z6428,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,Z7091,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,Z7346,(R u1 Z40 1)⟩,⟨Z986,(R (R Z5177 u63 63) u127 127),Z986,Z986⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5994,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),Z6662,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4251 u63 63) u127 127),(R (R (R Z7465 u16 16) u80 80) u104 104),(R Z272 u38 38)⟩,⟨(R u24 Z1154 24),Z5314,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2002,Z6152,Z2002,Z2002⟩,⟨(R Z2810 u56 56),Z6809,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4691 u63 63) u127 127),(R Z7689 u104 104),(R u65 Z446 65)⟩,⟨Z1359,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1359,Z1359⟩,⟨Z2237,(R (R Z6314 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6943 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4851 u103 103),(R Z7832 u64 64),(R Z695 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6510,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3500,Z7152,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z87,Z3825,(R (R Z7405 u16 16) u80 80),Z87⟩,⟨Z1003,Z5208,Z1003,Z1003⟩,⟨(R (R Z1812 u100 100) u103 103),Z6034,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2590 49),(R Z6723 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4365 u63 63) u127 127),(R (R Z7483 u16 16) u80 80),(R u102 Z292 102)⟩,⟨(R u24 Z1204 24),(R Z5342 u100 100),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2122 109),Z6190,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),Z6841,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4767 u63 63) u127 127),Z7714,(R Z506 u76 76)⟩,⟨Z1394,(R Z5524 u103 103),Z1394,Z1394⟩,⟨(R u12 Z2255 12),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3306,(R Z7013 u104 104),Z3306,Z3306⟩⟩,⟨⟨(R Z771 u80 80),Z5057,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1501 29),Z5736,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2457 u16 16),Z6544,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3614,(R (R Z7198 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3983,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z1035,Z5241,Z1035,Z1035⟩,⟨Z1830,(R Z6072 u104 104),Z1830,Z1830⟩,⟨(R Z2651 u56 56),(R Z6763 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z334,Z4450,Z7516,Z334⟩,⟨(R u93 Z1287 93),(R Z5392 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2175,(R (R Z6234 u16 16) u80 80),Z2175,Z2175⟩,⟨Z2991,(R Z6857 u104 104),Z2991,Z2991⟩⟩,⟨⟨Z555,Z4794,Z7748,Z555⟩,⟨(R u12 Z1419 12),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2300 45),Z6388,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3357,(R (R Z7071 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z907,Z5088,Z907,Z907⟩,⟨(R u93 Z1533 93),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2495 49),Z6578,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3652,Z7259,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨Z962,Z5141,Z962,Z962⟩,⟨Z1645,Z5964,Z1645,Z1645⟩,⟨(R u49 Z2525 49),(R Z6624 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4182,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u1 Z195 1)⟩,⟨Z1114,(R Z5287 u103 103),Z1114,Z1114⟩,⟨(R u102 Z1969 102),Z6118,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2770 102),(R (R Z6791 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4587 u63 63) u100 100) u127 127),(R Z7596 u64 64),(R Z375 u16 16)⟩,⟨Z1344,Z5441,Z1344,Z1344⟩,⟨Z2217,Z6284,Z2217,Z2217⟩,⟨(R u60 Z3056 60),(R (R Z6886 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u12 Z589 12),(R (R Z4825 u63 63) u127 127),(R Z7801 u104 104),(R u12 Z589 12)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5636,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2332 45),Z6438,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3458,Z7119,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,Z7359,(R u1 Z44 1)⟩,⟨Z991,(R (R Z5192 u63 63) u127 127),Z991,Z991⟩,⟨Z1736,Z6004,Z1736,Z1736⟩,⟨(R u113 Z2557 113),(R Z6670 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u102 Z277 102),Z4306,(R (R Z7469 u16 16) u80 80),(R u102 Z277 102)⟩,⟨Z1186,Z5321,Z1186,Z1186⟩,⟨Z2039,Z6162,Z2039,Z2039⟩,⟨(R (R Z2839 u103 103) u127 127),Z6813,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4707 u63 63) u127 127),(R Z7697 u104 104),(R u12 Z460 12)⟩,⟨Z1370,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1370,Z1370⟩,⟨Z2241,(R (R Z6321 u16 16) u80 80),Z2241,Z2241⟩,⟨(R Z3180 u64 64),Z6950,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4858 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5682 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z6520,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3545,Z7161,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R (R Z7409 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u24 Z1007 24),Z5220,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1817 u103 103),(R (R Z6044 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),Z6734,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z308,Z4378,(R (R (R Z7487 u16 16) u64 64) u80 80),Z308⟩,⟨(R u24 Z1212 24),(R (R Z5351 u63 63) u127 127),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2150,Z6198,Z2150,Z2150⟩,⟨Z2942,Z6845,Z2942,Z2942⟩⟩,⟨⟨Z510,Z4771,(R Z7733 u104 104),Z510⟩,⟨Z1406,(R Z5534 u103 103),Z1406,Z1406⟩,⟨(R u60 Z2259 60),Z6358,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3319,(R Z7026 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z776,Z5062,Z776,Z776⟩,⟨(R u29 Z1505 29),Z5745,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6554,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3619,Z7210,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3994,(R (R Z7437 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R Z1040 u88 88),Z5247,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1834,Z6080,Z1834,Z1834⟩,⟨(R u49 Z2682 49),(R Z6771 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4470,(R Z7530 u64 64),(R Z348 u103 103)⟩,⟨Z1304,(R (R Z5407 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2182,Z6240,Z2182,Z2182⟩,⟨(R Z2995 u124 124),(R Z6861 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z559 u76 76),Z4800,(R Z7770 u104 104),(R Z559 u76 76)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5580 u63 63) u127 127),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2314 109),Z6396,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3375,(R (R Z7075 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z922,Z5100,Z922,Z922⟩,⟨Z1553,(R Z5826 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2506 113),Z6588,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3689,(R Z7269 u104 104),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,Z7311,(R u65 Z29 65)⟩,⟨Z970,(R (R Z5147 u63 63) u127 127),Z970,Z970⟩,⟨(R (R Z1656 u80 80) u88 88),Z5974,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),Z6636,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4194,(R (R Z7457 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1140,Z5296,Z1140,Z1140⟩,⟨(R (R u102 Z1974 102) u104 104),Z6130,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u120 (R u102 Z2774 102) 120),Z6799,(R u120 (R u102 Z2774 102) 120),(R u120 (R u102 Z2774 102) 120)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4643 u103 103),(R (R Z7611 u64 64) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1348,(R Z5456 u103 103),Z1348,Z1348⟩,⟨Z2221,(R (R Z6296 u16 16) u80 80),Z2221,Z2221⟩,⟨(R u60 Z3066 60),(R (R Z6932 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4830 u103 103),(R (R Z7811 u64 64) u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1471 29),Z5645,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2339 45),(R Z6446 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3464,Z7124,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,Z7383,(R u65 Z64 65)⟩,⟨(R u24 Z995 24),Z5196,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1762 u100 100),Z6014,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2576 49),Z6692,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z284,Z4318,(R (R (R Z7473 u16 16) u64 64) u80 80),Z284⟩,⟨(R Z1195 u88 88),Z5329,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2055 u56 56),Z6172,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 Z2877 120),Z6830,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z478,Z4753,Z7703,Z478⟩,⟨Z1384,Z5497,Z1384,Z1384⟩,⟨(R u12 Z2246 12),(R (R Z6326 u16 16) u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3195,Z6983,Z3195,Z3195⟩⟩,⟨⟨Z724,(R (R (R Z4867 u63 63) u100 100) u127 127),Z724,Z724⟩,⟨(R u93 Z1493 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z6528,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3566,(R (R Z7188 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R (R Z7414 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1018,(R Z5225 u100 100),Z1018,Z1018⟩,⟨Z1822,Z6052,Z1822,Z1822⟩,⟨(R u113 Z2614 113),Z6742,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z320,Z4414,Z7494,Z320⟩,⟨(R (R u24 Z1223 24) u56 56),Z5358,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2157,Z6208,Z2157,Z2157⟩,⟨(R u60 Z2959 60),Z6849,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4783 u63 63) u127 127),(R Z7740 u64 64),(R u12 Z518 12)⟩,⟨Z1410,Z5540,Z1410,Z1410⟩,⟨Z2269,Z6366,Z2269,Z2269⟩,⟨Z3333,(R (R Z7053 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5068,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6562,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3635,Z7243,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4030,(R (R Z7441 u16 16) u80 80),(R u12 Z158 12)⟩,⟨(R u93 Z1070 93),(R Z5258 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,Z6090,Z1838,Z1838⟩,⟨(R u113 Z2720 113),(R Z6778 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4511 u63 63) u127 127),Z7536,(R Z352 u103 103)⟩,⟨Z1323,Z5418,Z1323,Z1323⟩,⟨Z2187,Z6252,Z2187,Z2187⟩,⟨(R u60 Z3009 60),Z6865,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z563 u76 76),Z4806,(R Z7774 u104 104),(R Z563 u76 76)⟩,⟨(R u60 Z1428 60),Z5593,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2318 109),Z6412,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3390,(R (R Z7079 u16 16) u80 80),Z3390,Z3390⟩⟩,⟨⟨Z927,Z5113,Z927,Z927⟩,⟨(R u29 Z1564 29),Z5841,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z6596,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3708,Z7280,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R (R Z7294 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z934,Z5121,Z934,Z934⟩,⟨(R u93 Z1582 93),(R (R Z5856 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),(R Z6608 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z179,Z4126,(R (R Z7446 u16 16) u80 80),Z179⟩,⟨Z1091,(R (R Z5267 u63 63) u127 127),Z1091,Z1091⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6102,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z6784 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R u24 Z359 24),Z4546,(R Z7556 u64 64),(R u24 Z359 24)⟩,⟨Z1333,Z5426,Z1333,Z1333⟩,⟨Z2203,(R Z6262 u104 104),Z2203,Z2203⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6873 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z574 12),Z4815,(R Z7781 u64 64),(R u12 Z574 12)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5603,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2323 109),Z6422,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3434,Z7085,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,Z7323,(R u1 Z37 1)⟩,⟨Z983,(R (R (R Z5171 u63 63) u103 103) u127 127),Z983,Z983⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5988,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),Z6656,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z258,Z4246,(R (R (R Z7462 u16 16) u80 80) u104 104),Z258⟩,⟨Z1146,(R (R Z5306 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1987,Z6142,Z1987,Z1987⟩,⟨(R u102 Z2780 102),Z6804,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4670 u63 63) u127 127),Z7620,(R u65 Z434 65)⟩,⟨Z1356,(R (R Z5465 u100 100) u103 103),Z1356,Z1356⟩,⟨Z2233,(R (R Z6309 u16 16) u80 80),Z2233,Z2233⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z6938 u16 16) u80 80) u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z671,Z4844,(R Z7822 u64 64),Z671⟩,⟨(R u29 Z1479 29),Z5656,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6502 u104 104),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3495,(R Z7144 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,(R (R Z7402 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u24 Z1000 24),Z5203,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1789,Z6024,Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R Z6710 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u102 Z289 102),Z4348,(R (R Z7480 u16 16) u80 80),(R u102 Z289 102)⟩,⟨Z1200,Z5335,Z1200,Z1200⟩,⟨(R u109 Z2115 109),Z6180,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2893,(R Z6838 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z503,(R Z4760 u103 103),(R Z7710 u104 104),Z503⟩,⟨Z1391,(R (R Z5520 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u12 Z2251 12),(R (R Z6340 u16 16) u80 80),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3209,Z7004,Z3209,Z3209⟩⟩,⟨⟨Z750,(R (R Z4893 u63 63) u127 127),Z750,Z750⟩,⟨(R u93 Z1498 93),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6538 u104 104),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3591,(R (R Z7195 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R (R Z7419 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1029,(R (R Z5234 u63 63) u127 127),Z1029,Z1029⟩,⟨Z1827,Z6066,Z1827,Z1827⟩,⟨Z2628,(R Z6756 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z329,Z4426,(R Z7500 u64 64),Z329⟩,⟨(R u29 Z1255 29),(R Z5376 u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2164,Z6220,Z2164,Z2164⟩,⟨Z2982,Z6854,Z2982,Z2982⟩⟩,⟨⟨Z550,(R Z4789 u100 100),(R Z7745 u104 104),Z550⟩,⟨Z1415,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1415,Z1415⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z6380,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3351,(R Z7067 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z904,Z5081,Z904,Z904⟩,⟨(R u93 Z1530 93),(R Z5777 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),(R Z6572 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3645,Z7251,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R (R (R Z7299 u16 16) u80 80) u104 104),(R u65 Z21 65)⟩,⟨Z958,Z5127,Z958,Z958⟩,⟨Z1606,Z5956,Z1606,Z1606⟩,⟨Z2522,(R Z6618 u104 104),Z2522,Z2522⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4150 u100 100),(R (R Z7450 u16 16) u80 80),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1107 24),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u102 Z1960 102),(R (R Z6112 u16 16) u80 80),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u120 (R u102 Z2763 102) 120),(R (R Z6788 u16 16) u80 80),(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩⟩,⟨⟨Z366,(R (R Z4558 u100 100) u103 103),Z7586,Z366⟩,⟨Z1341,(R Z5433 u100 100),Z1341,Z1341⟩,⟨Z2212,Z6272,Z2212,Z2212⟩,⟨(R Z3051 u127 127),(R Z6880 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u12 Z581 12),Z4820,(R Z7795 u64 64),(R u12 Z581 12)⟩,⟨Z1450,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1450,Z1450⟩,⟨(R u109 Z2328 109),Z6432,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,Z7092,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,Z7347,(R u1 Z41 1)⟩,⟨Z988,Z5181,Z988,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5996,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),Z6664,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z273 u38 38),Z4254,(R (R (R Z7466 u16 16) u80 80) u104 104),(R Z273 u38 38)⟩,⟨(R u24 Z1155 24),Z5316,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2003,Z6154,Z2003,Z2003⟩,⟨(R (R Z2812 u56 56) u63 63),(R Z6810 u104 104),(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4702,Z7690,(R u65 Z447 65)⟩,⟨Z1360,(R Z5481 u103 103),Z1360,Z1360⟩,⟨Z2238,(R (R Z6316 u16 16) u80 80),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6944 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z696,Z4852,Z7834,Z696⟩,⟨(R u93 Z1486 93),(R (R Z5664 u100 100) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6512,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3501,Z7154,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R (R Z7406 u16 16) u80 80),Z88⟩,⟨Z1004,Z5211,Z1004,Z1004⟩,⟨(R (R Z1813 u100 100) u103 103),Z6036,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2591 49),Z6726,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4366 u63 63) u127 127),(R (R Z7484 u16 16) u80 80),(R u102 Z293 102)⟩,⟨(R u24 Z1206 24),Z5345,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2128 109),Z6192,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2928 113),Z6842,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4768,Z7716,(R Z507 u76 76)⟩,⟨Z1395,Z5526,Z1395,Z1395⟩,⟨(R u60 Z2256 60),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u120 Z3310 120),(R (R Z7015 u64 64) u104 104),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z772 u80 80),Z5059,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5737 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6546,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3615,(R (R Z7199 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3986,(R (R Z7434 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z1036 u88 88),Z5242,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1831,Z6074,Z1831,Z1831⟩,⟨(R u120 Z2661 120),(R (R Z6764 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z340,Z4462,Z7517,Z340⟩,⟨(R u93 Z1292 93),(R (R (R Z5396 u63 63) u103 103) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2176,(R (R Z6235 u16 16) u80 80),Z2176,Z2176⟩,⟨Z2992,(R Z6858 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z556,Z4797,(R Z7758 u64 64),Z556⟩,⟨(R u60 Z1420 60),Z5570,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2302 45),Z6390,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3359,(R (R Z7072 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z908,(R Z5092 u100 100),Z908,Z908⟩,⟨(R u93 Z1534 93),(R Z5817 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2497 49),Z6580,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3656,Z7262,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,Z7307,(R u65 Z26 65)⟩,⟨Z967,Z5142,Z967,Z967⟩,⟨(R (R Z1653 u80 80) u88 88),Z5968,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4186 u63 63) u127 127),(R (R Z7454 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1128,(R Z5290 u103 103),Z1128,Z1128⟩,⟨(R (R u102 Z1971 102) u104 104),Z6120,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u120 Z2771 120),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z380,(R (R (R Z4588 u63 63) u100 100) u127 127),(R Z7597 u104 104),Z380⟩,⟨Z1345,(R (R Z5442 u63 63) u127 127),Z1345,Z1345⟩,⟨Z2218,Z6288,Z2218,Z2218⟩,⟨(R u60 Z3060 60),(R (R Z6902 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4826,(R (R Z7802 u64 64) u104 104),(R (R u12 Z590 12) u16 16)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z5637 u63 63) u127 127),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2333 45),Z6440,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3460,(R Z7120 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R Z7369 u64 64),(R u1 Z45 1)⟩,⟨Z992,Z5193,Z992,Z992⟩,⟨(R Z1737 u38 38),Z6006,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2558 113),Z6676,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z281,(R (R Z4310 u63 63) u127 127),(R (R Z7470 u16 16) u80 80),Z281⟩,⟨Z1187,Z5322,Z1187,Z1187⟩,⟨Z2048,Z6164,Z2048,Z2048⟩,⟨(R u120 Z2867 120),Z6815,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4730 u63 63) u127 127),Z7698,(R u12 Z471 12)⟩,⟨Z1375,Z5489,Z1375,Z1375⟩,⟨Z2242,(R (R Z6322 u16 16) u80 80),Z2242,Z2242⟩,⟨(R Z3181 u64 64),(R Z6951 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4860 u100 100) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1490 93),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2384 45),Z6522,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3546,(R Z7162 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨(R u24 Z1008 24),(R (R Z5221 u63 63) u127 127),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1819,Z6046,Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z6735,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z309,(R Z4382 u100 100),(R (R (R Z7488 u16 16) u64 64) u80 80),Z309⟩,⟨(R u24 Z1213 24),Z5352,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2151,Z6200,Z2151,Z2151⟩,⟨Z2946,Z6846,Z2946,Z2946⟩⟩,⟨⟨(R Z511 u76 76),Z4772,Z7734,(R Z511 u76 76)⟩,⟨Z1407,Z5535,Z1407,Z1407⟩,⟨(R u12 Z2260 12),Z6360,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3320,(R Z7035 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5065 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),(R (R Z5746 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2467,Z6556,Z2467,Z2467⟩,⟨Z3620,Z7238,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3998,(R (R Z7438 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z1041 u88 88),(R Z5248 u100 100),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1835,Z6084,Z1835,Z1835⟩,⟨(R u113 Z2708 113),Z6772,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4476 u100 100),Z7532,(R Z349 u103 103)⟩,⟨Z1307,Z5410,Z1307,Z1307⟩,⟨Z2183,Z6242,Z2183,Z2183⟩,⟨(R Z2996 u124 124),(R (R Z6862 u64 64) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),Z4802,(R Z7771 u104 104),(R Z560 u76 76)⟩,⟨(R u12 Z1425 12),(R (R Z5586 u63 63) u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2315 109),(R Z6398 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3382,(R (R Z7076 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z923,(R (R Z5101 u63 63) u127 127),Z923,Z923⟩,⟨(R u29 Z1554 29),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),Z6590,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3690,(R (R Z7271 u64 64) u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3760,Z7313,(R u65 Z31 65)⟩,⟨Z972,(R (R Z5149 u100 100) u103 103),Z972,Z972⟩,⟨(R (R Z1657 u80 80) u88 88),Z5976,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),Z6638,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4203,(R (R Z7458 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R Z1142 u88 88),(R (R Z5297 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u102 Z1975 102),Z6134,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u120 Z2775 120),Z6800,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z4646 u63 63) u103 103) u127 127),Z7612,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1349,Z5458,Z1349,Z1349⟩,⟨Z2222,(R (R Z6298 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u60 Z3067 60),(R (R Z6933 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4831,(R (R Z7816 u64 64) u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1472 29),(R (R Z5646 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2356 109),Z6494,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3467,Z7126,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R Z7387 u64 64),(R u65 Z65 65)⟩,⟨(R u24 Z996 24),Z5197,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1765,Z6016,Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z6694,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z285,Z4322,(R (R Z7474 u16 16) u80 80),Z285⟩,⟨(R Z1196 u88 88),(R Z5330 u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2056 u38 38) u56 56),(R (R Z6173 u16 16) u80 80),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6831 u104 104),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z491,Z4754,(R Z7704 u64 64),Z491⟩,⟨Z1385,(R (R Z5498 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2247,(R (R Z6328 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3205,Z6986,Z3205,Z3205⟩⟩,⟨⟨(R Z745 u16 16),(R Z4881 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2397 45),(R Z6530 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3570,(R (R Z7189 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u1 Z102 1)⟩,⟨Z1019,(R Z5227 u103 103),Z1019,Z1019⟩,⟨Z1823,Z6058,Z1823,Z1823⟩,⟨(R u113 Z2615 113),Z6743,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z321,(R (R Z4418 u63 63) u127 127),Z7495,Z321⟩,⟨(R (R u24 Z1224 24) u56 56),Z5368,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2158,Z6210,Z2158,Z2158⟩,⟨(R u60 Z2962 60),Z6850,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u12 Z519 12),Z4784,(R Z7741 u104 104),(R u12 Z519 12)⟩,⟨Z1411,(R (R Z5541 u63 63) u127 127),Z1411,Z1411⟩,⟨(R (R Z2290 u76 76) u100 100),Z6368,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3335,Z7054,Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5071,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1510 29),(R Z5769 u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2484 u80 80),Z6564,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3639,Z7245,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4042,(R (R Z7442 u16 16) u80 80),(R u12 Z159 12)⟩,⟨(R u93 Z1076 93),(R Z5260 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1840,Z6092,Z1840,Z1840⟩,⟨Z2731,(R (R Z6779 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z353,(R (R Z4512 u63 63) u127 127),(R Z7538 u64 64),Z353⟩,⟨Z1327,Z5420,Z1327,Z1327⟩,⟨Z2189,Z6254,Z2189,Z2189⟩,⟨(R Z3025 u63 63),(R Z6868 u64 64),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u12 Z567 12),Z4808,(R (R Z7775 u64 64) u104 104),(R u12 Z567 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z5597 u63 63) u127 127),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2319 109),Z6414,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3393,(R (R Z7080 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z930,(R (R Z5114 u63 63) u127 127),Z930,Z930⟩,⟨(R u29 Z1565 29),(R (R Z5842 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),(R Z6598 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3710,(R Z7282 u64 64),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R (R Z7296 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z936,Z5122,Z936,Z936⟩,⟨(R u93 Z1590 93),(R (R Z5862 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),(R Z6612 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z188 u76 76),Z4130,(R (R Z7447 u16 16) u80 80),(R Z188 u76 76)⟩,⟨Z1095,(R (R Z5269 u100 100) u103 103),Z1095,Z1095⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6106,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R (R Z2758 u38 38) u56 56),(R (R (R Z6785 u16 16) u80 80) u104 104),(R (R Z2758 u38 38) u56 56),(R (R Z2758 u38 38) u56 56)⟩⟩,⟨⟨Z360,Z4547,(R Z7565 u64 64),Z360⟩,⟨Z1335,Z5429,Z1335,Z1335⟩,⟨Z2209,Z6266,Z2209,Z2209⟩,⟨(R (R Z3048 u124 124) u127 127),Z6874,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4816 u100 100),Z7782,(R u12 Z575 12)⟩,⟨Z1440,Z5606,Z1440,Z1440⟩,⟨(R u109 Z2324 109),Z6424,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3437,Z7086,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3769,Z7344,(R u1 Z38 1)⟩,⟨Z984,Z5173,Z984,Z984⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5990,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),Z6658,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z261,Z4247,(R (R (R Z7463 u16 16) u80 80) u104 104),Z261⟩,⟨(R Z1147 u88 88),(R (R Z5312 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1996,Z6146,Z1996,Z1996⟩,⟨Z2787,(R Z6805 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4671 u63 63) u127 127),(R Z7622 u64 64),(R u65 Z440 65)⟩,⟨Z1357,(R Z5466 u100 100),Z1357,Z1357⟩,⟨Z2235,(R (R Z6310 u16 16) u80 80),Z2235,Z2235⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z6940 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4848 u63 63) u127 127),(R Z7829 u64 64),(R Z692 u16 16)⟩,⟨(R u29 Z1483 29),Z5658,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2361 109),(R Z6504 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3496,(R Z7145 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u65 Z70 65)⟩,⟨(R u24 Z1001 24),Z5206,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1791,(R Z6026 u64 64),Z1791,Z1791⟩,⟨(R u49 Z2588 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z290,Z4350,(R (R Z7481 u16 16) u80 80),Z290⟩,⟨(R u24 Z1202 24),(R (R Z5339 u63 63) u127 127),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2116 109),Z6182,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),Z6839,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z504,Z4761,(R (R Z7711 u64 64) u104 104),Z504⟩,⟨Z1392,Z5521,Z1392,Z1392⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R Z6342 u16 16) u80 80),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u120 Z3304 120),Z7006,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z767,(R (R Z4897 u63 63) u127 127),Z767,Z767⟩,⟨(R u93 Z1499 93),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,(R Z6540 u104 104),Z2435,Z2435⟩,⟨Z3593,(R (R Z7196 u16 16) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R (R Z7420 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1030,(R Z5237 u100 100),Z1030,Z1030⟩,⟨Z1828,Z6068,Z1828,Z1828⟩,⟨(R u60 Z2642 60),Z6758,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z331,(R Z4430 u100 100),Z7512,Z331⟩,⟨(R u93 Z1281 93),(R Z5380 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2166,Z6224,Z2166,Z2166⟩,⟨Z2989,(R Z6855 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z551,(R Z4791 u103 103),(R Z7746 u104 104),Z551⟩,⟨(R u12 Z1416 12),(R Z5560 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2297 45),Z6384,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3352,(R (R Z7068 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z905,Z5083,Z905,Z905⟩,⟨(R u93 Z1531 93),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2491 49),Z6574,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3649,(R Z7256 u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R (R Z7300 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z959,(R (R Z5137 u63 63) u127 127),Z959,Z959⟩,⟨(R (R Z1629 u16 16) u64 64),Z5958,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6620 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4162,(R (R Z7451 u16 16) u80 80),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1108 24),(R Z5285 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u102 Z1967 102),Z6114,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u120 Z2764 120),(R (R Z6789 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4560 u100 100) u103 103),Z7588,(R u24 Z369 24)⟩,⟨Z1342,Z5436,Z1342,Z1342⟩,⟨Z2213,Z6280,Z2213,Z2213⟩,⟨(R u60 Z3054 60),(R Z6882 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u12 Z585 12),Z4821,(R Z7796 u64 64),(R u12 Z585 12)⟩,⟨(R Z1460 u76 76),(R (R (R Z5631 u63 63) u103 103) u127 127),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2329,Z6434,Z2329,Z2329⟩,⟨Z3454,Z7093,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,Z7351,(R u1 Z42 1)⟩,⟨Z989,(R (R Z5182 u63 63) u127 127),Z989,Z989⟩,⟨Z1712,(R Z5998 u104 104),Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z6666,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z275,Z4262,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z275⟩,⟨(R u24 Z1158 24),(R Z5317 u100 100),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2035,Z6156,Z2035,Z2035⟩,⟨(R u120 Z2817 120),Z6811,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z455,(R (R Z4705 u63 63) u127 127),Z7691,Z455⟩,⟨Z1368,(R Z5482 u103 103),Z1368,Z1368⟩,⟨Z2239,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2239,Z2239⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z714,Z4854,(R Z7841 u64 64),Z714⟩,⟨(R u93 Z1487 93),(R Z5666 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2365 109),Z6516,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3505,Z7156,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R (R Z7407 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1005,(R Z5214 u103 103),Z1005,Z1005⟩,⟨(R (R Z1814 u100 100) u103 103),Z6038,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2602 113),(R Z6730 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z294,(R (R Z4367 u63 63) u127 127),(R (R (R Z7485 u16 16) u64 64) u80 80),Z294⟩,⟨(R u24 Z1207 24),Z5347,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2133,Z6194,Z2133,Z2133⟩,⟨(R u113 Z2933 113),Z6843,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z508 u76 76),Z4769,(R Z7722 u64 64),(R Z508 u76 76)⟩,⟨Z1396,Z5527,Z1396,Z1396⟩,⟨(R u12 Z2257 12),Z6350,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7022,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),Z5060,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1503 29),Z5738,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6548,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3616,(R (R Z7200 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3990,(R (R Z7435 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z1037 u88 88),Z5245,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1832,Z6076,Z1832,Z1832⟩,⟨(R u120 Z2667 120),Z6766,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z343,(R (R Z4466 u63 63) u127 127),Z7522,Z343⟩,⟨(R u93 Z1293 93),Z5401,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2177,(R (R Z6236 u16 16) u80 80),Z2177,Z2177⟩,⟨(R Z2993 u124 124),(R Z6859 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z557,(R (R Z4798 u63 63) u127 127),(R Z7765 u64 64),Z557⟩,⟨(R u12 Z1421 12),(R (R Z5571 u63 63) u127 127),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2312 45),Z6392,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3372,(R (R Z7073 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z920,(R Z5094 u103 103),Z920,Z920⟩,⟨(R u93 Z1535 93),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2502 49),Z6584,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3680,(R Z7264 u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,Z7309,(R u65 Z27 65)⟩,⟨Z968,Z5143,Z968,Z968⟩,⟨(R Z1654 u88 88),(R (R Z5970 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2527 49),Z6630,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4187 u63 63) u127 127),(R (R Z7455 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1131,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1131,Z1131⟩,⟨(R (R u102 Z1972 102) u104 104),Z6126,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u120 (R u102 Z2772 102) 120),Z6796,(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4623 u103 103),(R Z7604 u64 64),(R (R Z400 u80 80) u88 88)⟩,⟨Z1346,Z5443,Z1346,Z1346⟩,⟨Z2219,(R Z6290 u64 64),Z2219,Z2219⟩,⟨(R u60 Z3061 60),(R (R Z6917 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4827,(R Z7803 u104 104),(R (R u12 Z591 12) u16 16)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5638,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2335 45),Z6442,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3462,Z7121,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R Z7370 u104 104),(R u65 Z62 65)⟩,⟨Z993,Z5194,Z993,Z993⟩,⟨(R u102 Z1755 102),Z6008,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2574,Z6680,Z2574,Z2574⟩⟩,⟨⟨(R u102 Z282 102),Z4314,(R (R Z7471 u16 16) u80 80),(R u102 Z282 102)⟩,⟨Z1190,(R (R Z5326 u63 63) u127 127),Z1190,Z1190⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6166 u64 64),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u120 Z2868 120),(R Z6817 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4731 u63 63) u127 127),Z7699,(R u12 Z472 12)⟩,⟨Z1380,Z5492,Z1380,Z1380⟩,⟨Z2243,(R (R Z6323 u16 16) u80 80),Z2243,Z2243⟩,⟨(R Z3182 u64 64),Z6956,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4861 u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5692 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),Z6524,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3547,(R (R Z7173 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3864,(R (R Z7412 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1009,Z5223,Z1009,Z1009⟩,⟨Z1820,Z6048,Z1820,Z1820⟩,⟨(R u113 Z2612 113),Z6737,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z310,(R Z4390 u103 103),Z7490,Z310⟩,⟨(R u24 Z1215 24),(R Z5353 u100 100),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2152,(R Z6202 u104 104),Z2152,Z2152⟩,⟨(R u60 Z2947 60),(R Z6847 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z512,Z4773,Z7738,Z512⟩,⟨Z1408,Z5536,Z1408,Z1408⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6362,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3327,(R (R Z7038 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5066,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),(R (R Z5752 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2473,Z6558,Z2473,Z2473⟩,⟨Z3632,Z7239,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z139,Z4006,(R (R Z7439 u16 16) u80 80),Z139⟩,⟨Z1042,Z5253,Z1042,Z1042⟩,⟨Z1836,Z6086,Z1836,Z1836⟩,⟨(R u113 Z2714 113),Z6773,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4487,Z7533,(R Z350 u103 103)⟩,⟨Z1321,(R (R Z5411 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2184,Z6244,Z2184,Z2184⟩,⟨(R Z2998 u124 124),Z6863,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4803 u100 100),(R Z7772 u104 104),(R Z561 u76 76)⟩,⟨(R u60 Z1426 60),Z5587,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2316 109),Z6408,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3384,(R (R Z7077 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z924,Z5104,Z924,Z924⟩,⟨(R u29 Z1555 29),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z6592,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3691,Z7275,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3761,Z7314,(R u65 Z34 65)⟩,⟨Z979,(R Z5150 u100 100),Z979,Z979⟩,⟨(R (R Z1658 u80 80) u88 88),Z5978,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z6640,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,Z4207,(R (R Z7459 u16 16) u80 80),Z244⟩,⟨(R Z1143 u88 88),Z5298,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6136,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u120 (R u102 Z2776 102) 120),Z6801,(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z4647 u63 63) u103 103) u127 127),Z7615,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1353,Z5459,Z1353,Z1353⟩,⟨Z2223,(R (R Z6300 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u60 Z3068 60),(R (R Z6935 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4836,(R (R Z7817 u64 64) u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),(R (R Z5652 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6496,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3488,(R Z7136 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,(R (R Z7398 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z997,(R Z5198 u100 100),Z997,Z997⟩,⟨Z1770,Z6018,Z1770,Z1770⟩,⟨(R u49 Z2578 49),Z6696,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u102 Z286 102),Z4326,(R (R Z7476 u16 16) u80 80),(R u102 Z286 102)⟩,⟨(R Z1197 u88 88),(R Z5332 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2084 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z6832,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z492,Z4755,(R Z7705 u104 104),Z492⟩,⟨Z1388,(R (R Z5502 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u60 Z2248 60),(R (R Z6330 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3206,Z6987,Z3206,Z3206⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4882 u63 63) u103 103) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5707 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),(R Z6532 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3572,(R (R Z7191 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,(R (R Z7416 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1023,Z5228,Z1023,Z1023⟩,⟨Z1824,Z6060,Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R Z6747 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z323,(R (R Z4419 u63 63) u127 127),Z7496,Z323⟩,⟨(R (R u24 Z1226 24) u56 56),(R (R Z5372 u63 63) u127 127),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z2159,Z6212,Z2159,Z2159⟩,⟨Z2965,Z6851,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z522 12),Z4785,(R Z7742 u104 104),(R u12 Z522 12)⟩,⟨Z1412,(R (R Z5543 u100 100) u103 103),Z1412,Z1412⟩,⟨(R (R Z2291 u76 76) u124 124),Z6374,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3337,Z7059,Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5072 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5772 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6566 u64 64),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3641,(R Z7247 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4043,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u12 Z161 12)⟩,⟨(R u93 Z1077 93),Z5261,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1842,Z6094,Z1842,Z1842⟩,⟨Z2734,(R (R Z6780 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z354,(R Z4514 u100 100),Z7546,Z354⟩,⟨Z1328,(R Z5421 u100 100),Z1328,Z1328⟩,⟨Z2197,Z6256,Z2197,Z2197⟩,⟨Z3041,Z6869,Z3041,Z3041⟩⟩,⟨⟨(R u12 Z568 12),Z4811,Z7776,(R u12 Z568 12)⟩,⟨(R u12 Z1430 12),(R Z5598 u100 100),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2320 109),Z6416,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3399,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3399,Z3399⟩⟩,⟨⟨Z931,Z5116,Z931,Z931⟩,⟨(R u29 Z1567 29),Z5845,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),(R Z6602 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3715,Z7284,Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36614 ok36614)
