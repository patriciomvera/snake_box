import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s32536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 57349) (lf 57349)) (node (lf 26941055131685) (lf 1144013271063314484) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217821732469624815622) (lf 1008922871206674508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 9003083042754686468110) (lf 16040911015) (lf 16040911015))) (node (node (lf 9814001136676590682123) (lf 3375485) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 12953460911) (lf 7084369463003828371480) (lf 12953460911) (lf 12953460911)) (node (lf 7449665551) (lf 1130504671606538262) (lf 7449665551) (lf 7449665551)) (node (lf 1657385143260282928) (lf 9076861023945032040484) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 14295408773) (lf 864785690951942188) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 963864884029259820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12617969311018801217558) (lf 138001863344196) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 140753864818872) (lf 891820484265033796) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 303139) (lf 1144024264971190339) (lf 303139) (lf 303139)) (node (lf 1548469) (lf 9371846808334429126708) (lf 1548469) (lf 1548469)) (node (lf 1153045214564942032) (lf 891803990382395400) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457291) (lf 9076897092324469669996) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1597575) (lf 3473749) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 109960827076680) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874311) (lf 137998104625160) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 7305658333195195957270) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988677) (lf 83572547936280) (lf 11610988677) (lf 11610988677)) (node (lf 8929043885775664726162) (lf 9298059816646293913624) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15034097864) (lf 137999715860516) (lf 15034097864) (lf 15034097864)) (node (lf 13724904574675183108148) (lf 7305793455477668479024) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 819738705199775878) (lf 1008901980485607470) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639157) (lf 8264952088618760306734) (lf 12416639157) (lf 12416639157)) (node (lf 48934106603593) (lf 1130531063778312272) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304224719085) (lf 9076861041537218084932) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15369412773) (lf 1135024762163740739) (lf 15369412773) (lf 15369412773)) (node (lf 12953575607) (lf 7896107283534492270646) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 936856480001851400) (lf 1876131) (lf 1876131)) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060967) (lf 1135024763506229334) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147973) (lf 138005219033096) (lf 128106595147973) (lf 128106595147973)) (node (lf 138554371817644) (lf 1153030366324899862) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 114908697059469) (lf 117657408553027) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322573477) (lf 6641611587432091074604) (lf 134702322573477) (lf 134702322573477)) (node (lf 46734814781461) (lf 1130537658029604902) (lf 46734814781461) (lf 46734814781461)) (node (lf 65427854778423) (lf 1062946276331159600) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 48932092846103) (lf 864791194952532022) (lf 48932092846103) (lf 48932092846103)) (node (lf 1515673) (lf 9371810776238875213870) (lf 1515673) (lf 1515673)) (node (lf 1810643) (lf 140754334580840) (lf 1810643) (lf 1810643)) (node (lf 9445881521099733975230) (lf 9076861042636729712710) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 127005875364007) (lf 963853892805378072) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197728433) (lf 9298059838636526469184) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315693605) (lf 127550328864776) (lf 7315693605) (lf 7315693605)) (lf 3408175))) (node (node (node (lf 4764917767) (lf 3408241) (lf 4764917767) (lf 4764917767)) (node (lf 131403384938639) (lf 6715398552731947221016) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 1071934784895041550) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407344877742) (lf 7674638258362913259556) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220629) (lf 89620398833688) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 8264961094718503436332) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 140754334122032) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372058511608756486326) (lf 936849883469054008) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12349284502) (lf 954868679756505152) (lf 12349284502) (lf 12349284502)) (node (lf 1466539) (lf 9298122879135705120814) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 675621309442588680) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 1153055658985029712) (lf 3195139) (lf 3195139))) (node (node (lf 127555698213028) (lf 864786795630952494) (lf 127555698213028) (lf 127555698213028)) (node (lf 1613893) (lf 9372081002112122585152) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 882782498684698636) (lf 7449944167) (lf 7449944167)) (lf 3309881)))) (node (node (node (node (lf 155655) (lf 3440973) (lf 155655) (lf 155655)) (node (lf 33538393350181) (lf 954863186225037366) (lf 33538393350181) (lf 33538393350181)) (node (lf 127008023044231) (lf 1144031961552699468) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870068535266164902) (lf 7674584206371291693076) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624270987) (lf 3473789) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 9371765728147973521432) (lf 11879686289) (lf 11879686289)) (node (lf 1504262753647902734) (lf 137998776336406) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7852679219) (lf 1153030367398641702) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691192343) (lf 1008900885470511148) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 8265096202707324796972) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 1130537660042870852) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007731) (lf 1153030369411907652) (lf 1007731) (lf 1007731))) (node (node (lf 1368227) (lf 123156241842252) (lf 1368227) (lf 1368227)) (node (lf 2072765) (lf 1144013269854945332) (lf 2072765) (lf 2072765)) (node (lf 140752589668560) (lf 891809487940616200) (lf 140752589668560) (lf 140752589668560)) (lf 3195157))) (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 1135017066924834888) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 137999715434504) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 8560081966206000955414) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154239495) (lf 98966986424372) (lf 3154239495) (lf 3154239495)) (node (lf 29140480991253) (lf 1008889885857775640) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159329702032) (lf 1130537657895387172) (lf 123159329702032) (lf 123159329702032)) (node (lf 139104664576181) (lf 8707746005082144538672) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870386017198214) (lf 1144009971319988270) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416639129) (lf 7379517380278345973806) (lf 12416639129) (lf 12416639129)) (node (lf 48934106505241) (lf 138004279394392) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445872513899808129212) (lf 936857580050448454) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8412526040113556504708) (lf 1144037461594194016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325175) (lf 1135007169977614390) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 1071964470836232200) (lf 1892515) (lf 1892515)) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 91276186993368266130636814) (lf 1144052853481914492) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 127556839325892) (lf 1130494775330652172) (lf 127556839325892) (lf 127556839325892)) (node (lf 909419) (lf 9076734915458884042774) (lf 909419) (lf 909419))) (node (node (lf 114358941237388) (lf 138548129792067) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702591025301) (lf 8264925065921484406828) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610133) (lf 1130504673351368752) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114783987) (lf 8781695110963702595632) (lf 17114783987) (lf 17114783987))) (node (node (lf 31337759285257) (lf 100066497495094) (lf 31337759285257) (lf 31337759285257)) (node (lf 516147) (lf 9298059828740921819182) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 1130538762238869612) (lf 1827019) (lf 1827019)) (node (lf 141304359002337) (lf 1044949469739286608) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12416508069) (lf 783720902826508332) (lf 12416508069) (lf 12416508069)) (node (lf 1153027620231151800) (lf 1008911876090331200) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 1062977062656868360) (lf 15906709733) (lf 15906709733)) (lf 3244337))) (node (node (node (lf 13355835527) (lf 3195253) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715651726) (lf 7822203197156533583896) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947140) (lf 1130500273425743892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976937) (lf 7674728330355460833316) (lf 7449976937) (lf 7449976937))) (node (node (lf 83418980840614172431630340) (lf 1008889885857439768) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638307581975) (lf 7822284272944942678060) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098995421161226388) (lf 138001058037816) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249001705) (lf 1153035866164822072) (lf 17249001705) (lf 17249001705))) (node (node (lf 14765162636) (lf 1008911876090257472) (lf 14765162636) (lf 14765162636)) (node (lf 1548349) (lf 9372080992216517935150) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 140747420631048) (lf 16980353237) (lf 16980353237)) (node (lf 3318163) (lf 1071986461069115480) (lf 3318163) (lf 3318163))) (node (node (lf 3154485291) (lf 963865987433283630) (lf 3154485291) (lf 3154485291)) (node (lf 97926681079912863791333380) (lf 1135017065582264392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 8707655914397899292686) (lf 7986864231) (lf 7986864231)) (lf 3522875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 1144014370574942262) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 8265105231896812109908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908967) (lf 1153022669609173012) (lf 1908967) (lf 1908967))) (node (node (lf 42334217674757) (lf 3383707) (lf 42334217674757) (lf 42334217674757)) (node (lf 1466419) (lf 7896071238244798824472) (lf 1466419) (lf 1466419)) (node (lf 663629) (lf 1130537656955863062) (lf 663629) (lf 663629)) (node (lf 16443662547) (lf 9076861025044543668262) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832446984211) (lf 1144008874291871788) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737953542169) (lf 9298122878036193493036) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116066455) (lf 138001997561926) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 1153035866970128452) (lf 2056435) (lf 2056435))) (node (node (lf 29140078338053) (lf 139648916504652) (lf 29140078338053) (lf 29140078338053)) (node (lf 532543) (lf 9371954894725486215220) (lf 532543) (lf 532543)) (node (lf 827427) (lf 1062946276330831880) (lf 827427) (lf 827427)) (lf 3359007))) (node (node (node (lf 1409359877) (lf 3342681) (lf 1409359877) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 123154966773836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745221) (lf 138001863180296) (lf 57730333745221) (lf 57730333745221)) (node (lf 8389500973) (lf 1153018271696814102) (lf 8389500973) (lf 8389500973))) (node (node (lf 96216999387271) (lf 105562780491840) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864341) (lf 9298113859841822457880) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839151123) (lf 1130504672680280102) (lf 5839151123) (lf 5839151123)) (node (lf 16443547861) (lf 8560181059691454447664) (lf 16443547861) (lf 16443547861))) (node (node (lf 13745439023113) (lf 864790088998453300) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703129) (lf 9297978763947629002798) (lf 106115288703129) (lf 106115288703129)) (node (lf 12691760790363645214744) (lf 138005084799064) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1720444884832141374) (lf 1044943972181147718) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10847144907794593103878) (lf 774702708455473176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 35738222010417) (lf 9371909859828724056118) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990819) (lf 1044943972181000200) (lf 1990819) (lf 1990819)) (lf 3162411))) (node (node (node (lf 1006706695) (lf 3178857) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221931) (lf 7379472332187444281368) (lf 131403519221931) (lf 131403519221931)) (node (lf 630859) (lf 1130537656284774412) (lf 630859) (lf 630859)) (node (lf 909359) (lf 140747555405846) (lf 909359) (lf 909359))) (node (node (lf 1543675923) (lf 774708756306296856) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 810742496027377708) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 138000521166896) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783959) (lf 9076861030542101807152) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972893705) (lf 1135007172595253302) (lf 5972893705) (lf 5972893705)) (node (lf 11585104751533025017898) (lf 1008901980485681198) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056395) (lf 1130538762373087342) (lf 2056395) (lf 2056395)) (node (lf 141304358772929) (lf 8707908152260916215888) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15637880999) (lf 94567664287788) (lf 15637880999) (lf 15637880999)) (node (lf 565315) (lf 8265096213702441074752) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1099008059235991560) (lf 16443613413) (lf 16443613413)) (lf 3506485))) (node (node (node (lf 1188963496369373188) (lf 3211639) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35737416622125) (lf 9371729699350954491928) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939107644646129676) (lf 137998642118676) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449944113) (lf 936838888352776228) (lf 7449944113) (lf 7449944113))) (node (node (lf 117108257235091) (lf 1134990677303123992) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730988573316399126) (lf 9371810775139363586092) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426915254355) (lf 1130534360702631992) (lf 65426915254355) (lf 65426915254355)) (node (lf 17248985273) (lf 8707908139066776682552) (lf 17248985273) (lf 17248985273))) (node (node (lf 188431) (lf 1144019866924638272) (lf 188431) (lf 188431)) (node (lf 4094074925) (lf 7379562419573154644020) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 891795194289242120) (lf 17114603743) (lf 17114603743)) (node (lf 3547567) (lf 140753461166168) (lf 3547567) (lf 3547567))) (node (node (lf 11745468587) (lf 819754097892048948) (lf 11745468587) (lf 11745468587)) (node (lf 954873085387358340) (lf 9298113886230101524552) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7986798631) (lf 1153029266276384782) (lf 7986798631) (lf 7986798631)) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3539279) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651596) (lf 963875883037933632) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933166964805) (lf 9371954912317672259668) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908937) (lf 9076861015148939018260) (lf 1908937) (lf 1908937))) (node (node (lf 11610988683) (lf 3506559) (lf 11610988683) (lf 11610988683)) (node (lf 12148170899) (lf 900803493458673688) (lf 12148170899) (lf 12148170899)) (node (lf 5436448841) (lf 828752499644497956) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 828759094365454384) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118207768879251) (lf 864786796906020910) (lf 118207768879251) (lf 118207768879251)) (node (lf 1405158271937314840) (lf 9372080991117006307372) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1108003719927611542) (lf 1130537660177088582) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020088513050675347516) (lf 140750642413636) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10773348927598900822020) (lf 1135023662652096579) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8523341879) (lf 7822284278442500816950) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 1062950674377408520) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3473755) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 1008922874427998292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852041) (lf 138004279394312) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127590573) (lf 8707691947592964833302) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95667176464522) (lf 10939924556) (lf 95667176464522) (lf 95667176464522)) (node (lf 93091568025198314593337364) (lf 9371909843336049639448) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929188018558074372242) (lf 137999850078246) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298262528114529304756) (lf 8560226095687728234544) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3825410071) (lf 1008905283517022260) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 7822284274044454305838) (lf 12416622745) (lf 12416622745)) (node (lf 761931) (lf 1130533264412213352) (lf 761931) (lf 761931)) (node (lf 141304358887647) (lf 8707908146763358076998) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12282290311) (lf 864774701003046936) (lf 12282290311) (lf 12282290311)) (node (lf 106115691389105) (lf 900825483691229248) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852597349) (lf 114355115524104) (lf 7852597349) (lf 7852597349)) (lf 3457325))) (node (node (node (lf 1543626759) (lf 3342697) (lf 1543626759) (lf 1543626759)) (node (lf 131403519221903) (lf 8264916047727113371672) (lf 131403519221903) (lf 131403519221903)) (node (lf 614411) (lf 882783600545136654) (lf 614411) (lf 614411)) (node (lf 140203773485231) (lf 9076861016248450646038) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161191059) (lf 819744752580083736) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 9371756731943835041836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 1071953476592713776) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577650871) (lf 1153029269094957112) (lf 16577650871) (lf 16577650871))) (node (node (lf 101165338640532) (lf 900825483422752832) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056381) (lf 8265096203806836424750) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 140754334695542) (lf 6510321741) (lf 6510321741)) (node (lf 17248821441) (lf 9003074071839315427408) (lf 17248821441) (lf 17248821441))) (node (node (lf 15637881009) (lf 1135001673762045996) (lf 15637881009) (lf 15637881009)) (node (lf 1614019) (lf 9298122889031309770816) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 6493929530858903093260) (lf 16443547813) (lf 16443547813)) (lf 3506487))) (node (node (node (lf 1188989885655097350) (lf 3342711) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1369129474381430828) (lf 7822230218754297856024) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5436399631) (lf 140754333892628) (lf 5436399631) (lf 5436399631)) (node (lf 7315529777) (lf 9002947946860493013028) (lf 7315529777) (lf 7315529777))) (node (node (lf 12147957909) (lf 810742501865848876) (lf 12147957909) (lf 12147957909)) (node (lf 135801968418983) (lf 8265042159511796252716) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254295) (lf 891820486613844036) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153056760913526968) (lf 1153051259327840312) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 794689) (lf 1008916280780783688) (lf 794689) (lf 794689)) (node (lf 12953559213) (lf 9298023803242437673012) (lf 12953559213) (lf 12953559213)) (node (lf 6510288977) (lf 1071939182068416520) (lf 6510288977) (lf 6510288977)) (node (lf 3227913) (lf 1153051262549065832) (lf 3227913) (lf 3227913))) (node (node (lf 15772016811) (lf 954862086713409588) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 9298167929425630068808) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 140747018534926) (lf 15638257863) (lf 15638257863)) (lf 3293509))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 864791193677463606) (lf 26941055131661) (lf 26941055131661)) (node (lf 127008023060679) (lf 1135023662652096588) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 1153052356020912142) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 11879702673) (lf 819738700165857304) (lf 11879702673) (lf 11879702673)) (node (lf 1504262754050588742) (lf 882787998591647766) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1657385142991847472) (lf 1153051257985663012) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 14295670933) (lf 94568939356204) (lf 14295670933) (lf 14295670933)) (node (lf 9076626847213796245654) (lf 1008900880974053420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104419557713788950) (lf 1130531062973005892) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056315) (lf 8560181070686570725444) (lf 2056315) (lf 2056315))) (node (node (lf 319523) (lf 1144024269602144328) (lf 319523) (lf 319523)) (node (lf 16980091061) (lf 954862082686812212) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095056) (lf 140748628738056) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195149) (lf 1153055660864077932) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 954873081829687368) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120453641) (lf 137998238859272) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 8707610882799672016918) (lf 15906726091) (lf 15906726091))) (node (node (lf 774698310208405636) (lf 94568939913260) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1482805) (lf 9371846792941266337816) (lf 1482805) (lf 1482805)) (node (lf 14027391120) (lf 1130531060825522212) (lf 14027391120) (lf 14027391120)) (node (lf 16980549875) (lf 7674728336952530599984) (lf 16980549875) (lf 16980549875))) (node (node (lf 963853893275631750) (lf 1135002774548742190) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953526455) (lf 9297969756748374245422) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603545) (lf 1130533262801600592) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445872513900345131228) (lf 1153051260133146692) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15369281669) (lf 1144031961552699459) (lf 15369281669) (lf 15369281669)) (node (lf 12953575599) (lf 8265042165009354391606) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 107758045659144) (lf 1925351) (lf 1925351)) (lf 3260709))) (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (node (lf 25841409253391) (lf 1144031962760986710) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035271) (lf 17180876808) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413930598572) (lf 936831191771381782) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 114910844559503) (lf 123156242235488) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702322573461) (lf 7379481350381815316524) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133264076869) (lf 1130538757541249062) (lf 51133264076869) (lf 51133264076869)) (node (lf 13798732086116386390102) (lf 1071953475720118320) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1677893641) (lf 864791188510081078) (lf 1677893641) (lf 1677893641)) (node (lf 516157) (lf 900815588086579246) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 1130534364192292972) (lf 1810635) (lf 1810635)) (node (lf 9445881521099197104318) (lf 1153051260267364422) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127005875298439) (lf 1008889889079164952) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197695665) (lf 9371846814931498893376) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564549) (lf 129749620555784) (lf 7852564549) (lf 7852564549)) (lf 3457327))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (node (lf 7010555477762724118670) (lf 7084333434206809341976) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551710733) (lf 1130534357884059662) (lf 59928551710733) (lf 59928551710733)) (node (lf 139654017663150) (lf 8707655926492527198244) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 46732801155093) (lf 83567984533528) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508519) (lf 9297978762848117375020) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364932) (lf 882806690289319992) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249001717) (lf 8560226100085774745656) (lf 17249001717) (lf 17249001717))) (node (node (lf 12349284500) (lf 963875879145463872) (lf 12349284500) (lf 12349284500)) (node (lf 2056371) (lf 9371909855430677545006) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 828743699054886920) (lf 15101305045) (lf 15101305045)) (node (lf 3219847) (lf 1062977062656868440) (lf 3219847) (lf 3219847))) (node (node (lf 127555698294950) (lf 900815592649981998) (lf 127555698294950) (lf 127555698294950)) (node (lf 46734412161093) (lf 954873077803089992) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986815079) (lf 9076861010750892507148) (lf 7986815079) (lf 7986815079)) (lf 3359035)))) (node (node (node (node (lf 548871) (lf 3457357) (lf 548871) (lf 548871)) (node (lf 26941055082509) (lf 963870385479794742) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575462789314) (lf 1135030259721961548) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908841) (lf 8707655917696434176020) (lf 1908841) (lf 1908841))) (node (node (lf 909820592747806859) (lf 3506557) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 106114751766673) (lf 7379562404179991855128) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712209) (lf 1130531059885998102) (lf 1712209) (lf 1712209)) (node (lf 7986896947) (lf 8707800042780114944038) (lf 7986896947) (lf 7986896947))) (node (node (lf 5838675991) (lf 1008900880973979692) (lf 5838675991) (lf 5838675991)) (node (lf 35737953558581) (lf 9298113870836938735660) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 1130538759554515012) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007723) (lf 936856480538820676) (lf 1007723) (lf 1007723))) (node (node (lf 1400995) (lf 123151745384515) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 8265096207105371308084) (lf 1564735) (lf 1564735)) (node (lf 140752589652176) (lf 936845484885409800) (lf 140752589652176) (lf 140752589652176)) (lf 3277077))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 1144024266179592264) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933703852101) (lf 137999849668616) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234301610) (lf 8707655918795945803798) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 122887) (lf 98965710725172) (lf 122887) (lf 122887)) (node (lf 64324987412517) (lf 1134990677303197720) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 1130538757407031332) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 8781532981377116962864) (lf 16980549861) (lf 16980549861))) (node (node (lf 963870385950048390) (lf 1144021519413788718) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515703) (lf 819750794793762862) (lf 1515703) (lf 1515703)) (node (lf 53332287332425) (lf 129750627352664) (lf 53332287332425) (lf 53332287332425)) (node (lf 9335178535360133824700) (lf 8560226107782356140102) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1368103) (lf 1144037459110920259) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 1144014369366573110) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 140750642249736) (lf 1990891) (lf 1990891)) (lf 3260711))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122169894) (lf 6420241640352802766872) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 127557309112518) (lf 1130531059214909452) (lf 127557309112518) (lf 127557309112518)) (node (lf 909415) (lf 1153035863883120662) (lf 909415) (lf 909415))) (node (node (lf 114361021636750) (lf 139647641436195) (lf 114361021636750) (lf 114361021636750)) (node (lf 103915996881045) (lf 9297942734051098345516) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 1130511270421233712) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 1153049059767681072) (lf 16577880279) (lf 16577880279))) (node (node (lf 48929945329673) (lf 100060658950198) (lf 48929945329673) (lf 48929945329673)) (node (lf 516139) (lf 9371846805035894243374) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 140753327054956) (lf 2056415) (lf 2056415)) (node (lf 141304359002305) (lf 1062963868517204048) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15637733541) (lf 810742500590780460) (lf 15637733541) (lf 15637733541)) (node (lf 1153027620231151792) (lf 1135012667535753280) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443580645) (lf 1071984262045827080) (lf 16443580645) (lf 16443580645)) (lf 3375413))) (node (node (node (lf 11208417415) (lf 3277173) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959783715618958) (lf 7895990173451506008088) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344237589254090412032012) (lf 1130504671472320532) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976913) (lf 1153029267752779812) (lf 7449976913) (lf 7449976913))) (node (node (lf 10182981059645284720644) (lf 1008895936929988632) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 65424633159703) (lf 7896071249239915102252) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653250196) (lf 1130531062167699512) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249001657) (lf 1062950674377670712) (lf 17249001657) (lf 17249001657))) (node (node (lf 14765490324) (lf 1135012670153392192) (lf 14765490324) (lf 14765490324)) (node (lf 4362575925) (lf 7379517383576880857140) (lf 4362575925) (lf 4362575925)) (node (lf 1810645) (lf 747680004065902600) (lf 1810645) (lf 1810645)) (node (lf 3416479) (lf 1099008059235991640) (lf 3416479) (lf 3416479))) (node (node (lf 3020251147) (lf 1008901983707070510) (lf 3020251147) (lf 3020251147)) (node (lf 97926681115941660810297348) (lf 1144024264971223112) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 1153018271159943182) (lf 7449927751) (lf 7449927751)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 1106053) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 900825488254632000) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035945575395639430) (lf 9298122900026426048596) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257865) (lf 1153030366190682132) (lf 15638257865) (lf 15638257865))) (node (node (lf 1206988890263601156) (lf 3408255) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3691421747) (lf 8265006119719660945432) (lf 3691421747) (lf 3691421747)) (node (lf 663625) (lf 1130538756467507222) (lf 663625) (lf 663625)) (node (lf 16443662515) (lf 1153052357631524902) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838921751) (lf 1144008871808360492) (lf 5838921751) (lf 5838921751)) (node (lf 11511056563710617616408) (lf 9371909854331165917228) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1108007568553951430) (lf 1130531063107223622) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056427) (lf 1044942872669519940) (lf 2056427) (lf 2056427))) (node (node (lf 55528894341157) (lf 139646433067075) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523358271) (lf 9372080995515052818484) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 140749299908616) (lf 942183) (lf 942183)) (lf 3408159))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 138548129792076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166948361) (lf 138001997414408) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315497005) (lf 7305739397988488773654) (lf 7315497005) (lf 7315497005))) (node (node (lf 783705509597364358) (lf 109962102702152) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64324987297813) (lf 9371900836136794882072) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 1130511269750145062) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 8707755012281399296048) (lf 16443547829) (lf 16443547829))) (node (node (lf 31337759301653) (lf 900818892459933748) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526453) (lf 9371765740242601426990) (lf 12953526453) (lf 12953526453)) (node (lf 12691792317210438467608) (lf 138005219033176) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1720444884832075838) (lf 1062958370959065158) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10847144912192639614982) (lf 783709907710230552) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362575929) (lf 9298167919530025418806) (lf 4362575929) (lf 4362575929)) (node (lf 8929278100447367282850) (lf 1062958370958917640) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375405))) (node (node (node (lf 1543577607) (lf 3211625) (lf 1543577607) (lf 1543577607)) (node (lf 97318524477583) (lf 774702703892070424) (lf 97318524477583) (lf 97318524477583)) (node (lf 7181279307) (lf 140754333827084) (lf 7181279307) (lf 7181279307)) (node (lf 8523735147) (lf 8707908120375079010326) (lf 8523735147) (lf 8523735147))) (node (node (lf 10109185075051545919507) (lf 774702703288090648) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 9002857885867424759972) (lf 7822230229749414133804) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974708232082422267924) (lf 1130531061630828592) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783927) (lf 1153051258790969392) (lf 17114783927) (lf 17114783927))) (node (node (lf 5973155865) (lf 1135007169977540662) (lf 5973155865) (lf 5973155865)) (node (lf 1564861) (lf 1135002771931103278) (lf 1564861) (lf 1564861)) (node (lf 1126021967398977738) (lf 140754334629998) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 17249050849) (lf 8781695128555888640080) (lf 17249050849) (lf 17249050849))) (node (node (lf 12416589989) (lf 954857688666898476) (lf 12416589989) (lf 12416589989)) (node (lf 581699) (lf 9298113881832055013440) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1108015258624950280) (lf 15906676933) (lf 15906676933)) (lf 3359031))) (node (node (node (lf 9740205143286557491204) (lf 3252619) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3288719405) (lf 7084360455804573614104) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114897932) (lf 1130531059751780372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449747505) (lf 8560226089090658467876) (lf 7449747505) (lf 7449747505))) (node (node (lf 12147925139) (lf 1144003925751349272) (lf 12147925139) (lf 12147925139)) (node (lf 101717107859607) (lf 900814488574951468) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587159) (lf 1130537659237564472) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443580601) (lf 8781695115361749106744) (lf 16443580601) (lf 16443580601))) (node (node (lf 157234323701774) (lf 954873085252239432) (lf 157234323701774) (lf 157234323701774)) (node (lf 8389107765) (lf 864790089602433076) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 936831191234035720) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 140753863868504) (lf 3383707) (lf 3383707))) (node (node (lf 11611234443) (lf 864790094165835828) (lf 11611234443) (lf 11611234443)) (node (lf 1026930679425286276) (lf 9371900862525073948744) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 8781541969884674048014) (lf 6912794663) (lf 6912794663)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307602444) (lf 1008911879311720512) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 9372081013107238862932) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 1153055654958497812) (lf 1925227) (lf 1925227))) (node (node (lf 9731940485) (lf 3539327) (lf 9731940485) (lf 9731940485)) (node (lf 16308936883) (lf 7822320290746845429784) (lf 16308936883) (lf 16308936883)) (node (lf 6510223437) (lf 1130504672546062372) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 8707691961886615994416) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834823) (lf 900815593925050414) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719541) (lf 7084360467899201519662) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553853078) (lf 1130538759688732742) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020088513050675216444) (lf 8707908145663846449220) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12148121765) (lf 1144030862041055299) (lf 12148121765) (lf 12148121765)) (node (lf 516143) (lf 8265006136212335362102) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 1071957873766367240) (lf 1892581) (lf 1892581)) (lf 3211553))) (node (node (node (lf 4630618117) (lf 3490139) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 1135023663994601556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874249) (lf 138004547862536) (lf 57729796874249) (lf 57729796874249)) (node (lf 138554371817700) (lf 8781478923887937257494) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 95667176464518) (lf 9664299075) (lf 95667176464518) (lf 95667176464518)) (node (lf 93091568025196665124454420) (lf 9298167903037351002136) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1744981) (lf 1130531060959739942) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 8707800048277673082928) (lf 2023543) (lf 2023543))) (node (node (lf 5972893719) (lf 1008905279020490804) (lf 5972893719) (lf 5972893719)) (node (lf 12953526425) (lf 7896071250339426730030) (lf 12953526425) (lf 12953526425)) (node (lf 680011) (lf 1130534363923857512) (lf 680011) (lf 680011)) (node (lf 141304358887615) (lf 8781695123058330501190) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15503646887) (lf 900803498022076440) (lf 15503646887) (lf 15503646887)) (node (lf 141300197744817) (lf 7822320312737077985344) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258181) (lf 1044949469739221000) (lf 7047258181) (lf 7047258181)) (lf 3506477))) (node (node (node (lf 2617368583) (lf 3457387) (lf 2617368583) (lf 2617368583)) (node (lf 96218744414351) (lf 9297933715856727310360) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772246155) (lf 1130511268139532302) (lf 15772246155) (lf 15772246155)) (node (lf 140203773452463) (lf 1153051257046138902) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013723795) (lf 819738699561877528) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 7084369473998944649260) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 1130534360165761072) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310421687) (lf 8707755016679445807160) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10268885140) (lf 900827140743299136) (lf 10268885140) (lf 10268885140)) (node (lf 1564851) (lf 9298113871936450363438) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 140746883694600) (lf 8389402717) (lf 8389402717)) (node (lf 1157564759124213952) (lf 9076861048134287851600) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 101166882275492) (lf 1144008873016803372) (lf 101166882275492) (lf 101166882275492)) (node (lf 1630403) (lf 9371909865326282195008) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 7674584201973245181964) (lf 15369543845) (lf 15369543845)) (lf 3178809))) (node (node (node (lf 1188989885655097348) (lf 3449251) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 11879702701) (lf 7896017195049270280216) (lf 11879702701) (lf 11879702701)) (node (lf 7449747471) (lf 1130494776001740822) (lf 7449747471) (lf 7449747471)) (node (lf 7047094321) (lf 9076734923155465437220) (lf 7047094321) (lf 7047094321))) (node (node (lf 14295441557) (lf 819749701120606252) (lf 14295441557) (lf 14295441557)) (node (lf 135801968320663) (lf 9298059827641410191404) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003847) (lf 1130512371275055172) (lf 65426781003847) (lf 65426781003847)) (node (lf 140753999134904) (lf 1153052358839484472) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 6510092313) (lf 1135017068199903304) (lf 6510092313) (lf 6510092313)) (node (lf 1581245) (lf 900818886621462580) (lf 1581245) (lf 1581245)) (node (lf 1585320401323098192) (lf 140747554865160) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260681) (lf 1153052362060709992) (lf 3260681) (lf 3260681))) (node (node (lf 15771984011) (lf 963869285968166964) (lf 15771984011) (lf 15771984011)) (node (lf 5839069255) (lf 9371954905720602493000) (lf 5839069255) (lf 5839069255)) (node (lf 15638257831) (lf 8781713106670514438158) (lf 15638257831) (lf 15638257831)) (lf 3342661))))) (node (node (node (node (node (lf 548869) (lf 3375437) (lf 548869) (lf 548869)) (node (lf 24741897609229) (lf 900819990696493110) (lf 24741897609229) (lf 24741897609229)) (node (lf 118210990497927) (lf 1144030862041055308) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 675621313871790100) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 106114751783057) (lf 8264961083723387158552) (lf 106114751783057) (lf 106114751783057)) (node (lf 1504246260973486094) (lf 1130511268676403222) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 1657384043480219696) (lf 1153022670817132582) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 7822230218758660702340) (lf 94563100811308) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651826838) (lf 1135001672419475500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419557713690646) (lf 1130533261996294212) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1024123) (lf 8707755023276515573828) (lf 1024123) (lf 1024123))) (node (node (lf 352291) (lf 116553870311491) (lf 352291) (lf 352291)) (node (lf 1548461) (lf 1008905279020564532) (lf 1548461) (lf 1548461)) (node (lf 140752589668572) (lf 828759092217905160) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391763) (lf 1153056760375722092) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1335435) (lf 3408215) (lf 1335435) (lf 1335435)) (node (lf 103915728511141) (lf 963880281084444744) (lf 103915728511141) (lf 103915728511141)) (node (lf 57730333745223) (lf 137998641561608) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726059) (lf 6789194535126662774806) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 94567664214060) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 954846689524023320) (lf 31339638579237) (lf 31339638579237)) (node (lf 15034097808) (lf 1130533259848810532) (lf 15034097808) (lf 15034097808)) (node (lf 16443662549) (lf 882802289893998640) (lf 16443662549) (lf 16443662549))) (node (node (lf 963870386017198226) (lf 1135002771931029550) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 106115288719513) (lf 9371756733043346669614) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287348809) (lf 1130534362313244752) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445872513900345131196) (lf 1153052359644790852) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125906229502117) (lf 1135030262339436640) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 9371846809433940754486) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 1044942872669356040) (lf 1990887) (lf 1990887)) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (node (lf 34637770711055) (lf 1135030261064368224) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035269) (lf 17181925384) (lf 128107132035269) (lf 128107132035269)) (node (lf 138554371768492) (lf 8707800033984021921814) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 114910844559501) (lf 123154966773827) (lf 114910844559501) (lf 114910844559501)) (node (lf 101716973625493) (lf 783720898263105580) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610181) (lf 140754334040102) (lf 64327403610181) (lf 64327403610181)) (node (lf 13798732086116386390070) (lf 140749300236336) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 3825410069) (lf 900819991971561526) (lf 3825410069) (lf 3825410069)) (node (lf 499763) (lf 7822320302841473335342) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 1130537662727225452) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 1153052359779008582) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8486322024707295297670) (lf 1134990678645768216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 869299194305118384) (lf 954868679756578880) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564517) (lf 130849266401288) (lf 7852564517) (lf 7852564517)) (lf 3506479))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715651750) (lf 7379481339386699038744) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 140754333843470) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654017630382) (lf 7674674287159932289060) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10182836929063844724740) (lf 954846689523949592) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 65424767508503) (lf 7379562415175108132908) (lf 65424767508503) (lf 65424767508503)) (node (lf 990909030104334484) (lf 1130511270958104632) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896681) (lf 8707800052675719594040) (lf 16577896681) (lf 16577896681))) (node (node (lf 14832607373) (lf 1008911876090232867) (lf 14832607373) (lf 14832607373)) (node (lf 2056363) (lf 9298167915131978907694) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 81369766199304) (lf 16980386013) (lf 16980386013)) (node (lf 3285391) (lf 1071984262045827160) (lf 3285391) (lf 3285391))) (node (node (lf 127555698294948) (lf 95667175915566) (lf 127555698294948) (lf 127555698294948)) (node (lf 55531042086981) (lf 963880277192048712) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274567) (lf 1153051256375050252) (lf 7047274567) (lf 7047274567)) (lf 3391803)))) (node (node (node (node (lf 155659) (lf 3490125) (lf 155659) (lf 155659)) (node (lf 59926672416805) (lf 1008906381753581622) (lf 59926672416805) (lf 59926672416805)) (node (lf 963880284776317062) (lf 1144037459110920268) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1621353597059760200) (lf 1153018271562596372) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 12953460881) (lf 864774696439644184) (lf 12953460881) (lf 12953460881)) (node (lf 5436448841) (lf 1130533258909286422) (lf 5436448841) (lf 5436448841)) (node (lf 111830139851395719213236274) (lf 1153035864956862502) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 47832447000599) (lf 1008913530458210348) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 9371900847131911159852) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804653068487) (lf 140754334285892) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072827) (lf 8560226106682844512324) (lf 2072827) (lf 2072827))) (node (node (lf 1466531) (lf 138549404860492) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 9371900851529957670964) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 96762929217544) (lf 843877) (lf 843877)) (lf 3277079))) (node (node (node (lf 1089541) (lf 3178841) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 116557896908876) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874309) (lf 138000520839176) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 9002803823975835500566) (lf 1941613) (lf 1941613))) (node (node (lf 385039) (lf 100066498052150) (lf 385039) (lf 385039)) (node (lf 31339638464533) (lf 1143997876692156440) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 140754334023716) (lf 5839167571) (lf 5839167571)) (node (lf 16980549845) (lf 1153029268558086192) (lf 16980549845) (lf 16980549845))) (node (node (lf 1253401) (lf 819754099167117364) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 7896026214343152943150) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332377) (lf 138004547862616) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089087) (lf 8707800060372300988486) (lf 2089087) (lf 2089087))) (node (node (lf 56628540203047) (lf 1144052854756982908) (lf 56628540203047) (lf 56628540203047)) (node (lf 1144019871287656622) (lf 9298113876334496874550) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925315) (lf 936857579513495560) (lf 1925315) (lf 1925315)) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3195235) (lf 13221798021) (lf 13221798021)) (node (lf 91277957943850287122169870) (lf 6641602569237720039448) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 127557309112516) (lf 1130533258238197772) (lf 127557309112516) (lf 127557309112516)) (node (lf 1040495) (lf 1062931982679998486) (lf 1040495) (lf 1040495))) (node (node (lf 114361021636748) (lf 139648916652158) (lf 114361021636748) (lf 114361021636748)) (node (lf 134702859460773) (lf 7084360466799689891884) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632900) (lf 1130512369932877872) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 8781713125362212110384) (lf 16577880247) (lf 16577880247))) (node (node (lf 48932092846101) (lf 1008906383028650038) (lf 48932092846101) (lf 48932092846101)) (node (lf 417835) (lf 954858784151928878) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 140754334613612) (lf 1728715) (lf 1728715)) (node (lf 17249067233) (lf 1071971067906162768) (lf 17249067233) (lf 17249067233))) (node (node (lf 12416589991) (lf 864785696119324716) (lf 12416589991) (lf 12416589991)) (node (lf 1153027620231119024) (lf 1144019866924712000) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241477) (lf 140753058463752) (lf 15638241477) (lf 15638241477)) (lf 3391797))) (node (node (node (lf 13355901063) (lf 3309941) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 8264925054926368129048) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827885064449117683724) (lf 1130511268542185492) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976881) (lf 7674737337554715590692) (lf 7449976881) (lf 7449976881))) (node (node (lf 10268876947) (lf 1008889885857701912) (lf 10268876947) (lf 10268876947)) (node (lf 93694038668630720082395158) (lf 8265006130714777223212) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 1062950675384467512) (lf 1761367) (lf 1761367)) (node (lf 16577798329) (lf 1071957873766629432) (lf 16577798329) (lf 16577798329))) (node (node (lf 14765490316) (lf 1135012667535679552) (lf 14765490316) (lf 14765490316)) (node (lf 4362575917) (lf 8264961099116549947444) (lf 4362575917) (lf 4362575917)) (node (lf 2072797) (lf 792716001010696200) (lf 2072797) (lf 2072797)) (node (lf 3449251) (lf 1108015258624950360) (lf 3449251) (lf 3449251))) (node (node (lf 7181017131) (lf 1135002773273673774) (lf 7181017131) (lf 7181017131)) (node (lf 117111478853765) (lf 7896161336625625464904) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 8781478919489890746382) (lf 7449927719) (lf 7449927719)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651620) (lf 105562780565568) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 9371909876321398472788) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 1044916484390453268) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731940491) (lf 3441023) (lf 9731940491) (lf 9731940491)) (node (lf 3691405331) (lf 9298023787849274884120) (lf 3691405331) (lf 3691405331)) (node (lf 794705) (lf 140754333909014) (lf 794705) (lf 794705)) (node (lf 16577880275) (lf 7231952435987167510576) (lf 16577880275) (lf 16577880275))) (node (node (lf 84023517546404981246148614) (lf 810743601377476654) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1405154423445291032) (lf 9298167914032467279916) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 999917328870719638) (lf 1130533262130511942) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 1062957271447437380) (lf 2072701) (lf 2072701))) (node (node (lf 10773132750418740527108) (lf 963886874261880899) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4228309039) (lf 7379562420672666271798) (lf 4228309039) (lf 4228309039)) (node (lf 843843) (lf 936849882931986440) (lf 843843) (lf 843843)) (lf 3473695))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 139647641436236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259970569) (lf 138002668584968) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 7674674279463350894614) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79174434898054) (lf 109960827043907) (lf 79174434898054) (lf 79174434898054)) (node (lf 93089501971846011145191444) (lf 8265105198911463276568) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 1130512369261789222) (lf 16309215443) (lf 16309215443)) (node (lf 16443416757) (lf 1153030368069730352) (lf 16443416757) (lf 16443416757))) (node (node (lf 48929945346069) (lf 98961147322420) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416622745) (lf 7379562416274619760686) (lf 12416622745) (lf 12416622745)) (node (lf 12691792317210304249880) (lf 17180876888) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 14093884496544902529086) (lf 1071965570348023878) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12282355879) (lf 810731505474502680) (lf 12282355879) (lf 12282355879)) (node (lf 4362543153) (lf 9371954895824997842998) (lf 4362543153) (lf 4362543153)) (node (lf 1876069) (lf 1071965570347876360) (lf 1876069) (lf 1876069)) (lf 3391789))) (node (node (node (lf 2617319431) (lf 3260777) (lf 2617319431) (lf 2617319431)) (node (lf 131403519221927) (lf 7822194189957278826520) (lf 131403519221927) (lf 131403519221927)) (node (lf 5167996939) (lf 1130484879860072462) (lf 5167996939) (lf 5167996939)) (node (lf 7449960495) (lf 8781713111068560949270) (lf 7449960495) (lf 7449960495))) (node (node (lf 10134659219) (lf 783715955561054232) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 8264952087519248678956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726246480931749908) (lf 1062946277337956400) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781975) (lf 9003083061446384140336) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846089) (lf 1144014371850010678) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548467) (lf 1144009971320061998) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 1130538762775740532) (lf 1810525) (lf 1810525)) (node (lf 17249050817) (lf 1153049061915164752) (lf 17249050817) (lf 17249050817))) (node (node (lf 15637815461) (lf 963864887921655852) (lf 15637815461) (lf 15637815461)) (node (lf 614467) (lf 9371900858127027437632) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 140753326931976) (lf 15906676901) (lf 15906676901)) (lf 3408183))) (node (node (node (lf 1188989884648439812) (lf 3277175) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4362477615) (lf 7379508360984463310872) (lf 4362477615) (lf 4362477615)) (node (lf 5436432399) (lf 1130534358286712852) (lf 5436432399) (lf 5436432399)) (node (lf 7315726417) (lf 8707800041680603316260) (lf 7315726417) (lf 7315726417))) (node (node (lf 14295408787) (lf 1143997876692082712) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669479) (lf 7822320301741961707564) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 1130538758749208632) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248886969) (lf 8781713129760258621496) (lf 17248886969) (lf 17248886969))) (node (node (lf 532505) (lf 963880284506996808) (lf 532505) (lf 532505)) (node (lf 8389107757) (lf 7822284277342989189172) (lf 8389107757) (lf 8389107757)) (node (lf 139653010940118) (lf 82469277843464) (lf 139653010940118) (lf 139653010940118)) (node (lf 3178761) (lf 8781713156148537688168) (lf 3178761) (lf 3178761))) (node (node (lf 15772000427) (lf 900818891184865332) (lf 15772000427) (lf 15772000427)) (node (lf 8412670170696942895236) (lf 9298122893429356281928) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 8781587005880947834894) (lf 16040927463) (lf 16040927463)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 1135012668878323776) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 9372081014206750490710) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 7674584207470803320854) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743109) (lf 138549404860483) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282388627) (lf 7896107267041817853976) (lf 12282388627) (lf 12282388627)) (node (lf 6510223433) (lf 1130511269615927332) (lf 6510223433) (lf 6510223433)) (node (lf 68727329415253) (lf 9076626843361478115376) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118207768879239) (lf 900827139535339566) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639157) (lf 7379508373079091216430) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 140754334302278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050138345532) (lf 8781695121958818873412) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11611185285) (lf 1008923970718318659) (lf 11611185285) (lf 11611185285)) (node (lf 8523341871) (lf 9298023804341949300790) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 140749836845064) (lf 1925349) (lf 1925349)) (lf 3244321))) (node (node (node (lf 2483200005) (lf 3539291) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 1144030863249358932) (lf 1433647) (lf 1433647)) (node (lf 57730333745161) (lf 138004682096648) (lf 57730333745161) (lf 57730333745161)) (node (lf 1135037413930598572) (lf 1153022669743390742) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95667109314694) (lf 116557896908867) (lf 95667109314694) (lf 95667109314694)) (node (lf 93091568025198314593222676) (lf 9371954879332323426328) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972369477) (lf 1130533259983028262) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826975260727) (lf 8781587024572645507120) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 31337759301641) (lf 1135006073083625524) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581241) (lf 8265006131814288850990) (lf 1581241) (lf 1581241)) (node (lf 1558312547454173258) (lf 1130537662458789992) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 9445881521099734106334) (lf 1153049061244076102) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15503515783) (lf 83572548010008) (lf 15503515783) (lf 15503515783)) (node (lf 106115557171377) (lf 7896107289032050409536) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258149) (lf 1062963868517138440) (lf 7047258149) (lf 7047258149)) (lf 3522861))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971431) (lf 9371720692151699734552) (lf 131403384971431) (lf 131403384971431)) (node (lf 128656485138570) (lf 137998239465486) (lf 128656485138570) (lf 128656485138570)) (node (lf 139654017663206) (lf 1153056754604359702) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14161207443) (lf 864780748853870616) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 7379517379178834346028) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206597) (lf 1130537658700693552) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310323415) (lf 8781541992974418231352) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 101165338640532) (lf 105564055633984) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564843) (lf 9371900848231422787630) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 1062927584632881160) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 1153051260938453072) (lf 3162371) (lf 3162371))) (node (node (lf 1044936280432230564) (lf 810743600102408238) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1663171) (lf 9298167925027583557696) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 8781478918390379118604) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211577))) (node (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 106114751783085) (lf 8264952076524132401176) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449698375) (lf 792716006044074006) (lf 7449698375) (lf 7449698375)) (node (lf 1657385143260479568) (lf 1153035864822644772) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 117108257235077) (lf 819749694678155308) (lf 117108257235077) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 9371846803936382615596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 936856482887630916) (lf 65426780905495) (lf 65426780905495)) (node (lf 135256306679992) (lf 1153055657374416952) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 158336117375000) (lf 1135017065582231619) (lf 158336117375000) (lf 158336117375000)) (node (lf 16980123837) (lf 7896107282434980642868) (lf 16980123837) (lf 16980123837)) (node (lf 141302345490641) (lf 936838887815544840) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293449) (lf 9076870070726705397868) (lf 3293449) (lf 3293449))) (node (node (lf 8633859947400709554314) (lf 1008905282241953844) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6912925767) (lf 9372081006510169096264) (lf 6912925767) (lf 6912925767)) (node (lf 16577847527) (lf 9076861011850404134926) (lf 16577847527) (lf 16577847527)) (lf 3162439))))) (node (node (node (node (node (lf 90119) (lf 3391821) (lf 90119) (lf 90119)) (node (lf 59926403964941) (lf 100065222426678) (lf 59926403964941) (lf 59926403964941)) (node (lf 127007083520135) (lf 1135024762163740748) (lf 127007083520135) (lf 127007083520135)) (node (lf 15503777959) (lf 8707538824106122330132) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3441021) (lf 13624254603) (lf 13624254603)) (node (lf 12953460909) (lf 9297978751853001097240) (lf 12953460909) (lf 12953460909)) (node (lf 1504262754050588686) (lf 1130512368188047382) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7986913395) (lf 1153029267886997542) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 954857689941966892) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1144008871808434220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419007622332438) (lf 1130534361507938372) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1040507) (lf 8781541999571487998020) (lf 1040507) (lf 1040507))) (node (node (lf 1351843) (lf 117653516156995) (lf 1351843) (lf 1351843)) (node (lf 16980091053) (lf 1135006070465986612) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564942032) (lf 882802288551657480) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522835))) (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 1008916277358231624) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166964745) (lf 137998775795720) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943819) (lf 792716003695263766) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239499) (lf 95668451541038) (lf 3154239499) (lf 3154239499)) (node (lf 64325255864371) (lf 963853888912982040) (lf 64325255864371) (lf 64325255864371)) (node (lf 123159329702032) (lf 1130534359360454692) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443662517) (lf 8560172052492199690288) (lf 16443662517) (lf 16443662517))) (node (node (lf 7896026202252887867526) (lf 1144009973803499566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 7084369475098456277038) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348761) (lf 1130537660848177232) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445872513900345000124) (lf 1153055658179723332) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125905692565637) (lf 1135030259721961539) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292335) (lf 1008906378532192310) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 1062957271447273480) (lf 1892547) (lf 1892547)) (lf 3162407))) (node (node (node (lf 13221601413) (lf 3473761) (lf 13221601413) (lf 13221601413)) (node (lf 61026049777679) (lf 1144037460319125600) (lf 61026049777679) (lf 61026049777679)) (node (lf 114362699792580) (lf 1130484879725854732) (lf 114362699792580) (lf 114362699792580)) (node (lf 1957999) (lf 8781587010278994346006) (lf 1957999) (lf 1957999))) (node (node (lf 96766755192972) (lf 138549405024380) (lf 96766755192972) (lf 96766755192972)) (node (lf 134702591025317) (lf 7822203208151649861676) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 828759096714264624) (lf 48933972254741) (lf 48933972254741)) (node (lf 13798700558169410289718) (lf 8707908134668730171440) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5972893717) (lf 900827140072210486) (lf 5972893717) (lf 5972893717)) (node (lf 499755) (lf 8265042160611307880494) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 1108015258960576620) (lf 1827027) (lf 1827027)) (node (lf 17249067261) (lf 1153055658313941062) (lf 17249067261) (lf 17249067261))) (node (node (lf 11879637157) (lf 1143997877900525592) (lf 11879637157) (lf 11879637157)) (node (lf 9445602264933595545776) (lf 963875879145537600) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6778560549) (lf 17180590088) (lf 6778560549) (lf 6778560549)) (lf 3522863))) (node (node (node (lf 11208351879) (lf 3424627) (lf 11208351879) (lf 11208351879)) (node (lf 8781442908838841073806) (lf 783709903146827800) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551661581) (lf 1130494775867523092) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144045712696983726) (lf 1153022670682914852) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10182981059645284720658) (lf 963853888912908312) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 30239992635415) (lf 864785691555921964) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364884) (lf 1130512370469748792) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577896633) (lf 8781587028970692018232) (lf 16577896633) (lf 16577896633))) (node (node (lf 12617678988) (lf 1008911880586788928) (lf 12617678988) (lf 12617678988)) (node (lf 1126004373065187498) (lf 9371954891426951331886) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1843421) (lf 1044916484389896200) (lf 1843421) (lf 1843421)) (node (lf 3293443) (lf 140753058463832) (lf 3293443) (lf 3293443))) (node (node (lf 1400875) (lf 954858788178526254) (lf 1400875) (lf 1400875)) (node (lf 46734412128261) (lf 1008916274136842312) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 7674584203072756809742) (lf 7047274535) (lf 7047274535)) (lf 3473723)))) (node (node (node (node (lf 548883) (lf 3539277) (lf 548883) (lf 548883)) (node (lf 33538124849165) (lf 1135007171320184886) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035937878814244998) (lf 1144052852273938508) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257865) (lf 828743701202665492) (lf 15638257865) (lf 15638257865))) (node (node (lf 42334217674763) (lf 3359103) (lf 42334217674763) (lf 42334217674763)) (node (lf 864788446912544912) (lf 7822284261949826400280) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223437) (lf 1130534358420930582) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 140748629147686) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691175955) (lf 1135001675037114412) (lf 3691175955) (lf 3691175955)) (node (lf 35737953558553) (lf 8265105209906579554348) (lf 35737953558553) (lf 35737953558553)) (node (lf 122609976533143) (lf 1130517868967493702) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 8707800059272789360708) (lf 2089211) (lf 2089211))) (node (node (lf 1351717) (lf 138546787221571) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 9298167918430513791028) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 1044931877552914440) (lf 942181) (lf 942181)) (lf 3326231))) (node (node (node (lf 872488965) (lf 3277145) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 117657408553036) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 138001057775624) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389501005) (lf 9076590800270807924758) (lf 8389501005) (lf 8389501005))) (node (node (lf 96216999387275) (lf 105564056191040) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864357) (lf 8265096191712208519192) (lf 64325255864357) (lf 64325255864357)) (node (lf 7718232147) (lf 1130500274633703462) (lf 7718232147) (lf 7718232147)) (node (lf 16980549813) (lf 891809489148756016) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910037) (lf 864790095440904244) (lf 1677910037) (lf 1677910037)) (node (lf 12953526453) (lf 8264961095818015064110) (lf 12953526453) (lf 12953526453)) (node (lf 48933972287513) (lf 138004682096728) (lf 48933972287513) (lf 48933972287513)) (node (lf 1720444884832141422) (lf 1153035867104346182) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10846928735012479320070) (lf 1144052852273938499) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1581121) (lf 8265105215404137693238) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 108857557303304) (lf 1925283) (lf 1925283)) (lf 3326247))) (node (node (node (lf 1105927) (lf 3309923) (lf 1105927) (lf 1105927)) (node (lf 97318524510375) (lf 7084324427007554584600) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663051) (lf 1130534357749841932) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 1071939182068957206) (lf 8523735087) (lf 8523735087))) (node (node (lf 1204243) (lf 139647641436227) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 7379508371979579588652) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 1130517867491098672) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783975) (lf 9003074054247129382960) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410057) (lf 1008906378532118582) (lf 3825410057) (lf 3825410057)) (node (lf 1007659) (lf 963865983540887598) (lf 1007659) (lf 1007659)) (node (lf 2056403) (lf 1130537662861443182) (lf 2056403) (lf 2056403)) (node (lf 17249067201) (lf 140751447720016) (lf 17249067201) (lf 17249067201))) (node (node (lf 15637815463) (lf 900814493138354220) (lf 15637815463) (lf 15637815463)) (node (lf 1153027620096901296) (lf 7896161332227578953792) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638241445) (lf 1071986461069115400) (lf 15638241445) (lf 15638241445)) (lf 3424565))) (node (node (node (lf 13356032135) (lf 3162487) (lf 13356032135) (lf 13356032135)) (node (lf 1450033) (lf 9297942723055982067736) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947084) (lf 1130517865612050452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449944145) (lf 1153030367264423972) (lf 7449944145) (lf 7449944145))) (node (node (lf 99516071190675) (lf 1134996726496591896) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 9298023798844391161900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 1130533261190987832) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248985321) (lf 140749837107256) (lf 17248985321) (lf 17248985321))) (node (node (lf 120958896734348) (lf 1144019869408149568) (lf 120958896734348) (lf 120958896734348)) (node (lf 8389140541) (lf 9371765743541136310324) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 828744798566531080) (lf 15101321431) (lf 15101321431)) (node (lf 3482023) (lf 140753326932056) (lf 3482023) (lf 3482023))) (node (node (lf 90068884478223274941366282) (lf 1144009972528431150) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1026937276696404162) (lf 8265096218100487585864) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7986798663) (lf 1153022669206519822) (lf 7986798663) (lf 7986798663)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1204357) (lf 1204357)) (node (lf 90673421184014633310388236) (lf 954868683783176256) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120453701) (lf 9298167936022699835476) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908965) (lf 140747421188116) (lf 1908965) (lf 1908965))) (node (node (lf 95117487743115) (lf 3473791) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282405043) (lf 9371810764144247308312) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 1130494776941264932) (lf 53331750395977) (lf 53331750395977)) (node (lf 16309182643) (lf 7305739412282139934768) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615582834835) (lf 819750800632234030) (lf 100615582834835) (lf 100615582834835)) (node (lf 1405158271937331224) (lf 9371954890327439704108) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1108007568553951382) (lf 1130534361642156102) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020088513050675347548) (lf 1071964470836396100) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10773348923200854310916) (lf 1008922871206674499) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 516151) (lf 864791189114060854) (lf 516151) (lf 516151)) (node (lf 942187) (lf 101160975794184) (lf 942187) (lf 942187)) (lf 3490079))) (node (node (node (lf 1409392645) (lf 3440987) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 963886878154211412) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333810761) (lf 16845045768) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104127639725) (lf 828744800714293270) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 783705509597364358) (lf 109964250185800) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337380) (lf 9298122867041077215256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1130517866820010022) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 936845485422542896) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1677910025) (lf 954862082686738484) (lf 1677910025) (lf 1677910025)) (node (lf 1515701) (lf 864786791067549742) (lf 1515701) (lf 1515701)) (node (lf 761939) (lf 17181925464) (lf 761939) (lf 761939)) (node (lf 141304358953199) (lf 140750776631366) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11745419399) (lf 819738704729260056) (lf 11745419399) (lf 11745419399)) (node (lf 11806208975238779568176) (lf 9372080996614564446262) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 140750776483848) (lf 7315726437) (lf 7315726437)) (lf 3440941))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 131404458762415) (lf 7895981166252251250712) (lf 131404458762415) (lf 131404458762415)) (node (lf 876619) (lf 1130493675953225742) (lf 876619) (lf 876619)) (node (lf 8523735087) (lf 9003074039953478221846) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 810737553325326360) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 9297969755648862617644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400518164) (lf 1130533260654116912) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781943) (lf 1153052358302613552) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462613) (lf 900825489529700416) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 7896161322331974303790) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 140754334679156) (lf 6510321749) (lf 6510321749)) (node (lf 141304224555201) (lf 8781713142954398154832) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15637880997) (lf 1008900884195442732) (lf 15637880997) (lf 15637880997)) (node (lf 680003) (lf 8265105220901695832128) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 140753863868424) (lf 16443547845) (lf 16443547845)) (lf 3424567))) (node (node (node (lf 9740205143286557491204) (lf 3309943) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4362477613) (lf 810731500911099928) (lf 4362477613) (lf 4362477613)) (node (lf 7449747527) (lf 1130538756333289492) (lf 7449747527) (lf 7449747527)) (node (lf 7315726385) (lf 8781587017975575740452) (lf 7315726385) (lf 7315726385))) (node (node (lf 10268876933) (lf 783720904101576748) (lf 10268876933) (lf 10268876933)) (node (lf 135802102669463) (lf 7896107278036934131756) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 140754334187576) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753999134952) (lf 9076861034940148318264) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 794649) (lf 1008916278633300040) (lf 794649) (lf 794649)) (node (lf 12953559221) (lf 8265006135112823734324) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 1062931982679457800) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 9076861061328427384936) (lf 3211529) (lf 3211529))) (node (node (lf 11745452171) (lf 98965710798900) (lf 11745452171) (lf 11745452171)) (node (lf 1026937276495052932) (lf 9371909869724328706120) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 1044913185855569934) (lf 16577798375) (lf 16577798375)) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 1144019868133081152) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852103) (lf 9372081019704308629600) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176133265261412394) (lf 8707601875600417259542) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11611021453) (lf 89620399390744) (lf 11611021453) (lf 11611021453)) (node (lf 16308953267) (lf 8265042148516679974936) (lf 16308953267) (lf 16308953267)) (node (lf 123709085524113) (lf 1130512369127571492) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329169461) (lf 1153022671488221232) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782161559) (lf 1008901984982138926) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974297) (lf 810743595539005486) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348821) (lf 138002668650576) (lf 53332287348821) (lf 53332287348821)) (node (lf 114852565098911132447113276) (lf 1153049061109858372) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15369347237) (lf 1135024764781297750) (lf 15369347237) (lf 15369347237)) (node (lf 1040447) (lf 9371810780636921724982) (lf 1040447) (lf 1040447)) (node (lf 1990885) (lf 891820483057057800) (lf 1990885) (lf 1990885)) (lf 3178789))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 26941189316623) (lf 1008923973939626070) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614661) (lf 138005084798984) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307833233580) (lf 1153029266813255702) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 97316511015053) (lf 117657408552995) (lf 97316511015053) (lf 97316511015053)) (node (lf 99517816152213) (lf 9372080980121890029592) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135158341) (lf 1130534359494672422) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975031351) (lf 1044931877553242160) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 48929945346057) (lf 1144013272338382900) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526425) (lf 9298023799943902789678) (lf 12953526425) (lf 12953526425)) (node (lf 1827037) (lf 1130538761970434152) (lf 1827037) (lf 1827037)) (node (lf 9445881521099734106302) (lf 8781713137456840015942) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 100617059360903) (lf 954846693550620696) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197728441) (lf 8265042170506912530496) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 140751447654408) (lf 7315693637) (lf 7315693637)) (lf 3359023))) (node (node (node (lf 2617434119) (lf 3375473) (lf 2617434119) (lf 2617434119)) (node (lf 105015105872015) (lf 6641611576436974796824) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551710789) (lf 1130531059349127182) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144045712696983726) (lf 7674593222366639472676) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 945853788350218387) (lf 864774695835664408) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 34638441930791) (lf 819749695282135084) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330671253) (lf 1130538758212337712) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310192311) (lf 1153030368606601272) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 101165338640532) (lf 105558217089088) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056383) (lf 8265105211006091182126) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 140747017928712) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 1153052360450097232) (lf 3187075) (lf 3187075))) (node (node (lf 127555161342116) (lf 819750799357165614) (lf 127555161342116) (lf 127555161342116)) (node (lf 1728707) (lf 9371954901322555981888) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 1153022669072302092) (lf 1892455) (lf 1892455)) (lf 3277113))) (node (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 97318524526737) (lf 9371756720948718764056) (lf 97318524526737) (lf 97318524526737)) (node (lf 5033746447) (lf 1130500273559961622) (lf 5033746447) (lf 5033746447)) (node (lf 1657385143260479536) (lf 140748494929956) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 12147925125) (lf 864785697394393132) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 954857684640301100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419557713788998) (lf 1130517868833275972) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 140753999036600) (lf 7674737355146901635140) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1335331) (lf 1144024267454660680) (lf 1335331) (lf 1335331)) (node (lf 12685058221) (lf 8265042163909842763828) (lf 12685058221) (lf 12685058221)) (node (lf 141302345474257) (lf 140748494503944) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326217) (lf 1153052362329145452) (lf 3326217) (lf 3326217))) (node (node (lf 1417261) (lf 1135006071808557108) (lf 1417261) (lf 1417261)) (node (lf 5839052807) (lf 963886874261880908) (lf 5839052807) (lf 5839052807)) (node (lf 16040911047) (lf 1153051256509267982) (lf 16040911047) (lf 16040911047)) (lf 3260743))))))
set_option maxRecDepth 524288 in
private def p32536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17bc27a8400a1f31ba473e50f782e2379a87ac259017143ce42b860ca1e320fc3d650ef8b6e1832876c5fd0dc216ac33350eba0ca2142874c15100f1439e12081b08a370f442e184c507d5146628c85470a3540260379008a1cb12cc28b50e3898e0faa870c43d1ce13eb61ec8faca1bf014c86ec115000601da866c2eb2199376e019802f1bb52a7609f84f71539436e2f784fd0801436685e805721af215c86ac077060b20fc3be430386060d6c182505d83024172866c1832199434e11e80baa1a3005c0098120a19f060c0d8908100ed43362f3805f0365102e1ed840a8267060c068813305c206cc08a87ab219721743c650c980d2103a16cc6d10da6049216bc2d906aa0b5a863c563218b15bc2c150c381f615ac27348718b321b0c426887f10e143061b7836b06da2b5a094c5450a7e0ea43a0412582520074092503d8da640f2322c5630b051906322859d0c8142fe44487b990ca1ee23dec7f50f7942f62f2860ca17739f43718e78a17307a412650b78bb606a285ac4db0aa542ce1ec83f6a1630e9c17e50af81aa048a771cee31dce19a477250ad8e1e02ea7d1c24d0e0e3e8a84cc7eb10b11ed684c87b4832f060401c8211032d42ae06a8104a153020c0594ebd8106028a75ccebb1d7a19a475c50a7852641b61a8906d11014266442889281eb03d484c50a58312428e30281c4a1431d642c4509f87b2158c1fb458b867a0f322c4c58b0a7e162284ec89b0fd30d443fa87e8a13722543ebc87b0fad42662b5816aa12f0cf41e250958e76424e1d1865e90d321fc4345091810602d239bc7370cb9423e0c581f30055423617181b2a1170e8c1e25089803e16ca843c3d300c61002842c7a310d721744355083831218042d950818cca1dd283fc739017541f603a87a18f4241ee43f87768f9321cc3e450798cca214283bc07520eb1ff443e8774a0e7221c40fc87b103d3e6e3828f9a8d2b16cc38886950aa541c602583f4a0df0d443f6906d91221f8a835c38f076d41a61b78718a0cf156c38b43e987a20fa2832c87d0ff9418e0c081968e331c1438c47178e0a1c5a830c70506e61c62348c7110d21417e1e885bb085a0fa2348c6910aa5417615685bd007a066282dc5bb0862183282cc3150f4e21f43ed505788a2156423547298e1e15cc36f87408a730dd431a871c88e715c4394446d88da14e423950558aae14ac2bd50538e1a15a4356872aa0a315843178f9a8e531c3c3a883a50e850f3e38687270e521a3c2e885b2879b0f3c1a983cca09f012c1f847638046007405a476180221d8c3b0504d8c4e1172825c0870145104e0368412a0933e4c4204fc984fa3f22209c3db0a22180c209504787561d12822c5cd07dd410e03d8531202e1dea820c5bd032d40fe19686fea07b0ea439f503b89b213742a9503989760fd280cc6c70b1e1832005c00b0002406281bc29f06cd40d635a86fca0670a5c17f503180960412817c04b09c20412166c5d7009a089416681a8a05b408c3ee482f90fa21423b2c765105e14c2815c0d5024d1d1638787448fbf21743ef502987b2061c026802a90db110480f478990fe1e223b4c76910d9409e2ed804d07e5409641f87f8a04721fc3d050218886407e2fc9012a03b035c1b3501b80920b3c08250198b7618347ef83eaa02f2174417501587b61032809c3db081d40261ed9008a0230674015500f8ede1e527d4c0230241205e7d48816a01b188432e500b9fde2202804c607081d401e0c481c481b7036c090500581aa0482801c5671f1140060f8827b04d13ffe1c28f869023204444888408203040407a802a81fb03c407e802a9f0f15ac7c34ffd81ee00aa7fdc3db08253fe61ed8ff78c0e104a7fac1890c0e07127f9c74d0e9e1d1c5ee4ff18b7616fc3424fef912220423c5c85d0f153fb638687289fd721fc3fb48239122208a3b7c76f102d3fa644287b49057212c415476d8eda209a3ecc82b10961f627f3c37b02d93f963fc883f0f493f8e30c844c9fbb15b47ee4fe1867a186437f473f8e1e1cfa7efc7f710fe214a7eec38902d93f6e310863c9fb30a047e34fd7911e1a027eac7cf10f6221a7e9c1f104c93f462d285ab0cb93f3e2cd859d0cb91a0e326872f0d06223e447889110bd3f3634088638ede218a7e5cf9311011cbe383864d0e5d3f261bc83c49f8f0cec1e24f8b86623e2a7e2c36104d93f0e0c5818d06cd3ec60f882368f630e347d8475f8ee60eda0f7c75f0f6207ba7e0c19b06fe08c27dfc36f06da2bea7dec7ef0f9b22143e64503895a140a7cccf990d093eee1ed85ff00da103a7dcc63104313ede14b8f8f83e20dfc1b3488384ee273a3b9cf970fdd1dae38283750c621a0442f88610ee61dac40888831f1d3ed61c080f902d53ece0b68169070204127d8c29305dd3ebe19481609f5b175c1fa466590fa1e9a331c651169502ee33185a30cc902e605c801b01753eae3f683b68fe7226c1db87718ee21fca3e3c7710f8d1cce38387329f473e8c3994fa990ca225a7d3c3291f4b046c0b04fa3912e1f0e43287c29f4318c457e47bf91221efa7cfc0d500553e7625984e69f371a0438e8f9990c23e5e44288828f2322443c84f9591321e5e42587969f2722444474f91911e225c3b9876f1102205c7c7c71d0a72121a7c6c32f1f170ddc1e24f89870a05b27c3c0fb02d5) (ReplayFast.packedGroup 6 0x143c0368e7b0bc6423454e860d21de397c16d858f1cea062430381c520720a048238e7d0e421d6a09ac7af09da39c46be8e650bde382489d877d107e1eb441687371cc238743c79127026a39ec72f82db031201bc851825321ed20b67388d7d02aa17bc3d784ed0c1639b422583d30bca015c20090b510021ff4734883f10fa215c3ba860d00ee16d48918dda8f5f39c439b8e611afa17bc4169101213239ec2f1913902ae03548a4806d039a441c72f82db030601540d987af0fd621647fb5149a27217bc84c8e7b0bc644044168e711afa182c736844b00ae43ec27a880112ea20fc1958857220e416c306913d002639a42da83f51cf144e641687371cc235f40e68e5f00aa35f473890991cf638242f785e3105a44ec3bf87eb22714266880882d05ee4264704914782ae049284cc82d1ce21cdc7308d7d0bde1b9c0e68e791cbe16e42f380550c1a426489d51019c3a35f4738813f105a440472f80790bde179c3bf877d0fd620fc42c87ad0c1a43342dc8e7b0dce39e2880c82d21af1cdc0e68e60a1770f4c8a350b5806a435c82d50398312095431081c50cbe0b6c39686c4905b17bc305882d03c11e3e27c878e905b20b47fcc06f1ff140be26f90b4a03317bc85d860c905b39c46be8e6502aa17bc3058e6d0896015c8808e1d105a39ec80c8e5f205e01e2416c0570bde17940aa90fb09ea20043fe8975107e21f442b8775105a183482d80770a6216d4734802d20714066736873720323982880cd7d1cda39c40aa84f722011e3e172813d153a1fac3c74a9d8bc62a728a2c4cb07d70f441f55135830606ca893c1830bce449a880c5ef0bca0f4c6be8057226a1002817c1830bde17943bf877d0fd620fc42c87ad036208f48778e750ca239dc2fe9108a033406417dc06b03120bec851501984a609548804a9d90b221e480c478f8efe1e3c86f4737a28a35f47388a9d09da40bc73685ef04de182c0ef87371c3a14440a885ef1cf6178c21e914922971fac3bf8078a29317bc89cc85922711cde2f7843d027e01e42f7843d0efe1fac42c87371cf6178c89cc60d0b7240aa39bc4ed205e39b430387368f1b1df441f87e121d104d6029913b0f1a04d2817c5ef087a0f4c2f280570802054489c4ff7a0b6183473485b91cf20b248174a9d953a0f6c2f7826f0c16077c0378ff6a27700c40a58076a05739e43788e7c953b17bc6be8e7104de182c736844b228a077c02b85ef087a2a74704814b227243ec89d8e7a953b17bc21e9149153a387403582f32055452602b85ef0bca0f4c21e812d02ae44e470e914789ee10028a2c5ef0c1609bc0f250bb8b7242ea873c18321cd209e29e882710f620da8a1c5e710ed45060348ffaa27f210c2bd513d8b7242f289dc6050e6f17bc33b86711cea39f473b86210e6d426684c877ea27317bc2149135a26a1ff209ac0d1026a045288cd08100e114362869118a1fb10548094e7387b601b428884108267017c09943f589c20fd22f7d139002635f473990fd07b617bc20a8e71086639a42e683f2909b01542f8884ca27343f42f78415203e39ca207c3db00de103a158c1490562416287ece6d0bde39c42138d7ca1bb170c26586a0a0b30b8c82c908ca087008c05e47e391221f8c1a8478d8f1a21743bd45ef9ce6410c02785ef00de01b472f8e1d1afa43f437686f31ce239ec73c813f05d617c427c86870d8e21d443c885d0fd61dec3c790dca1fb01bc72f81831afa01b470e804f1cca04f417090fd035e44de3d3913590fa1dd403c50fd80d202b46f350718c2e16ca2f7ce73208641c42f7425184a20d9a87cc14b099214c243bc18321f917be7328e6d009e35f443b8e7102aa17bc72f90f11c3a39b42f98d7d07a6013c03c877f0efa1fac41f88030f5a100487f84ed05b60492878c4f721e117be732806b1c3a39b47388d7d0bde43e243bce651cda058403588771cbd44ce2d58660a1e30f4c87845ef85ca17ba878c5f321e2448617090fea087410c6be484da11a1a1c363884d0f5d13ae36c830289d313a42a084ea90ef21dc738510f80c6448243bd0f90be6018c27a82e321f6200441f88770d8e1a1c887513187b20fd2878d0f1080144be2b58168a25b1674330512b8a9a1524289512986ae098a2c8c5910b1a449e17081b2a24b0f6402383f6a2470f6402383f2a24343ec878908d8306423288fc14f00ed447611e80b6a2370f4c17590db21fe43c68788800a23314242a95117823e0582364c6c90b65444e02b90fa8bdf04fc2f79112909b1fac43c47f990fe21342cc47698ed21fe2437c87d10dd44563fb8072a227015c1e984f708021ff43ff887d10ba1dd43c690dca223020c05f80b6a21f39e43778e7ca21b060c02a908d8be2423203dc6210c7d01e603c800100f5442e1e8803507d544263108660a20f055c8155105811a0332874c3b5062d410e73990e920863994838c6f51cf9410e73885f907b6055430b8619082213b48218001005a00d403c8e690efe0fd43f584bb106214c2821c155208612ec73e86ef1cf213142648e6920e2382283dc1f906cd1fde83d87f6a20700d428d50e9a1d239ca880ce770902379a87fc1830be606ca87ec23f036143a687e86ed1cda39c402b8e7b21f61ff443e877521d143f67388e6d00ae39940aa80790efe1fac40190fb21f343e473d50fb87a6)) (q (ReplayFast.packedGroup 6 0x19948c6517b8bf245ea8c8c5c50331463e0a88076a31b19440d8518b9f0a1bbc7c05189852e0c02816d02d0629461e6e98055039e3a42379c4431e8113a637984e8a30b374c0a88f6ca233076477b91831efa073c74885ed1ba601540ea8e8103b23bdc88c81b122c608f41238e59230a37f288ccdd3006644628a9cdd322a610740238f20a30b01948885183a2e6374a8c0c4391ed945f62e2917ca2ff10cc7b6517d8de63e028bdc4431ce545e60a58dd2a2ef374c0e891759dee45ce0aa8f6ca28b45147c051719ba645be2138f6c8297052c7b6516d88820fca8b5c6f51f09454e6e98415083a454a8b4c1371ba5459e01c820b20c5459601f82ad0331458e02f82e1226915d62a987390ae9458640f8832a2bf14fc28b40df8232037a8aec3a31f19456e2a3858288cb3c840c78ed11bc608d4105846514a545663ef8318a2af131c1f55155897604128a9d0511e4144863389120a2a319ec7ad514f944a042c4dd514d86f20f148a4c35d046d450e84e87348fff15e429a47658eca1ffa88ed11d1e8144e60cc8e80a243376c7be511d88f23d6a88dc2e10475444e12c91108ffb01041f5819909761ff2880c1711cb10aa63bb8775204619940cc9063036244d41b882a903d20e543c087d505dd43fe02a913aa0b3199487c8e770046416287cc5f300c6199488e81b0a1ef09843009006a177018485d50f1864a0f12111c36703fb088c31281fca1c71e144214855852e0b4241ac83510a907e60fc85b2a1c3168c31d50db8c5207f604281fca1b31ba42c450d78bea4422867c3a906cd411687d84f5208943267e886e0a16f0d5c0b650b580be449a851c5ff1ff542662dd860ca0f30b6c0d9505f9fd6214c82d505985b6049a82bc5b90c193fde01d8ff68b87170c1f550518b9a0fca827c179142641361bd816aa08b1ffc820d0170a653eb62708faca073327c2a9502b8ece1eb2813c05b228540662f381b09fef119482f4ff58ba60fca7e4c3a705fd3ee604a802a9f6f1d641e64f918bea403273ec567070205b2448c74d0b1122162b3816890ff151c273487d8dde0f3243dc607082121d62fc8410814f029c3b048738e0a3e42433c055219d219621490d890bb1c1482843f78bce0fda42dc05520b1213e03190f0909b0dd47dc484b884a44f2424c2e310990ac602a82b0907f015443b459180be164241ec063223520ee1e990da9073018c89048378302410229cc7050a711fd624790568e3f1c1438f4195830206520ccc18103311ec618587b0835f060c0d7440187a610020d8c18303611cd638387348e631c1c398471b8e0a1c6a38ec7050e39034e3fa80d28f331fd43cc478790961e1a406c84b10911fae425880c8eff1fac3bf4767907e1d9a400c83f1001187e432861e81032194040480b90ca202a346c87b0d191f3e43d87ce8f0b22143c24781910a1e023aec8850eb9201e44288068fcb22443f247d391221f4a41ac85d10e91e76439879c8f0721fc3c1401190fa0042346c8670d19187e42d861e8b33213c2cc453d907a14f2419c8370a791f9e41c853c8fcb20cc29e4787907614f23c2c8350a790d463f383508f031f941a840d38f0e034a3aec78501a502063c0808080231d7400847678ece004273dc5ab0c7939e62ff840a9cef018c87f4e75884e444a739c3db219139c60c390b6832f17040cb4e6d87ba4132734c3d9209d39961d18fc8859b061c1664e6187b2411234cc7110d3107f60c581fc8e7b1c3c39e47418e1e1d023a1c70f0e8511761ee845c8353061c0d443f187b20fc2315c7130c551c9e38687268e4b1c3439247238e1a1c8a208c3db08210a860c682a089730f7c25c472b8e1a1caa1f9c3d907e50fbe1ec83ee9cbf180c739472987521ca270ec06f1fe938261ec90268bdf0d841ae82fe87eb10c42f7423b8b7606ce2f3818307ea06ca11ac23506ae08ea129c43104a5379e3019012881b0f6c276840c9bb717fc8094d7d8c4218ea417c4e121651e9e2f287a7105e42f254ec5d3224521661d38fb6905b07fc049481d8c0219723fec2a302091ebe2a085128f4f060c1e987a70ffa06cc20082db0efb13b409347378ae6411a2f7c03f20b63f7c12943f7a11a0fd683c860c826b35f42f790e102690716442881c826b35f41fa8e5f00aa17bc1fa8e5f0bce07141ed8e711afa04d470487371cd20fdc42b883f0efa1e3e0a880788e6f17bc0a890b4826b35f473887af026a13b489d877f0fd620c487c902a87eb435c09a425387a216ec87141c58f5e13b47388d7d0bde182c736844b07a6179402b840110021ff441f887d10ae1dd489e913b1cf2382485e905b0b6a39a41ec804b07e904d63d784ed1ce21cdc7308d7d0bde39940aa882d026a013c02a805300a2397c70e8de70312181c28882531cf6071416d914b153904d6732882d07b639c46be81550bde1ebc09a878f0a2239ec2f190b51cd221e41fbc04b0bde18342da85b91cf213841fb478f9cca20b42f7860b0f1e01bc0f0478f8f5e17bc7388e65105a35f470e878f1cf6216430187371cc2376c80c85e10bce39dc72f8255038a1b7c05d4ddb9afa39c40aa887990ae20fc3be807890b317bc305858f8312078209ace65105a39c46be81550bde1ebc27687371cc2382489d877f0efa1fac41f883110b221e43d690f90a6639e42bb81350a22) (ReplayFast.packedGroup 6 0x136474880311bfa0144441858d00e21ddc3ba90230cca21dc0d88ed1047a0a3c0ff9127032a3a02893cdd31c3200c48b28ef71bfa01440a480710eee1e0c0ff82271bc601fc0494195855a0652441ce191ba6459477b8149006237f4028807109b23a444418f770bce38646e991651dee05240188dfd00a21dd4182866510ae449c72c913910ca3d0289cc47b0bfe01b487e860c9107220c7ad814b1da238646e991651dee00c46fe916b0eee1dd4811866522e608f489c516b9ba601448c9513989b23a446e98dfd00a244e40d8414b9c32374c8b28ef70292136474880311bfa014411f814b00e23ddc3ba866510ee44e60d785f305c23d0472c84432329220e6e98e190062136474891651dee37f4028814900e21dd433287771fd645ac7bb91391da208fc43b81af0be63d047b6843922ae3c842208a1303b60c2c441819b13e944e66e9918122ca3bdc26c8e911ba638640188dfd00a2052403887750cca1ddc811916b1eee45cc11e81af1fd611e47a08f6d22ae3c842208a1303aa0c2c89c5173851e07540ff90631d0145ae6e98e190062136474891651dee37f4028814900e20c1442b85e7087618328b2cdd31c3245ac7bb814b1da213647488f6d087a43fc2f3830510ae18342de81d31d01052e26c8e911ba600c46fe8051204e1eb4182814b00e145168ab8f20a203171415980710f42066226cc4d91eee44040e88ef6a203374c8b991008ffb171c3fe5101a28a3a046fe84d922023dda8a2c4d903963dda88ec441088a4472349c693054144066e9803300a201c4874c777204641068c6918aa03743a477b45758aea459474045758b6a176c2ec91451e41103e23d8601081e374a26ccdd3236e3b446fe847b0c02014426c8f4100de43f42ba8f21006a01d43bb8feb20463db4129851b1c323e04820901b01aa440280dc5bb1ba600d41f584bb20363a048e187fd0086378a820cdfd1ba646dc26c8f4100de11ec30090fd00a215d4790803500ea1ddc7f591c51ff613b47b682531c32146c7c083db0c1606248208577094a471c72c811902ae079406380490bb20b3c01580970351471e08381610aea3c8423d860109b23d0403790fd1ba600d46fe805100ea1ddc7f58f6d1f0a146c3788f80a08304b46e98051208201d28e2d1b722a23b428d5c82509fd15d626c8f41236e15d47685121808e0fc22bac06f09bb448433d843f1eb513667b685e51ba610a46fe805123560c1442b84d920b63c8226ccdd3085237f402891ab060a215c26c8ef703923a042de90bc89b3374c8db8dfd00a210a48d5830510ae212c7c085e50eea419423c8f5b080213b43bd90170c1611ec6a4830902aa07947c291c10976137426c85350aee12948e291bf0ae947168db80c6a357374c03a8079006605548d58e80a38716f48b351c18bb6013485951bf810e39b2820d0410ef546de8db81cf1eed46de23d86011bfa374c8db91bf081f1054214840f1e8146fe6e98051038e3a048dec03300e946ee01a8076a36f46dc0e38e80a36f11ec30085bd230a3d0403790fd08f609546e986010b7a00cc3bb902303320a8c0e68ef7231a3e048c28f411c3a01bc3bd91ada02e1ca623d8dd31ff6198405d84ed0b5616743948f6d02aa14c425d87470d71461618288571ba63df621490bc88f711ec8d68dd310ae0c148c2447b9efa46b423d8f77236e3a042de85e10c1943ce87991b9805e014403a51b79ba63df48dc8e9100aa46dc3ba866508f63ddc3289018a37311ec7bb8f7d0ce2071c76851b7a35a46d66e99185a30a01e28b6c77520ca45b28d9c13700ed46c642b91af860a01d28d6cdd308f63ddc21e8f6ca1e70c1487951ab83923bda8d4c2472031469e21f9122a34b04c403b51a1829601da8b7c4e11eda212c7c0511983a6460c77b45eb8b9a1114891447b9ba611ec7a0916f1efa11ec7a085eb1ba6015c88c8ed123423c842e691a51d22090423b81b11eb61eb42228305224601d40178de2a34b46847908f7d08f63d046e980572232072c8d284771eb546962e684452246378c7688dd31d0200cc03a87772046082c8b381950b8a07447c08ef7055a38648d1c04b1f5946867be847b1e8217ac6e9805722323b446a3803500ea11f423b87770eea3fac811866520ca1bcc2008e9103963a042e3916707d60fa42ae919f895a4676237880b0fcd45b685d8f6c90db21b479050e7a302374a41fc5cd22d91bce2f690e688f744647688f7d08f645ec3398f5a88f744647688f7d1ba637f43798665107e3a4423d84811eb63d0403790208de71bcc77b91971ba601443ba807500e246748bcd1791c31467620a8dd3233645fe8bf8f20a33717348ccc04b07e5465e6e9803303ae3a02379cdd322323b447be86f3005a00cc01a8e811e42173c7b68155232e1dd403c841507e5465e6e98665107e12047488f41232301bc43646f38de63df241fc5ed107d463615791908de711ec240918d0de63d6a8c9cdd322e601c28c6cdd322323b440288f7d090246347a08e59203e04f403780711d221dd42f68665107d463624091951e8144667be8dd3230e44646f1802f03b2073c77b8e910bda463420a91931bfa091c0d887ad060a01c4240813d1e8239648cac06d203d464e6e991711e8245ec8c08f5aa31b073c7488dd32232378c01791871efa17b46e980750eea))) (q (q (ReplayFast.packedGroup 6 0x3db280fc0d705410c4e1078e81059e3ddc23d85ff014e01a487e860d0bce3a4413081c91c3a1ca477b4279841e3a047bb8dd3062600d40188f211c3243cc7bb85e51ba610a418980351e4200c470c82790802214442b8665060a407c03c42799ba63ddc21485e51002215c13c50f3a2de470213cc20f1d023ddc82b8278a037019c87b4313841e3a046e98f7708523fdc3ba90650bca1994200901f0ef61f7c053847b06263a4403390f7038e072416d901b1da10c4e7bb85e51ba610a47fb877520ca10041898665022639da189c0a71eee17946e984291fee1dd4832840109da396433283131d2239dc16d9019208708f4416c065208604aa189c0a700ca083c7408dd31eee10a47fb87750cca17948328401203e0c1442b877b0fbe1ddc3c1847b21ee09840e381c91da23bdc1078e811ba63ddc21485e520ae3e042ec82db014e01941da8313054620b482ecde3010602f2416c0bd002a01f441681a8a03f13b41078e811ba6407c82e8e5921e607248ba50f3841e3a0488c8e9103c639dc16d910722f141766e9813d021a3bdc73b81c91d21407e053806700ca3a4472c810d1ced3fde03a8dd2841f3ddc05380a508f6191c6e98d47031e00cc80f8f4100ae10a410780671d22077c1378ff720ba01da7fbc5bd00661ddc3ba90230cca20dc0cc901906e207a47fb505d814e01948b48e58841f374c7bb901f1e8210a402b803321e6378c88a905d1d2241f4107505d9ba6015c21491151da2073477b905d0b7a461288ac03320fa470a879c18f1eee029c23d808322263b440ef8261016e03048a8501f831e029c23d8069203e378c041911303be439e13080bca1b7374c02991b2a03f3ddc23d85ff014e01a487e8dd30066063c80f826f238607940ef87a521ee0c14179807500a6396280fc47b0bfe029c03490fd1ba600cc768901f0f4a0c1403c91831dee073474890d380aa01d280fc47b014e3b447bb85ff00d243f42de8dd300660664151820f1d22073477b918d1f02407c3bd905d9eda41060aa8078a03f073477b80a708f601a487b82590bfe43f48d6420f9eee374c0198837040a083c2de819908f6029c05286471a8e01547fb91af0f593fde2f38055203244d414983951f5b09343e183509bfb15c43a0488380d2376a3fbc03502aa445428d42539eda00c489d87f704a5170e098916d00ed132e26585c290db00d443247c98ede1f9a39dc30510ae13662f3860c8583434c0d840a79eda136474880a71e420b046e98dfd00a200d403a830510ae16947bb87771fd6146c8c545a58bce416a2bac4ed08150b066e9917f014f029c7b6414b8fc61ecc10c40a78296378c1608f770bd63d6c87380a68583374c21e80a7814e1e3c6e940a79ba60c1442b80a71eee10f416040a78ef6405c0a58de3014e012c6fe847b1ba617d42e685eb1eb6439c23c8f41088244c425d901f081601b42768e59027e14c20a5c0a7009613647488dfd1ba6052c7bb85e70aea3eb47c085b91eda10f487945759ba6052c7bb8dfd082a46e4182885705810b362d291328583136474885e7014e18342de85b91d0209e67c0824589c247020a5cdfd223a466c053c4d91d22374c6fe80511c3200c48b28ef7029201c43bb80a71fd639640a5858d0be6179c7a08f7700da3db44368195806210cc8ab414b89b23a446e991651dee38640188dfd00a2052403887750cca21dc768814b1eee1ddc81181d520823a020a5c4d91d22459477b8dd31bfa014470c8031029201c43ba866510ee3b443bd87df0eee408c82e8e81032a3c8402685db02960c6415191270351052e6e98dfd1c32459477b84d91d22052c0288031029201c43ba8665226a21dc76887772046417474081951e4209e47ad843b0bb6013416e81b1048a090c11e830510ae11ec3238d491a8e18342dc8f85224e3e040d482cd058215d404690db06ce0ecc39d83510fc61e043dc88811126084c38c87350d5e2c622bacdfd1c32459477b84d91d22374c0a580510062052403887750cca44d443b8ed10eee408c82e8e81032a3c8406482798bb601346e9803100a20524038877b0fbe1ddc3c48783018a378c03f809303fe1f24859830b110506566e991651dee38640188dfd00a20524038830510ae45ca0a5ce191ba6459477b814909b23a440188dfd00a206541d7827902963d6c03887770eea3fac332914510ee3b4489c8f7703c245ac7908ff70aea378a89ccdd3006201440a480710ef61f7c0ea91391d0145166fe8dd300a2386401891651dee05240a58f5b00e21ddc7f5858d1eda10e48c09144814f1dd433287770306458c17080d10b2a029c0d75181a2d63ddc6e98e1922ca3bdc6fe814902963d6c23c8f410882058c4dd516b9ba6386401891651dee37f4028814900e21dec3ef8777204609e40ca83af20ba1f24740414b82963b4470c8279032a0ebc6e991651dee052426c8e91006237f402880710ef60c143ef885722d63a043e48f2103aa3ddc2f39173886a42623e4c04d0f9239c28b5c77b0fbe374c0a49139855a0c62441c4bb01d515d63bb90231fd6374c01888830b6a173c2ba84351eed220e022877b0fbe0ebc6e9814903521f26151831884f307fc0ca83af1c32374c8b28ef70292136474880311bfa014403887790f92220c768823f04f1220e14381959c32374c8b28ef70292) (ReplayFast.packedGroup 6 0x2fc404f849b0ab24534118867d0af61754305851f0c762fd42d1816103c60474803513986f20f141ad8e650ab6419c38e869b06e6449c5bd849b0cfa182c37e816105f6078a899c379078a0d6c5fc8be70ac218bc38e871706e61a6c5bf912781f20b5288ec33f1535374e1bc827d1ba5446604f8fdca22b221c3e782baa227027c51350fd95361d6487bc33f050e0f32879c5651a8d43a62288486a1cf193c7eb50db867e0f32864c75920fb128c2c450758e321c6c317855f17c52a6e7238a9b051626ea54dce4706f21d8454f89bb08b2027c2b5856d15322a6c550862f20ea40b4551507586f20e7c326873311263e5c833869f14ea0ccc1e2835d1f8121ce4398732a02f222c790c80d0af5391e096817502ee0e14723901720ea3c845f35075a0ea3c8422c809f0aaa15ac2b6816717de2fe4070862f20fa0e7c14583c51cca0e845a38ba30c9e042439988990f2e41fe0568172a0fb0c24193833317462dfc14983730d3e3d6c38e5017a02e159c5df507585163c845fd902d874a1d3c1e5500f80da4012790c09f05cd391e096838502ee05d45138a130ace400c7238a211e4209bc115827d13c6403c51587510b09403e1cd85670c9e1d642c38fed091628a43178fd79fae1cca790c177144e400c09683850ace02340ba8a131c8e3c84515839f1442128c228864d0922161c3ab87331452224c2b0862f100e11ba724d00f090d391e2b8856f229e40b482e8125144a28ac50286bf1442128c32684911c92391c2fe90c8a0bb0e8419383c4a05b28ac510827d0176128c32680b913c612440568df4a02f0e1422c8a131fef05d44dd4fe58c5e2ee27ead0bf04293eb638386bf0526450a7cfc3a1064e0f227c2c6030815205e40b84829f0311447a04f779fda18b42374f6d831e08c2394c729090d3d6e7ea82b89e831ccc40b84869e430e943a883ca9def040c0b54ed19f961c6a748c7eb11313a0635787269cb31e1c44c4e21903e133270cc6ad0e4d378e1428dd387460f2a6c0c567209935c635f87309ad71d644164d498a8e138a6a3c56f0b0920b62b185848fc30cec3e3c28d07991e3614687618eb2162a394d00f02e5170e3e388188a6720ac44c447b8fd6222a232c889101611ba22cc09f02d9103e118835183ea18ea189c04b1fe90ba60da826285cf159c7f342df8ace05b2154c06d2029094e1d083250791083e107825300c601846b54253841e360402f8d70841f014c02a80571c41082602a84270be601dc83a840084034634157902c8223014403840a7808246347f2851a810311ec053820f081e220c7a080810be63a440e781d11da211942e1408185521e34394853308f6029c20788831e82094c10780a51ba6351c16f8e5906263b4413c85c303a23a448d9818107a61ddc3ba90230cca41948318e770802082410082e905ce04441a8876108b202022e1c0a71ba6094c3c6853305521ca472c83131da209e46f18083031e11ec0ed806721cd0c4e23d80a7081e220c7a0820f039e07641898e911dee1dd4332883885bf0aa4394853308f6029c20788831e82094c10780a50c8e351c03285c30eee1dd4811866520c6066423283711da2073c0ec91131d223bdc6f18e7703620a9410282df1f59119623d80a7081e220c7a085c30eea1994232806505521e34394853304a6374c13c905c85530aa470c8729081e171c2e28f2123463e022e1c78d23690c4e3c68533041e07641898ef685531ca4299847b014e103c4418f4104a6083c6e98d470f1a1f8477b81d11d2217cc2e1882d05524682416c7e11dee1ca48be820e8b8711ec053840f11063d0410787e11dee074474885f30f1a14cc12985c31ba51f863c687290a66094c1078dd3029243a403b478d88f6029c207888322e23d02394ce8108f6029c20788831e82083c0e58e910be6075c77b853304a6374c7b6842702aa3fdc42788670eea396411e866520ca39dc20082db09da20b2299c47b014e103c4418f41041e374c0168033006a00c401791971d023c8470c8de31dee061c0e583d90106454c7488f6d109e396426ec0651f3d119612980a708f608f41308e91088717cc0d8440f8c32083a189c2531ba6460c03b4279a0fa459a129c47b041e17d40538dd3009e014c02a8057230e39647488f4122ee09840e58e1d1106110c2208e811ff6439c7ad811f01061192107c0a708f6374c7bb820f1d02094c02a80571d223d040e48261038e103c70e8ef71da20b6c8c1878d00f1094e13c8f411eee11ec2ff80a700d243f46e983131c3214cc76884dd04a63c82299c20f1d0209e47a08f7708f617fc053806921fa374c1898e1900623fdc18288570ef6405c7fd84ed1106074c0e38ef71d22460c2f3860d0b763c847b6843f0a6615e47ad431384f23d0423d85ff014e01a487e8dd30626378c0178729060a3fda394cf771a923c842dd8dd304f23d041898de3005e11ec2ff80a700d243f41078e8110ae1f8430685e71d2209840e48e1d1dee0b6c7fb9183062a1dec15190170e521bf26a4c2791e82083c7408f7708f617fc05380691a9213747688f8504b2198483f8627205e4702189cf7708f6029c03491131da20c4c26e8f208627083c7408049030e0f6c0538069010600ac06a8e5908f63ddc2ff90fd1ba600d42dd90db0eee1dec1828feb202e215c1898f812206)) (q (ReplayFast.packedGroup 6 0xdd4853871ca20b07a4139839b0c9e47e43998631112647847f4848b220a21328ffc0f902cd47f631791fb89363f5a8fccbf917d247de319849b23c147d64dd91f3851a391a394c39b0ca211440568728a3e30e6c0f4865108a202b42e1c24d0b86121a7c5c3a31f1547be3ab8feca3db158438e51eb83d2052a8f3cafd0c662faa8f0c27321cd3e560b88e5a8e6b044c39a8a259f2a05ca4ddc249144a1d543ac874f137545463f187b304292b761ba855b154318c4532c39f22a126ee1bd8add14a22a8454f8aa306ea156c318839f067a1c744dd8881051a3e4c1e287330746193c5324add86f605dc5138af917f22fec1ba8631073e0cf414683c507462d1c327873311263fa47cb91cb0e3a02342aa816c944b0dec1248f9f23c205dc56e87c7144e281419e856705ce351c1cb83cd079202348f18a2504de0a041ad83a513c628ac0f4864f0d7e1cd44498fe92396085c4268371031e28a44fa86af05a52b761bd8f9f15ba273c1cb81091bc62b0c8f38af2a3d30e6c8f3c0ad0ca211442488728a3cb0ccc1e451e38c5a18c43198fed17d11f1e19e87c6a3c30cf41e6828d1375477e3698740a3bb1c1c3828bfca3b71e5c3e251d98ac6351a8ebc37b01c2059a8eac1b504c9474e4408f9323a30e6487e51cf86f60f228e6c5d90baa1caa7c5c2851f15472e0f482730431472631a85610e3d471e3a991c587123fb28e1c63122cd46de2b891b58e9a16128d9c5610a7146be1c48f86a35b0db43e687ef076e0d2c1a482190572460e3e787b68f9b3fa43e691829ffb0d040b080c702c6035403280af1ff946864069197892a15ea8c9c0e1099d462e228846ea30f0cd40b1518384320d3415c51818ea63a028bec5d100f5459e1c99178a2a31c74511ca23110145160709166a273207c26850f187261cc27dbc3a121e1391e19f8fb69bc322644068b1d891e15ea54dc3730d3e1c6a4adc37917e2436a22fc755079909267238a9b163a092454583851ffe2ee45dd917d177e454489c8bc116e2284c8a28459013e150c0b380f701da39a422f4463895a453a22fc69f06e61c142ae816112b62ef428f84ad09a2206c40f87e5110e1c7c22f84631bc1256e1b9895b12ae041c08e811f0056423c5ca808b072e0a4c05281730f261f347cb82bb0e3e063c3168238a2fb3f1c5095175823a05828b8c88122d33e4c889514f89a2206c7fbc4510fc902760368160812f027404b4fe58e0a1c74440888910163f942b18bb91776124422887e5097e11a27f2c71d1112202c44087051fca3fdc5dc5113873e43f27fbc69b092211443f2846907c212fc2718bba9edb0edc3f68a239f2643f204bc097005522de144819b03b522ce3569170857b1e1c4454249963a2a6c723838504923f1c2b38ff702d6460407c82bd11662814149830b144645f451448b39c8e2a6c58e82491f8e3fdc1c28567116622dc7d2914e857b1a6c8ba9171145109261c28179072225e48898a9f144e05b47ee81671ffe15142aa8bf901c203e407b80ed17de1c141b78b7f0d3e1c6c44088870f223e4c3df87cf057a0ed41858ba30512031c05282490fc60aec0f38f6c84930e141a6829122d20d9c1d383a9168e2fec1248731035605cc35d810706050af61b7871b111a1dc444387cf1eb60af41db82910526063c1378ba3046245a61ae908f023606e417e4b1d9c8e0c2458e916902f2460c8898a9f070a3ffc0b68fdd02ce2fbc2aa8bf901c203e45bf91858526459a8c1d16906823f1c7fb5181870a3f1c2b3816b01f227d28bfc3b70ee61c728bec75320f945e63268fd6a2ef18bc38c4a2393ea0e147ff856702d6288451180e10aba3d6a8bac9f51ffe1a7c5115169963a0c2454d8e4722d22a2a8b8c3870ea61594393516f8e3a45b623d8468a23b1afc177909ba1361cc27f2c705223a22047f2871ca2d30ce45b8829322d145ae2288468a2d32dc48a88fff17822eec2af914522cf1a7c7ad488f911e19f289cc37f01f244e28b2c567229d455e2b887490b09454e3178468a2a30e1c2b684591425453e801816b00860264076802aa28b03841c2913982ce027c5094f5b86e63d6c38d4b4591023fbc2434b1d9536391c58e8b451fee0cb45024fc7870a3f1a58ecb1d151544ce7c98732968b0e145a2511d89561f942288bb8968b2a6c7238fc7168944562b88582a1fb19343994fc78ace11625a2cb45151605e454f4b45968a0cb45d14b4582f22c761968b9492f3256c0bc897895370de454d8b4505162c741d28fc6963b2d1458e8a9b21fa2fec19f828b1f6d43f688c8bfd05160de42ad8f87013e2fcc0b380e101f22e041b9869f0e36221c3e790fd078a0d741d08231174a063c14982baa1fb0c2419282b905262e927e6c3a50ae20f243738740968b2a6c58e8b449f330cec0b04b4594560e943a78b449ccb3e6438b4b4586f20cfc1e44b1d95360de487e911d1cca2c74137828b168a1d545f8cfdd0ada08ac7f64b45944e0e7c4f18a290c9e1ccc5108897093618bc7e64b1d9cca0de41e683c50eaa0d741d08bf116522d1c4f18b490ab63e1c04f8b451686059c118862f01c203e40c78b1d05260dcc34f91150e392fc61e68755073e193c3998893112e22647cb8863101a2fc4316914d013e28a43178a2097e30de47c383cd0eaa44cc1e283a106ba399489c8a2917d2) (q (ReplayFast.packedGroup 6 0x9ac545824915ca25dc331856716e20dc42c38bb917de2eec57e8bbd1a8e46dc3a98ba297df1a6c35691b717472f045e1917123912bf65dc845109160dc407184ad0a4615742688fa110422f044058f768b0f1a6c3bd826b151625dc3318567218a2ef457e8bc116921ab42c380e117762f0c5dc84ad0a461c1c2ae914e95fb1dec13589770cc6159c1248ae516e21a6c3188afd20c12a7e139864f1d9928962b08465239125e61cf8a2492ef05dc0bc8a8a8cc72efc0ba8a9e84d71dec124866312f209ac1c88179144e25dc5f74b7f8ada47125a4c56d23dd25de34d8af906da09dc5a4808d012a026c5f3897716fe0e0407c816b0ada2fe48e4888d0ee20edc184816292ef2be45f3863304ee1a6c4bb82a3166a2e8c5fc856d23de0384076802b242a46b25d1c63304ee0db48e48889111a1ee43b88b81076e2d1c184830b17460a0c0da81da96932be413b869b06da25dc7ee8bf90e0a18c438c8881111222343dc8771076e2ff45a48b7e97df09ac0bc8a2715f20e444bc8ecf23fe3f745fc836d04ee0e4431891c317de157c38e888d0ee20edc44487b911021c144bb8b49969207a45a382831ff93b3e57c827706da25dc046809501362f9c3198ecf17f215b48f7920701da2dfc0159215076e1fbc7f48b8104362d1c0c7880f86820a0c407521586120c2c7d28ba29d9f2be45f38633011a09dc1b687150ac2190438e8889111a1ee43b88b8104360edc5a3818f061248545bf82af05063b3a90ac0f905ad2e061b68271170147fe5fe8b7e84d709ac5dc49578b561ae2135cae512ae18cc1354b358bb206a24abc37506e22f045b887bd8ada481a135cae504d61ef45e0480f836e076a3deca1312ae25e47ee8095013615b48f780ed00560e247c38bbb011a11445df849b0ab211bc402880f0f7a472c59a80b123fe1f941a7821904de481625080caa3ff12b45de91e3823a12f28eec3ab238f1b442b98740897b0d040b0426b977e1564572870508a2126c29c8beb110222243f2880b08d211bc25e808d23862eea133c26b06ba099a8e1c0fb225d2ff61c091fe97d7156480b8538970307a410c4afd91023e4c2c1857122262f0a331c3410ef609242b392090cc62bf45e08b8117d62ff283ac78711162a6a7d0c7051772472422882bc97fb2f045b88bbb0d3e2b941b8871b17e722047c99113236e2f0a5f5c0fb02c52e062b08bb895fb159c1c48fdd1f0e2eec5dc92050aba0234572848b0c66114423788050ea646dc6a38bc3177a1c1c57ac4ad0fc925fe0da83028cc7159c57a897f0cc644545154663849225fc57a8567236e162457e875323c60db43208bfd1f422fac24886631d7525fe57a92090ace0d0412491b715fa2e04515816317d603dc07680fb08a22fcc2ae907506162e940b0811f02362fdc4bf84ad012a3f745fe91dd057a14e283ac567236e058c07d8bf317d6114457e86331cd2478c1b6848b20ea19045fe8e9b0cc721741418662a0eb15742458fdd1eee03144028cc71d2a487474c4fbf8aba11ba5f4c2bd0e392f8e0838b7b814a05ca57dc0fb09c92bd6124834115e92bde0da85ef04c92bd657a839121fa3f2c2c487530ace160c2a392090c822bdc5798b7b17d218c4830869b0d3e430c5f14af78c9a3efc2488be515f6217431783b51dc92bd657b87070722058c07d907515ea2bcc25690fd0aba114472c507589162f927bbc56707123f743a9808d1eed2f962b382772386459c3168633238e2fa257bc56720ea1d4c2c48d4717ca122c90c8af6a0eb159c1c8920920ea2df457b8bf50c6209dc87e91c31126122c7cb858320c2151c34d869f21862fb283acfbf0ace0e4490490c50916058c07d9215159e2bd457d869f144641d290ad21b242a2fa290ec4bd0fc9486e318921984ee459a90bc5cf0351485613b863322cd484e13b92118c66483e2489166a41b15c43a6920b87561d0a904c5671f69481e07c91ee97cb2bdc3198be4a40b1d4c2c445878aca15c43a48586a3df0e240b551e384ee2bf2864ce9108dd093632b824c9f433e845fe504f8aca47ba4fac3a304c925fe4c1897f005526ee04681668ef726ec124877b219227d2514c33f0eaa0f224fad20506f6273c514856d13ea1d548f149f5944e15b482780f913ea3f74046837b240e1ecc7c9833b1fb22b0c4f191271455481e1b891cb13c63f661d18fd8a40b0dec3828715067e289c4e7855b0c620dd438e888111121ee490289e3073609cc0f491cb0fc60854046816701f212a43208a2113ea126c1528ee4a40b289c2ad89cf06ea18c438e88811f260cfc1bd83a307921d3c8898a2a9f9b1d441be85651f9a1c9a864c77b2191480e1d091f8a4030e8c1bd91f9867e1d641e451cf867e473a8fac37d1fd93e8e1cf8fa28e6b0e7c35f8734a14f159c3a890a6a3cf07a4056824ca27344e444351278c9e44161cf8732a14f15c42c24b49842a2d0e15287e295870e943a583c88ef726ec12491f50f8e1d543a7877b158521ce326887295870cfc1bd8bfb168e2d2c5a48b430ab62b0c8b8853897f70e8c14283c48ef71f1c3a78755067e0dec7c3839b025a0a347db83c506b61dec57c8afd15f62bd4579855b0c9e18bc39988931f2e1c5c54d869b224e2b3a3bdc641073647741d7827303d244145fd8bfd23ce2e942ad8e9b1b2201e43bd87df0632) (ReplayFast.packedGroup 6 0x40ae031902b08854bd630c81e2a5e706ac0528262a5e30a4c5cd52ef853a42c27d6c3950c9e3eb2976c2ff0356092a109c34d054a084a88ec39922394bae3f4888d0e314ba614e8366849f093c2f752e78d761bfa972c5cb0d714b8e35885b29d030e0c74052e1808a010c16852df872643f296ec36d0429499632c9264a5b7006c00980a2a5b311b423d91b28807100c22552d78b9e172c16b52d580d6099a969d0bf0e314b462ea863c8d4f0a5c35986a724b941ee389907aa59f1abc3a38afca59b12dc2a952c58c9e350a35ac6b50ad64b128efc3a923bd4b2e1ba8219217e1c7a964c0e116914b1e1698367031e079c10a52c582063e72126c39d04994b0e0e284d0a57317d495c52c183e209ec11945ad81c2058a2d3c5a70b5a197295fc4b50d961a9c14d52bd87c63c2a07fc37f01fe02840b352bb91023e4c6b852b98bee1d128a1c2dd22854ade15f8366a2870e54171824322854ad6070815ea56704f46e352b18c320782957c2871f193b0e7618ebf0cd23b02956c4150c193e3e1d58f8e8a07148c281526d8ad649b2953c297034a216438892a6a10b421435052ab8532035416852a98dbe1d12953c29710b20e9c389925ca54b196c8234f8f8cb619647c752a38d66068416b52a1836a0bfa94fc11d080a1462075c3e308d9039e075800301cd4a760c69278a5371c4c0fa8366834b0dfc0d286b305a54a66318929783d2085294ac1a50d660b5a949c4b321854a467cb871c8c2b185435986fca51f0a440c782d0a15342a40098ebca51b03cc07f802aa5170dfc1b082bf04614a260468b80a50f0bec0b0512d8b3644b2942c1f50cc14a0e1b0835703f14a060898ab4a4ff0d841ab82d2975f2a140858baea4fb157c38f429b85361a623b4c769007d2436484890d0b6549ee3188b028e6f1b4439b5279853200aa7c7c37f1f1e3f0c14d85b2a4ef004c93acffb089549ce0b5927302d907e67e181f906cd02de1c780b6a4e7010c051527182da05ac0218ebc816f0e345974027804216cc01380b6a4df157c318871ca4db040c0b7526b858a08d2934cf9724cf0dbc8f652658cb616ca931c7b9170149860fa862a9def0e0477b51ed8c5e47b292fc6190e0149762d986d703820bfa36bc6cd0dae16ca3ddc46f0fd61eea92dc38102d549660cd81e4a3c30e748f05101807a4402921c41b248503a601e80e8a44f01549134bf380aa2fca767c4271d9d41de2139076847710c411d514f8d6a453a91dc5d707dd47262dc8f76a353171491d4a2986fa28a257dc4b315f5440e0588bbc8d6f123c35b4131806204c25f8c38717e143fe21e90fe90ef01548d4468d80b621da30fc7090d1907be385861e830b06140f74d71873235c2221c06308852a6e2af8a9a95870df456144cb8866440a01fc03f0995455e1ba91c888b30e1422c4ef78ad63bda41dc56522ad0186030883aa0c31d7c830524586f63e1a91fc5d524890b0e161923e905f175c417504f86fa413a57ec56d15f921ee037887a9ce301347385179892a45e292bc16d14a2028a8a7c2970206453a858c1b5216149562b883a90e8145961c29164a4a7027c5fe52518da60c02927c35d06a60a24119524d87023e1a925c51f0a050ba61d382e8a4930e4c32782751fad491e228855d0a791b2636786c8a48b011411781a8a48700d42dd88650bca16ec85e803510a621447f5906507d6148c7f25241806616f443240e989920acc074523f81ae1a4a80cc05520311ff67f590230ff920be025882ea47b17fc32e523b8566066291cc013202548de17081b2a46b019405e52338676076a844c12b02b900860109088a1ab43543d25231889a0922917c5bb07d148b621f8ff4a1bb10fc70447698ed24372915c425049148a620c8248a44f08fc09e82e1022242040d74595886a0922087c41d049100460c18665036206bc2ca810f0021489600980bc8fe31ee43f85223827e13dc10452218eaa0f2a90fc6d90601486620d8248a42b00bc03a52078d461c9a8ffc6a30d3147be0a482ad14e9471603a90810de545a68b4827504e627328b4c9c904ee27828a7c32105a925de0248976a0ef015c83b8e749fcb015c2004fa18c42420a0eec187031207727c1c5a30c7d3dde2f1860c9d9f015c5f9c15500ed2fbe2d1864297d313d41044be5887209225ddc7a100e12ee68a587fa8263014c09880708ecb13d43b290fa95cb06d419481e295470f7c1ed851495331c4c313855294a33f740218b4892ef0b3c59a477b83ee09a235bc55923151aa635486b70b65198e22684470bf23fea1a3c76f1051086e2a685490a2d085e10d8347042d14e60bc88ea84d715ac3a986ad15f9092629c817504d62a64572866304d6092429c81750c662942331c77b04d625dc331853902ea092452882770922459c3a68aa295cb14e40ba826b0ef625dc3318567049229442c4848b17ca46dc55145878e0a2fa229cc77b17721dec124826b12ee198c2b385870a722bf45728bc10c6a15841ba86411fca3e0a29cc77b177609ac1248ae512ee198c3a985389787188c22e4bbd8506032a29ccbc3073e2f042b08a230a712eee3bd826b12ee198c3a6877b04d625dc3318ba38ae22dc62b3858495fb0e243934a8ba2d220122c3c77b04d6161c4bb86630ace2ee434d824915ca1abc5e0837517e647222c3c69b0ef6))))) (q (q (q (ReplayFast.packedGroup 6 0x3d3a028c0511b8e107478c40518832109c6d5401180e6105476c86ed0dca1ba477e8eef0c2e0044025804d1c22399c6ce803d084e1e9476f83051cbe04c471e4011882a367421c84271dd23b7c8d3922d22f6397c8c88ddf1df237bc71e8e85005e014403f813f00e21ddc3ba90230022065c11f844480e71bb43748d9d0dd21bb476c8eef00e638f40af8edf027e1b9477e86170c3209e4298914b1061057e37486ed1db21b940398eef1c7a04fc220815f107d111673381d51d3d057e77e804b009a0b5c0af8e111cce0acc53a427989761324898804b1c2101ce76c86ed0dd201cc76f84411cbd01ce76c86ed0dca1ba477e8eef0c2e01cc25d84c91c22012c30c913080e71ba43768eef00e620c43bf878e80e71ba4376805704f201cc74242799db21bb437286e91dfa18640e781cb1d3e399c2e2803304f2377c2f58a9d1dd219e477c40739db21bb43748eef00e61ddc3ba90230cca41942228ddf0bd63ba40a887fe888b421c27685f30dda1ba42228e9f0d1a39dc2218def05b6410a222ced90dd21bb47778443047a11146f784811df6435c0ea8ef9032e399a222c1510a6a15dc2bc8ee9088a030c253407380ae054429a85791dd217ac6ef802f00e514c609f84f70a613b6637486ed1db23bbc3728efd1b3a132c3fd877f006a4f2403a805700a63b7c71e86191cbd4f3602a918ea10f17cc84353c98dda1ba476c93c91ddd164e350859322c54f2e6cb813b1add4f262198d9ca78f361c20c8d88a78b0a141e653c386f602ca9e0c5470b014efe7a58f59098a3c3a510c49d1441380634f80ad1c014ef69de815508663b629decdab1b3a10640a08db71cbe35ea9ddc52b04914ee620e813d1e6e397c72853b78ac6138c2a38584a0c30dac13b863120c14ed63a98afca7671d5c39353b18ac63e72983c293260d47d63aa91f4a73b1abc9ce53af84ee0eda9d6c30b076d4cf63aa933ca7570eac39f53a98bf2102a84ec70703d2427489353a795361a7c89c52ef873e05ca971c34124bd3b3e0198ece8e4b0e1c39251a9872e4b8a8a7c32925dd41661c0914e807b00f48d447a780c61e9a02cc06520b1004602c80108b0f0dbc2c347cd86e21f32593c399164d4e961c9838f071a2cca9bacda3085a3702948c17926e903be1b7929081bf03bc06f53a3a36627329d0c6070b6518ae5e9851f17b107ee0fd862aa73f1fbc1db538fa71a368c9c78dc089cf15342a184e6a73b0e0c395539b86b60d4c169539981f2058a9cbc023002e028a9c8c18727214e562b6872aa1170ddc845526d870249b29c9c4351e154e369c68f13083a3cc29c8c18b04654e3e20d8daea71b10a421a8f00a71715642ab8bc4896f15642ab8b4c81bf12dc06f53898ab2155c51653878ada3f740419256a70b172c2e782d2a1370e6484d82f09827304c5478527179d304e296851f15212ac69c28ab10a4e304a9c2c52d0a3e2ada94ec177138d4a361c0929d05aa0b4c0c3928c8b1f061c2c75381830e4e0214cc5a10b5e190a06fc29901bd2fbe2cd8beea707156c2ac8a32a70306240ed537f9e523d242148db8a6fb174c1f751258ba6449236dc3a90db64c4a579c46715e5433e3878297219d4dee1b6836f121d4de62ad855917954dde1c092799f8649e41b3537582ee23729b9c55b0ab2155c601537182ee05e44dc536f86da0dbc4ec4a258c6a0dd451252f98ad61162940c32d0c224a02971c11302e51a9635292e28f6b472c3da91268ad315a497c536d871e1c1c13b836b03d2449c449889b1fd24ca43b892dd054a0eda8becafd22fa2dfa9b5c5d10c7d4da68938fcb23d94d9e7e5871c92af255c31d536585264ca29b1c11b037e0c0a37cc5c90ba21be2940c1bb03c52ebe9408bae9fb717247ed4afb8ad62bea059c56b02d9009e0598026a6c30cac0da85ef05d14d7e2ec86b8a6bb01ac803535b86f640b2940c10925014bb69768b8ea5470cdc951535981424d5e07b8166a6ab005400980b48e4b18e43558724a6a706a402481628387046c19692070dae16cc0e18302a6a30dc49a7c29302954d362e886b8a69745140b352ef822e4bba3f9c7f31ae14d261b7830b15361dce3b9906aa68f05cc0838160a68b224c893534383d23eb288ec11322394bae1b88205055e0a949755341811a3f7299fc6d902454cf61be834ca6770dac15c533984560a3a99bcb2106162cba99ac7ed26673e4c96f533186de1c72997c6cb096a144a996cd8d1b1e10946c446958c061a52995c397073e2ed2994c1e906e21e0238fc3730e3d4c9e2ea81e4a1630cac858532581761822991cb4914a20412990cf970e320aae7f487810556085298fc1e906ea1c147f48781054a4a6298ec33d079149ee93d8c0b0c662c5293dc62f24f5481e1c39206a637067c1185319870e0d9a059c025003e02ca98bc6d121c90bbe18682eea62b1d3c7cf46978d2e12dc1505313853e0bfa15bc293056d4c4613d81b5074e3f4a987c4e509ce1ac41f9530d8b5216bc32e530b8d3e157c0718f5a88bf0a1c19e845ea5db0c2c5d94e1986e647b21a6c5691c310a461a6829125d94c26326865116cd4c1e086911c86030a7418053058d7e1ec2815c3d320554c0e19582fea603109c2f98866a5ff441497ec64704d94aa61d492a8878f0e8419183c6a5f717e42d952f98d5a1c8a97bcf93224d) (ReplayFast.packedGroup 6 0x83c3018d3f192642d409e87ad060a01e421e8d328fab10d48dd420f80aa0f6c3898711030e065c2d985b50bb2083c3ea85e700aa48dc3068c85192232243d188528fab083c6458d031a7a04f401a80770f571ddc69487a39fd6132a107c20f0f1f340c350c4331a51083e21e84351a0100b629a81d506c60d7c17e802d032e164410787a30d4230e4615911b18611a863d1878f0d411e8e388870f1916324c6438c85029a1b84276840121d601ca3c7c2e1027a1e3c41c90b51a251e3e388870f0f561eb4865830521be01dc27680350dc2342a350ccbb18f632d4659813d09ef16ec436402d8a6a07542ef802d197630ac63d8cb508521a8427b87748d4304f4214807889ef419485d8cb8805b14d40ea802d0bfa34fc6208c931a3610a485a813d226d00b62ef820f0a6a07541b1835f05fa182401682e1190e323c35088510cca1944221402d8a96153c28a85df226a199442887ab0fbe166c0ea87130e1a1e8c35084f7047a09ec31e802d0f1e30e461e8669187500b62ef802d187243bc61d402d8b36177c09e8867005a0c523d1c5df1a261e8c82b8d1d0dc634623d1cc330f3f10f468844f78bbe44d4332885103aa13dc350478f827a10a418a8111054639c2016c2a3005a06a2350cc27191610a482b8c950dc6324227bc70f09ee105442786a11666193469746a18ca234ba27bc6a109ee30f469d878b8852092227bc70f0c9e2ec427b8ba48d432ca459684f789ee1a366948429186d14d60f186110a69164e686841d188914d60c3836306be0bf40f185cf0a6a1c4c38881970b2616ca2cbccb11902339c41e8cf48b270f6c2c886190a96153c1ed851d06c60d7c17e870f128e25d44c186bf19ea330c1708c928b23164461b8d11083a34022c8c5911862109c67d4591883210cc61945358e261c442a5870f0bee1b8455185b28a6319c469244c98daa144a253c0b901151116222841b084a3402222cd11086233ea220c6711aa50ec60c28d3a8633180c28886e0862f19c465f42f18d3618b438b42bf8bfe199a14ac66f199a17fc66d42798e261c440c381970b66340c2ec803f1a79082e2fe8666832f1c4c388818707b2176c2d94185847a199a0afc677197905362f285e7196904c63388d16822b19ec69241119a26340c20e8c3881d316ec2dc8d0881cf0df49d940d18036117203fc6330c6228ca039c5bb083642f2028c37b02cd00de15f901e80231c3c7c7400d870615948c04009806a16fc1f540038012105400886ed0dd2000c9de8f192772371a001c6e90012017c0398051000600443728037001a073c74784331b05017e02881311b6d003637486e500220024001805100e600dc8bd805f030a375c6c98d7f0082003202fc035086601fc7b98e8f0222072c3bb8e7f2046463201bcf271d0e36ac78481cb22f639ac6f8803302221e848c640038dd21b943768011001200dc20a80e700be3c9c00181d500a24ef46d58e6b1e1200cc72f80d10401000e01b8f11082a3ab40748df100b608fc02893bd1b563c2472f8e3f05c2489c0d780030f56432c08a84ed1f0903a68bd80511e1103461708e3e80bf1ba43728011001200dc07384150866106402f8e5f1b6d017e37486e500220024376803701ce1064219841501d203440ea8073277a35ec6db8d9322f60b8402f8d5f047e06bc3d587df062e0ed46c940e98dd21b940088009006e039c2198dd681a31ba43728011001200dc07384c5086603a415780d11af503a63748d7e81cf06ac20a8f191ee63d3c0288dc71e6e00d49dc8e5f22f6394403f82e102be08040ea8e7e806f122c03940098dd2002401b80e901ce3a3a074c0e9029a11020c2c1cb1b05053621c91911b0503a674680e7a322110201bc0090dd200dc22040d18282039a01bc6e90dca00240688037082a03a47048e7e81d31ba4372800901a200dc20a80e90872382409a40e98dd21b9400480d1006e10547048d7e81cf0b8418a87db01ce19942c840d19ee63d8421c8dd6806f00443748009082a397c06882e10c2e0abc2e28037226212ec073831502824aca073c7dd0fb621a4332859281a3392c72884391af500de016804b029a0802004c41520a2002420a85f724710036157918d0f461f7c0744009806e1ba437286170022003400480d101cd03a61da831881a3111420a83f31c1200b413c918d0f4a0c1406840e79d1e109c74440d1805a01540384037801a1ba437284450c2e004400485eb082a1bb46ad803703aa09e415785c5007206643d1878b1cc20fcc25d804b01ce35a201bc4151c12076a006c6e9001a0042004c5eb082a072c0e78279088a4664004400d829e054c6e34009829a065c06880091ad2356c01b803d04021e8c0069158801300cc004918c81a3371c79b8e1700ae4402006c38d0f4621ac3c5879f0b8a06ac35d80091886364c6b48d5b07621324074820b0d42003406882950b2e35ec17882fb0faa08f40c2878080131e9418287a30f163b3c70980e900124402222cf731bae109c7a344418882111479b84231e9d111621384391e5d11066e38dbf083e36da0a6c4411b8e05346b4444182aa052470b42799afe39fc2138e6e832f0ab41578e1a82bf10cc01a8e8f1d8a489c72841319e1210cc79b407f9bf210cc6f8407380e636ac6e3842b1b7d01ce039843908663c42039cf19085e)) (q (ReplayFast.packedGroup 6 0x16da160c06d0b2e3fea069c07d1866179c388870f01a62144332908d226a310416d831881a7169461b407d80e616ec20d806307ee31041e885e70306041c381870f10a6214442b8feb0cca41940d89135080208f416d82dd09da43b461e848108fa11dc32a8c23186a1fe40329111018643e42578c2100fa00ec3b383eb07d21574923883301a600fc30f414d848a182c0f18133029a0b04167c0350b76053c43242c188521794167842910ae0c140a78078829b091430581e3026600b40c3814d19660154160910d0cca2144206843d1a0110362f382cfa1de1f7c68242c199f61c443878d0b081a14443018e5f0b6a1b8420a9078829b04cc01685bb086a0b042ba82cf1fd6214c30684d9029a104c66142cf82660b0421a85bb0bea0c1442b84d9059d17d609982c1059e01540a787d48aeb10d42dd85e30c1a214c4288feb0cca4434167ccc1099632e2160c4350b761c4438685d90582178c306885310a2215c7f58665060a442c88684bb0d720b3c633814900f10b062ec84350b761c4c2a887110a961514386818705820f6c2d986950bbe183442988571fd60c1488585750b6f12ec16786b8858310d42dd8035196a136442b8305058234422baccc318ee01540a487d4881b1c4c2a8854b0a8a342c67d83db0d290916099860b03c610342ba8245005a17d406a86130f461e9c2db85b90fbe35123d3c02f085213644328857025a055418287a72372019462e4245848a17d23d1c1330c16078c2ba8849029e1e8a424c1970e1a16dc2dc8c511a8a089c5f747a38266182c0f1840d0aea17d4309842910f21362309c42919720554309802f1892089c4bb8cc110f2212a309ccb902aa184c43282290b7225dc66045f58bea319c01887df0c2517d630e8429032e177c38785f50f4610a40188c7118de443c63b85fd08ee31d22fac61d0852065c2ef804d109200c42fa8c71018a089c8878ebd18ee31542fe848118e92126214870f0f47219443385b70ca208f405d87df1a8518760aa814918e1184e65c8cbd02aa16dc43245f5805e00c46234575881a182c0f181331856065c61b8425221e31042fe8574881b065c30581e3081a30cc2cbc5ff0aeb1ffc61e440d8266182c0f1819707c21f7c2068cb51a2a01542db86691a2e17f42ba8d1a881b065c2ed83d90e2615442a58545030e1a542ff840d1aa219a4040440d832e17fc1f0840d1a8632fc2db80550aeb0fdc21e8838881b176c1f086690cde21a4691910d234e1eb46268305005e34b4160c43d17e504ce0998ce5032e0b0467385f90bfe078c2068cea858304cc67281970582184467542c1826633940cb8c2f19620154305842903c6177c38787df19de19a467890ef10a2199416041338266339c2ba8ceb185e490c6744575985e04cc673841d19620d941af870f030e07542e78cc90aea184c2fa826519e209043268b4a8aeb3324658871306ca1c441af870f0b6614d41328cf10482193449545358e1e169a0c2c36506be191c12082650c322472099c7130e22061c1ed813319d6173c97d41339962061c0168c2f00aa04cc67a83db0c16078c0c285ff081b33c433487df19dd06162dd85f1185e0f4402a81830e261c4438781870b6617542ec8cef19e645cc343885310a21fe4332861d03620614678413387b61c4c2a887110a9615143878e5f0a22180c34a84150dc216d430b82db036633aa016c53503aa00b46178cb119d6320402a85e7026633d4206857519ca426442b83050faa04fc6744575985e0754675840d0bce1c4c2a8854b0a8a061c1ec85db0d2a339c2ba885120ca42ec67445758a96061c1ec85450e2615442ed869519ce30bc0ea8ceb081a179c2cb8cf30aea08a48778cee8b2f212c67445758a96061c1ec85450e2615442ed869519ce25dc6358031244633a2206c435085233946738603032d04ce0168c2f19620154640853503aa33ac86687ad0cca0c144288133081a10f4674440da39233cc4bb8c6b00624692099c53503aa00b46758c2f045233bc20684290266339a206c6bb0b2e04ce41f866919e100b629a81d5005a1e8c4278cbb191601542f8910d027a1eb4182886d1a0600d403b84150222216c151813310d62cd40d48d3d0b3615d4424413380260124639840d026521b60ea8cbb221a1eb4182813d10d639c4151885a90d7075465d8055044e21ac625484f8a6a00b442787df10da19a465e486d8fbe1e8c02a910d0f5a0c143348c8d027a216c151886d0faa3412436c7df1ce2089c626886b805e01c2434ccb71966437465a484f805a14d43d185e30fbe213c65e8c7b197e16dc435860d10a24194030886890d710a4434c83f1969213e3ef85e300aa42343328851109e323c64690ef085220fc64347df8e261c343ef484f80aa42343d68305027a01e409e8055211a1eb418287d5087a10a441c483f8e261c3c91e48399a22340469785ff032d1e8e0ea8c391856309c3d187ff187a17fc619883d1063109461b47ff8e261c343348c3b0fbf08a496847a3a19a199442887130e221c3c0c38197186201cc61983db0b66175461d8669041f197461e402d8a6a0754016820f187230ac6138c410bce42d43018665032e2144618905b186d083e1ed87130aa2152c2a28187041e32ec63d8cc300a604f43018695032e17646598cc10faa32e43d18776841f) (ReplayFast.packedGroup 6 0x30c420a8e08805b00040e9803f185a00242f385bb00e6183461984150ce200b461e403f8012000401f87a91fd601f4099800900fa03a4004803f0cca21447be805880fb002402c8429007e199442887ad060a00040e9807d033e44f466e419f8002002401f87ad060a19944288059085201f402a92150cee083c4258c51033e48fc6a2420f801242f42dc8d3080fb176c388870d058e1ae427086f1044e34da02cc03f0cca21443d683050f523fac004800103a601f402c820e844f43fc63c405980b2065a03ec07d041f04cc1078ccb19a2132c66e420f81d2136421e84350ce220e2099c7110e1a0b1c2ec86b909761bc468681158b7610d4885407d8916083c03e81330de20452107c5e7255a382202cc0590cf60a5202ccccf1a1e17fc298403f80aa002400081d3007e10f421a842900b10456220883f1a3901f62dc8d2721ba346202cccd10de620e201fc0090002016401f86f11a1a00d403e403f8012016408a820f00aa00040e9800900b200fc42b830510a2419437990270bce44d416d9019047a341c62d8227219a3214032822919f6421c276910700ea00c463642298e261c3c15f42279a0e1c4c387820b1a15083e0048059022a215c182803521a5045607484d8807f179c02a8ccb006a16ec03e8cdd0c1a16ec42988571fd60c14885803f0faa12ec634812d00920b1408280d5026e31fa03ec5bb0e221c3416385d90d7212ec1f58fdf09b10166004800103ae074c38985510a9615140c383d90bb601f408a80590d2a337c8e48cdd0de2338202cc115032e406411e8ccd227a337437380588267176c388870d058e1ae42708c6921fe334208ac857060a01e40a88cd080fb015400486f300fa04cc08a419f8bb61c4c38682c70336190c6a24133833e002203ec0090bce409c02a86f300fa214442b8305242a04cc0cfd019032b08f48564133a0ca176c6318c4f234e03040418d2f1a2e43e485d8065191d01f602a86f3032e176c1ec80090002075c38985510a9615140c3807d0bfa1a5468b8d2f10961b9c6a7407d832e04cc2ff807c8267065c86e860880fb065c80c823d00b31c3c992402d8e260d941af870f0bfe220c1318666801300040eb8cbb1872074c0168c8b00b201f4681800901a70534689407d8d4230e202cc1d7187201540e98cd30e261c440c380591a0600d403a87770eea3fac33286f31a7601f468983db0bfe16cc2da85d9221634f42628d2880fb488c69440598012344c41e80591a7d00b6000832b066e0d040eb8cbb1872074c669802d1a0600d403e86a121a60f6c61c80550e261c440c387770eea3fac33286f31a7617fc2d982790b6a068c639910b01aa455203ecc391a0600d465d8d13022201f42f9803500aa1c3c86987750cca41940d89087047a13b48768d3f1cea34a203eccbb00aa334c8e28d3a805b00b402cc6eb1a8100b665d80091a2634fc0168c4b005e41dc694402d8012344c2ed8055224634a420a91c1097605443b24009832e17fc69d8cd321ba19cc690400186be0d8c0168133000201f406981e31976002417f8d3f00b2344c0cf804d041e06bc0ca8c72841f34fc88687ad060a01541138c4b005e34a40aa8070833f0f6c0048d3f05c61c4c388870f030e340c107819f0452089c13d85b31a72312c2ff8467165634ec3278baa841f00d469f910d0f5a0c1402a81af18e605243508076835f25dc37e419582920ac442d8d3d05462cd202cc1330002034c65d807d005a078c0048d3f221a1eb4182805507f201646818111006a447a02cc0d3000201f4016813303c632ec00483f90e1e065c304805904f602ea02ccd3f1ce20a8c0a7885a8013152c00481870a8a1c4c2a881951a060f6434a8d13029a065468181970bfa34ec2a58009030e1514389855107b21a5468986d50dae01642408c5f00ca03548148127010604b46258d29005e194498040599a52120462f805518e644ec3ba84771a42058c0618058832b00241f08035048206bc6948bf30eee3fac1228d390b7e083c0ca897718e50916389870d0452190a0d7c3e1035e090620a8e5f022106be69e8035035e132c69441af80aa06ba107c03500aa089c625846707d206be3fd877f223d002602a87110e1e166c2ea85d90346176c0d08d391a7a340c01a81af1a2604442f98009226a0b6c37084ed1a52055410441af9a0634f402a87130e221c3c72f8511082a1b8416d8009226a06bc2f683b0801300d43d487ad1fd60c1401f800900ee31cc25d812d215506166898075029b109c69440d38c22061c2e7805b03aa01f409987130e22065c2d980d319f600d42c8814d0dd234720a6ccb51a3644343d6830517e63442069c54b06be1c3c1b1854f01a610740a682ff030a18644c189470d7e144c4ba41859986337c1b2835f0c3214d41328d51048224720a6c0d3083a15142a786e90dca186427189731a6e13146ab40d381a6342c3748d0c81a732cc88687ad100239d4680407d8002061c61c81d50b9e18440cb8c3100b61c4c38885b3185a30ac389870f00fa0614107407d87c2164202dc7130e220f6c97d4001826600b430581e3048a05346158c310b7601f461980d30002016c611841318820b8c16084d9082a1ffc4418c3c858331042dd85e70e221c3442988511fd621bc16084ed0d8e30dc343843107ea30fc1f58c250bb2))) (q (q (ReplayFast.packedGroup 6 0x46568c4506be0d8c66282ff05fa397c0de404f99ee00046568c4506be0d8c02782db0372331417e806d037b347473b86f30f5906e60dc804f99ee311438987110a96153c027806f00d6347464a813d0416356428e82e509fa2e840de8593085200842e68d40841701bc68e8c45000232b438987110c0a008430b92411a81013e0c2804f003e33dc38985510a96151466286a11ab2082c68e806d0d2a325469b86170e02175c1708d4104763432105c6a11ab2331467b87130e1e17cc38187ad0886458c11e8c9500ca3194123820b1aa51c0e67b8001195a3114379c3051d9e34da350ccc5009e33dc84687ad10021bcc03686a11a391bce67b8001195a31140198cc5009e42343d68305192a04f403846a1988a39d469b46558bfa1c4438786e109da100421280031a81190e6868d4d000232b41b2835918a608e41088af28c3f061411b8233010640421b0c36106ae0b4230ec18501363ee2304cc130c11184e0c285d51f4118265e88bd70a462a4a2fad1a1113117b68c98b488bb3207c404426983e209fc1344279893a09e489345cf8ae21cf22dfc75521b50c6e1d0831a8b6f0de47ec45b5813e08c218dc31b2311169e14083c48b4b147c13c4597873a42722c8c37b1f6d15d60878dbc8a6b18cc8f045319a9a0834670444586ca111227bc55f095a038c9d344e186ea13069b39104888b0004119434386861c72088c445022111f625f878488ef1d547cf43c586f60f12233c62f1e951196195897e88830e94220446389362882220c74f239d10d61fd8482883b20442bd441b89221144232440d8d5e0fae3aa8afc87d349ac8a643dfa23218fa1eec08d07b712448c543d99f9644120b7c38902dd0ec68f6862f1112202c236431987060b5218bc2970752494216ec4c108d10b5e19f8162858f0dcc3af8a9a85830e8417e42bf891e2faa158c19b05ad0a5619c939884f341242bd4245815a380a0cbc65f258906160cb818504910906198908a833f3a9420e8eae830b067c20a84a1030908a69c68427087a10cc78141bb883210946d24185830a06ea113c4150941083e2188db0833f083c0c283d907b616440cf420f87b20f6c2c881bb033f067c02f41bb87b60f640dd8da31b5e105c6dc41bb87b60f640dd8423085e3c020ddc3db07b23c2c20e8f28833f0f741ef857d0afe154a0c2c18507b60f640cf8d9f083e36820cfc42b083236b20c2c4330309065e1ed83d90c3211220cac80b08d106161ed83d90872109c77f41838b363e0a0afc053006604f403b414da24a20bc0b7413386ea18c42ad871c826302b448f411580820faa073c56501cd03a62c1875a81a7417c28d407399fe19ec68140618af61144871405981a630e201fc831186500d6214879e805b4dc44e181751435002e0c1902a801310ac69440018002002c20a90090016002400081cb18661e7c689400b8002072c004802d1a26071c666800b026100b60c380010062175430381c7039600b46698cd70e261c3c334865d19b500b60c380010062175430387130e1e01cc00081cb039200b40c380310baa176401f80590c0e068c0d08061006a34f464580530f5601d203ec6771a45018638985450e1e153c271806100e719dc338865d1a85018601a8ceb1a7a34a40308bb90a35018609690ab0c39016601f80090002071c0e5818719f6340c66580310baa19dc682403f801200040e381cb0e261c440c383d90bb6420c0188d171a2619c466640318e261c441ed93a080130024016c001039630e40e38c2d0e261c3c338881d1879002600081cb0012053400081cb001207246758057005a065c3028d3f1a5205543b284bb238100b61fc8057001200040e58d03006a00b43ba90650eee3fac69484cb1cea34f469f86e31a8100b600081cb0309002e389870f1039002600081c70e261c442f2842900120f642ed908300161c4c38690ef005a19c431d8d42805b1c4c386863b19ad002e00580010012065c30281bd037610a42f2885120ca3f942768857060a41040168079025a049c06a861c805b32240308d328017000400487130e22176c1ec90830392071c664867119e100262148057000207240048ce500e600d48d84009801210a42f28703001600d492184f7029201cc42988511fd6419408a922f1fca1574231400b801234242ec8001038e332c388870f0cee34143388d070b4e3e82004c4290bca00040e4800920ae215c1828079029e3392004c42900ae00d48d8913c800300040e98009001632bc615802d196600c465a9243197100c665c83db0e2615442a58545030e00c466186950baa057a018c4350b7600d4388870d0bc63ddc1fa885318ce3fac16281150a3612ec9af8cc0805b002c00081d3195e00240168cb5032e17fc18b402d801600040048c2b197210a40cb85df005a00c4633882f1982212c42890651fca39d485d84ed198631ec17b9146805b002c000800903a632bc6158cb9032e41dc66185fd062d002e01f802d10a2199400081d3185a002c61980630de630f40ca8442801700fc004802d10a219942f387130e22061c1ed8059186e01f42ff8229032e16cc11e8c310bb206c400584c5187d01f601f8c3d0002074c61686710011016601f8009186e10542188e09186100b601f802d1862176c00485e70e261c3402c90ef0c7630ea02cc03f005a) (ReplayFast.packedGroup 6 0x1c4c388870d1fd6408c28d906319ca07fc2e6803f0b6633bc318897a80af00cc0388ce91a6234448c68057029e4352038c03300e2339c6588151041213d43748cf480e300cc0388d19196a01de8c687a117e501c601980571d9e1ddc3ba902320ca463487d86e91aa9018e01886ef007900860188053007a00240e780210dde00cc0318ce91a6234448c68057029e2eea031c033084e34646738cb5231a055402a8bba804300c430b87110bf21c4c010405988660922029c0310e2200243898185270200d201fc5c90c7900d6308907080630004004803d03c2092461c803500b21e3c0c4803119d6322c09e80530002328c01985d71a7a2eec8c64035831230e401a8e5f006234a412484331a06175c37e40358002328c61c803319d6344c02b8059006a04b403b87770eea408c832918d1a7a34a437190fb1a7d00d602c8c39006a00046518ceb06b20d8c01f91a305a634f4157814f14e900fe0008ca319d60d641b182d123de31ca01ac1110491002601e8063001200d461c800119461c343878033007e334c1e1875b1a521bc437585771a7a34fc0a885c500fa344c41f8d3b0bd2073465d805500e21ddc3ba90230cca418c0d881ff047a091c14780c318bd01f602b8427208900fe01f86eb1a7e40246898d290002328c019907680e7109c124404180aa46f201ac041006a018c01fc26f0002077a01ac009091600f400086eb201200d46148c41186606042de85e307a600fc37890bd187e30dc42988510d0e13d4832886f0ff21b1c36184010732017432984571e8100d6804803504910106031803d00e601f46578c2d0dd6010466f8cd1087a3ddc42890651cea4024666407d800206ac0ef4073807a0024039804100fa0924069843d085200cc688883f1a5e03a443b8c5d0186128a074c70d0f52408c831866903fe190469640d38e261c3461b8425086230cc618883f187a19a461d85d30c7501f6124807d039a32e203ec43d039a30aa039c00119420924000843d1851010637880728013092401e8063001201f40208cd280fb00f40048041199e10dc6684073800216f42dc8ca88083152c2a2870d0e1e0f0c074400980c6002402080731a4219e469c4073808219ec03e404184de0104389870d0ba618f2020c00106ca0d641188a9d0889002603180411a0634840048248808301cc33d8cff0e1a30d402081ff0c810106000813500821c4c38688370f4a18ec81285d11a4e132c68f407380c601cc031803d01a619dc33c8d2081a7348c69c842d0de2061469c80010e261c442ee8d4501a6177c2f385b3031232f2069c001194a01040698d2c80c71bd401e404f8ca219345b1403d822a347401e8d37084e311201ec03d1a82045468e804f00c61bb46ac84f51a6d018e01e8d41022a34740278001195a07446628c45210e00cc401877f21a500f608a8d1d0a961c3c2a78d37084a018c6a9803d1ab2144c27a864d17ed00f60318d53022a347469b804f084a17940008cad0b7a1b9c3068d5710a621448119065007a42ec2408c79192a31940ab80d505ee019409384ed1fca3112031c1151a3a34dc21285e5009e1c443878063198a18040a482f50dce1b846228d5709da3f94875884a829306143888713022a347469b8063198a420c3008189084a182c02783090a961c342a78d590a2613d45fa86f70d661a6c35285d716fa2fb468684c3098e3d6c149832b1741018e2128001195a16f403181491ab23ddc87590fa8293018c0008cad084a17942de84d90366214416d90650ca9045669b81491ab2152c1af83630a9e057c6868115192a145c27c887b198a0c1c1758ba10866311208ac15f0292356408a91951a8104560008cad1a1a171c020804f0e221c342f1843101a60fd482d8d5718f2214c16480d502ae3fac3fe8115008612ec9a6864282bf057c2fc8d41037205240af86070bf233141058c4482bf05246ac815f1a82000465685bd037a3ddc4299023009e31140198837041633140c48031039a174c298420b800232b46ac8d410b7a3ddc0198857060a4f320dec15f1a8206e621e8c4482bf1c4c38885cd004300848094149849205246a08d370c06379c3898711004231142e684331a1905266228d371cbe325409f8001195a00cc21e805300ee0c1442b85bd09b24024662404f800232b467b8c45009e06e41058d410b7a05240de8d1d1cbe34dc64a843d00a6057c91b8305198a215c852860d03ca178412a8d52837b00040de8cac82930004656820b1a8216f40dc804f19ee31146ac85e30466402468e8429248242f4096813d0292214464a8c7920ca03543be8fe48467082c106c00103c1082e10586fb030a082c6ac8c4519ee34dc0aa8001195a00cc38987110b9608342d9805b0bf634745f48cc4841b082c6ac8c4519ee34dc0aa81b9000232b40c48cc505c6216c4a282ad086631e48d18d0c8417061467b8001195a1c4c388835906c617dc30b86e5000616cc6ab82d3055e24ca0dcc20d0372082c68e887b06be0d8c90f8e5f0dfd08360dc8189041634740188cf7000232b462280330b9617346ab8d0d231a1e9481284cb1a6d082e0c281b9031233dc0008cad0e260d94388835906c6082c6a085fb0b66172c2e685c9270a073c6ab85931a9a338411982af041a2b3a105c001195a311467b81bd829e49020dcc2db19ee)) (q (ReplayFast.packedGroup 6 0xefc84a83a307421a343218a9f122d1a368e981328ccf0fac02f83bf07460e841d289091352253448f8939134a0a4c1b9859687d71a6c1f54665865e077232ac653121e18bc48146538c6218cc4c646438c6225421dfc58b212e0efc9c0417f8312061c919405f82fe17843ac805f0f8e227a02fc17f0bc2017c00c8029020a0cf4309c613028e05440a98d628c27184c6cb81451ac9184e0a781431c1d0b061938120825f184c097813702863812097c6131aca04bc6ba405f8bc21d640bf85a90b62158c8ec91b700be0cf47f082c10dc1184e0a381510276358202fc01f0bc209243ac91d90b523fec2d082e72246017a306c14f026e38da2fcc49f214117862e081750bc117de1f183b08bc3159c2e085e50b5e1684457896b1f8e23fc31e8631236e25bc986864d1ed205446e745c182fe227c46e85c10e9a23cc0bf85e511de3f1c468921b092223822e0c17f0bca23bc7e388d116e215c447985890916486a2c7c05f049113ae2d785a1070a18ec9c84411831206347e4417f8bca16bc2d485a102fe10442b391b709d6233445787591c8e43dc14088a30c7a229c32f86310c9e3dfa275c17f0682159c8db85e5082213ac850892f270225bc889826f05120a0c1cf85e1112623fc98f891889d7122c2f2817f0822159c8db9381051a0a24141895d12de23fc48c862f23c1110e84f90c51ff510464b591f3118d05fe2f2844302fe231a0d6c34102c505fe2f2893d0b5e16a42d08189003e0d049c081610b1e09bc14482830c32243c31e892312f607a40bf84eb133e10442b389230b5e16a400f8025236e26b432f80bd0c9e0fec0568df282ff041c1c8836b113a007c014895102560c2c2768fab06160a4c1c8836b02fe061c3e987e30f620bb438387090e1633b464c81ad0b8221c2221c36f0bf2115c22188cd11520c2c45685f711263e5c302d1ed117117de0c4818d0e5e449c35d88a7074e4c0a221c457076a16a400f85671f8e110c49f85f711f2225c318864d2436218c24584930cfe4314499860b24e9110e22b930d0b5e16842f28fc70c7a0c2400f80250c0a24449c086310506249c05e86510885181622b930d06123f1c2f285a1003e16c4012938102c6163c14180fb0c3202f435c82490c0a241c47b864d1c011816249921a8bf30e44302845706de0edc3f78f970fda3e4c96f85f88c0b09bc301c341270117e68f689908bef4b7c49f453b8ac646da160c189003e00a40c683a10a7606240c682c085df1afc17745f38656179e30c86fc8bcb1d4c2b285e5236e162424585e70ea60f7e5bf85af0b420f7a2f3c3890aca1d4c5bf862d0312007c01280b524ae4c345f8826721b622bc4669249114d17961358029264517864b785af0b52007c01289190cce02f432b80ad1bd913ae08f84ea8bbf15742e5c4512339171e44c90fc8b671d4c87945a78ae64c5a2c9c70d07123f0a2a8c631127914ee99f82fe8a6318c447742ef85260bba28dc49121d106760ce81da89fb06d4819407f80fe274431789d889f306ec6cf420d8ac61ab43a98723041a0c4c9db44f5852e0c7c16a44dd8e0a157c3c244d988d614ec26744cb87f212ac28944c384e241aa22bc74d174511162b787530b0900860108a9a888702b46fd442d867a169a1fac1f107e910060f8826904fe0fd61318fb10c2608c21e7c33902b90f0e2b88751074a1d021b1c62d20a50d7e1f1846885fb15b45bf8afd05d64daa172c62d23e908b62b885650e820b943a14221844208b41b342f78ae202ea17ac08300860612175c387240e1c947f6863700a50b962fe8fed0c420152171c6d324a90b86034901485a318842ff8052855b1a4481d86b884ab1b4c81f423b8ade12cc264423386fa4882106c87f1059082e02391252166175c39542098c4607e6043845c830b061426e41c3830a4a320dec18524f106e60c293768367061435241b1830a070a0afc1850d4d05260c29264802306140084115830a07e2088c185250504060c292a681fb061436440e9830a4592069c18524b9029e0c286d6812f061407e4077830a1aa2038c1850201018e0c2809680b706147fe4057830a423a02ac185079d014e0c285b280570614015403fa026168c22e403d8ae61b4439e4035895a157c9d34021a5ee2202004c2490042002401a90090c161a346884035887a10948048c32801300843058009041900ce2188248806300c4318862f15a100c65c3863315ad0086018803d00a6002401081cf00661bbc61f4033985600046148c2f0e261c441ac835f06c61a6c15782d300661ba46204033830a1aec17182ff125a00d2010c03100a600f400481cf00020084650803f00c600cc654403f8002325c64d836506be0d8c21c8433084e04d464e8c9f22f620fc2e686e900b6315c1368ca705fe32ac12382e3122d00ce0008c9700aa326c2a8854b0a8a153c3fb8c9d0b9a00cc81c910f0dd232aa019c001192e326c1af83630dd2016c17f8cab05c62512010c03100a600f400481cf0066008403186e9014e00fc6998cf500ee330a01fc03300ae1ba4053836306be0bfc000835905a600fc6748cb9055e0b8c5b5403f8bf200041b1835905a600fc0aa8071055e216a053ccf31a6233046aa8bf321024432038ccc1055e029c4998cb30b9a016a01fc03319e632c402a803f0eee463a01fc1850b8a) (q (ReplayFast.packedGroup 6 0x5fc00f8029038623fc4b586311da60efc29c8603074e237409089410212396a0c4c027031108e62b390c482ff009c275817e83131a942c9405f87764a442a84027804e0a3402f41318756062202fc23900be0ef42d785a9003e00941228661123202f43a68130848b0ef41d582390e1e00640c5801f004a062211cc0270506017c013823911fe259c24a826f0b5e16a400f80250cc2246405e80ad0ca217843b580c51fba25aa0dec631037904c6328824480bf017c2e083bd02621d1c1ef413180be009c2d785a104720fac31e865507720a0c13785af0b52007c012866105ca02f43288dfb026206f624a855b1f35017e0ba83bd07821c3c01385af0b5200640c5801f005200942b3805f1dee0e040de8fb30756031405f88e10cc2194c46a43c1a52223aa1dec02704de0ef427e85b1072608e430288d10a620f048bc863311c114c6013823911a209bc33285310d1918162d883bd25be226c3b8930d0c9a009c11c839304de16bc2d0817b0782199431e937b076e053c32a8dce8b630ef4013826f0c9a444c44988971f2e218c3028967092a16c434046058cca25ac11c88ff2366257227ec4fd0c0a17044b34605877a13f41cf802704de45e42d8c23911fe18cc4ae44fd8b8205e41e0c02704720ef413785af0b5216842d8890d242226221dec96f078217041de423989fa08e22e0d20900bd0f064b7817511e50ef60bc89a8849b07a412642398316061c04f823887774a444b343b982f22692172c179123d091e1ba91b30c6a3f520dcc6311f35065e2ad9017153506260dc805e804f009c0cb88af07720ef40c44197804e0c24172826f0722231c1b783b70fde3e5c463836f0c09009e2e0802707820eec0c4c2e5118e16bc2d485a105020a1c453863d114618c43638fc3032e2332013c2e5118e1c142d785a90b4206242d8865f06ee0f2434183a1074a0e8c45688cd004e229c3278e931c063bec1238375050e228a32fc2e5118e1c142d785a1030e22a41b98281050e229c31e88a303d218c402f88c302663be47418881054a0e6c3f145c1915e197c0ba85c12412227a11cc385047106ce0d987658ad601c47ce475f8ba23f744ab4749a012078a39ec5ab0c7d14f62b084510a791c4e31a92d880071bec00187008e170e249ca4127802e004c09347098ac218bc20d871c88030e9c0f88263037e1c341c3840125d2018a200c3870e1a0e9c0f8903708011b262b986d10e8e0eac3a0415f8642057a275c6c909d508860008220885b0e8c21641bb884e06ea1b2c30d260d0d261398364862f0c8418b411186ba0442171c74d05c50aae1b882aa8363007c0d8421184224baa123c24722850a461a4829081a70e9c069405b8506016a381c3712685057e1d3815e8de717249934213868a084a1b2c37525310406190810082230d9408846e58e8e0d3236bc3a50e9e471a116c74904591b260c5818d0d4a1aa2363c18b031a1c3c1d283668d531c3498c40ef8ac203bc3f746a787560d9a2dac3850b690fae9bd87bd07d51a0e2d785a9074a424a23cc4790d051a961ef835305ca16bc2d0856d223218fc0ee872a87bf0f7c172c6a505ca199446142e58d4e164c1d188a7074a2334327838b0ada22e424d82e48d4f09bc2df8177113d1a96332865e8d430c2c149933a8d2b0c8416942e585ca3f5a346c8f3241e2382332c00d00bd197e4618179115d194e0568651092237d22f0c91912ce02b432884951be913f62d785a1223218ea18ec31d09f914e60c4818b04de0efc9868264882317843ad42998c8a158c6a441c38c06070a0eec6ef0de207720e1c17f0032007c01480250a720cdc0ee81c30dde1b94357865f077e10440908299076a3be47778e3d0ca604ec468465f85323b1474f8ed302a6194c468453982fe17840ba85388bcb0a4c985455182ea23aa1f5c36b06da23e20b7c56d02dd0efe1df88f704ee24621dfc27304ea23fa0bfc18d030e0efc1a9817f06660b4c43e866482ff17942a883eb077e0e8c1d083a50716017c346817f04e623e44848373224e156c768417f877e0e8c48f817f0d4d17962a883eb077e0e8c1d083a5071616bc2d4805f067a197c0ee860b0c321a3434a88f7123e246c2ad85e48d1b26a449f868d12211a560ee864f1dae1bbc76a45e5893a18c47324551877e0e942a889ad02fe0efc1d283a3124e24440f4893f06e20fac13983a507422554479830d021200a400f812105260e2c63e87e30f964b2415c4551877e0e8c2a889230b7e0e8c46a81770bca247a2a8d3450e0e1542321c657015a1cd22a8c3bf07420e2c02f86950aa2436c3aa890f26ca25422a8c55126ca190a34ac05f127a24e43aa86a48c87190c4844551929a05dc46c43eb877e0e8c1d083a507d6154448789ad127a2544491866786e21a522a8c667077e0e942a886a121b605dc47946a18aa2199c1df86a121b60e8c353c17711a91a8689385510cce1a84352d0db02ee235a350c8931f2e1c141df83a10d4223ec8d989488d43224c1df838b05264ca486d864382ee23422a8c3bf07460e942a8891111f223dc1b9912711263e5c8f689028aa316bc2d083eb0c7a16a41df90950cce0e8c1d28643127e24542a88a9e8c870efc1d183a1074a0e2c321868c8d2b0a4c2cb468d86ea1c144aa8927052604cc0f4906c8c8716bc2d0863d0b52) (ReplayFast.packedGroup 6 0x269c071933d25be25a2105c5d908e1012e1c4856d041605bc025882f2166174c385431986420c6210fc17507be154441281c5077e038c1e88177135625a44d38b490e96038457e869b043d0efe08580e30efa05dc1a3c55d1315038e1e183bf0b520f04071879f068e159c173904d011a03844c9847387a20f5c1ea8776868f0efc1e0834701c50efe2d485370f3e0efc1e18521174626021e1c6a501c616a43ba434788e60d1c1e145378eb2038a1e0c0e30eb20f02071c5c701c6237c35289630a6e25c43cf83bf12b214841e883d70f4a1df43d187a68f4b1e7c2e387a48f4f041c089881b1286133c19692b4868f191c35d83468f470f5c1ea87070fc9038e3cf86a50b8e258c1df89590a420f441eb80e30f4620940e284cf0f4b15744af47a38d4a171c4b1879f077e256429083de81c7159c3cf85c701c2038c92d89308f3f1e7c2e385a912e214ec4b047a18ae235aa1a3c3d707a60f54241834709fd19561eb83d30ca91e7e2d4879f0f42429c4cd47a18eb249141bd83bf07a60f545d1858911ea2604245852907be20a43b78485119e02b46f189288f3f16a43528775a14e268a2d4c5a90b8e0efc3ba89588b531d642c4848b0b511e3e2b085928b530f4c1ea85a88eff1dbc44b91128efb1c1c2c947778aba11ac2ec84ce8eeb0f4c1ea84930b5114de2e3883b12da1c141df895907a20f5c1ea91b70aaa257c24c85368ecb1d645b846c7930a491447146a58ade159c2c287590ade159c2c1848b0b0a171c4af88b11f8e2404319868d0ea625b2346c3d107aa15848b691b28d07124c124459387ae0f4c2c945c78b8e0efc2b391b70492264c24985b08ccb00242a945b187a60f542d8465f881640542cd801307e519561de91aa8ca7458426744fd87ae0f5427e45c7872214e424885c70ca6115c4d746538ca612441df83d107a61d4c13593b50d462dfc91d869b0ba218b4784817f0caa173c01e8f848cab159c4cd86551a8e268a32ac3d107ae0f542ae852108d217642664653877e09222e3c3d107aa171a29cc3d307aa124429c90fc8c3f1244241461d8e0e0f5c1ea8e591ae104c61d581308c0b47b499988808c0709d42fcc36f0922194442e45c786de15842e345e183b211322e3c62f22dd17062488f408b270ef4412850089af222440584708823127c448418784fe061a1dfc3bf082215941e883d707aa20ec26b897102ea233c47a849f07123e1c7e38fdd1336244c046820b132612442ae863319fa467226bc411077e20ec3ab8589093e233a1dfc4110ea60efc2c4849f11750efe2e0858908221c5420a857707a20f54245849f0b26413c26b83bf0c5a204c2ae880708d117063a984108b270f4c1ea88b10b2616c629c92de8b5f0f4c1ea84910b53444c29cc64d102d106646f91af12c1104620884190916127c29c88ba883310642c4455187ae0f5429184dd0aa1106620c85a90eb205d44b645a98eb210643a6817512e222c47e389010b523e5c8d9895e8b53224c8894551904a0f7a244c5670b05106620884890e0a0f5c1ea8551093e22442fc895f083225c22d0c70507a20f5c1ea85610fca201431784708833158420c45518aa2164e24888ba8aa30f5c1ea853912be238c92284d7117a137440945398e0a0f441eb83d50ac214de3f28531900a454a244c4110912162424f83d707aa22ec27ec5610c5e161a244c74d08220f5c1ea8489119e3f1c48986310b0e15844c94489882212244508fc711a618c413b920f11c512261c8841106de0f5c1e983d50c9a4b7c449889711363e5c26e876f0ee247b445d8489093e0294065826f076e0c240b180fb130910462088571135e13f44648531014a02b40658283124914c688988970ede0f4c1ea864d0911134e38383d707aa1062208c3d707aa14c427e858909a625b41c8874d135e1c1c20845318aaa160c27ec49f1191134e1eb83d50ea2134a275c6470e6d135e1e983d50906191c239864d119d134e4d7870708330e7c208c7870b8d10061d4813087d7388441943df87ae0f4c08585008783122c2c443bf875e17e41df933d11790efe46489a712fa17e44b6424f836a0cac1d39361049e09b210fc4d30a6e135a051c21f01450c6614b8318877b0f541eb878487770e9c57b43b980d221d217ec0fd216e022a17ac0ed01f90bae13d82e885cb0db49d742d187124e1a059c01f020a0264059424586b63f12116c3ab04fe3f4a0eed11903062dfa0e1c74d0b9d06ce899885e831b182c24892df0c9a223a0c5d0850331006600c81b2831300643b24187803210020c2c01905e905fe00c82d082bf0064175414980320bf2098c0190459040600c861e81fb006430e40e980320612069c01902bd029e00c8148812f00640804077803203f2038c01901a5018e00c80a680bf006404b405b803201da02ac01900e1014e00c80628057006402d4029803203a2013c01900a9009600c8052803f00ac00cc189004a009c0c58187038606342da85af0b52168400c801f00be18f4014849f07e619548098ea91d66092420c8ec0805300a4448805f838605fc02f40258052070c0bf805f004e062c0c3818d0b6a1c3c0bf8019003e009409883be831b05fc0c641c3804e180a0c6c8af02ea227a014c17f004e06340c38189005210441c0833703ba0b4a014c5a10b5e009c27581890c7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ec4408167013e123c099890481cb1c1c07080e50416087c0ca420b81f615420cac17912c10396070855b0e0e0f5c1ea87e5043e210458e86c6801f003c0a6800501ca06543838b4901c205dc1ef933d11c90656007800502f705dc47840e5800a14dc007814d000a039438383d707aa06540bd855921c615ea0cac48f02f705ec47140e5800a257c2ac838907a20f5424d85ed0af62584421880706c611a2007c00f029a00140ca80fb01c21c1c1e883d707aa0f7c4cc8fdd0b62261404680e4832b1c1c1e883d707aa2d244b6904d00a21554046898f01cb1f9440287f4801f05e4002c14d01c6164c476800512d22314071800f134e262c20e80e5032a0c948e18996832b038c046809f032a135a072c0e301f203ec2d4400fa35e082a002c0e3029a164c4768707001e00141d79245132e05f43cd84cf0f1203840728b4907d6269a2c9c0e30b26269c0ba89690b8e242c38380e307a20f5c1ea898b083a18d43f2880508e202347f380510ad6038426745c781c605d44b48707118a4be404f91d7099d164e071859312d214e61c985391315164e5a480e10e0e4cf4267c0e307a20f5c1ea8997068e194a105c0e3132e15b41e883d707aa11644858b491fba0384046898b068e133c319820a877f1f944858805077d087e1eb83d50abe45841e883d70abe133a0cac6351215053610f80e3029a06542c985a10b8e267436b89688b8f171c4b1844102ee239a2e3c6d70ab61c141eb83d50fca21042bd849b12bd16864d086d712d9164e2c980e302f2269a2c9c0e302f213f44c544cd82ea23b2239c3d307aa120a0cac21f029a26bc4c988cf01c626ac2ad870507a20f5c1ea819512e21f9c419880b103e11cc7f380510ad60384267899a88e7038c4d5855b07a20f54046809f08e218d44894419a36609c43b9414d829a1d1c352819581c605e44d5414d829a264c07181950b422bf45bf8389069a11cc8928fdc832b0e241a6814d068e0e241a6898515fa1a6c07183d107ae133440d8fef130e00f436b8647083225a20a6c3890ada038c1e883d707aa171c3528b7f15fa0d34316869b029a0d1c2c98473133a06544ca46a58eaa1d1c4b845c781c6171c3a389ab1346126c2f6899b09661ab4861865582f623d22f6c55907a20f542f6934108d517b61e883d71012207c2f645c7871215b40718b7f15fa0d34316869b029a164c23985a182f226722c9c34701c60f441eb83d51356266c0cac4cd0936065441044738d4617441e883d3007a05fc780441987a60f5424a848286371d1c69a421f81c60c6c462821f0636106445d848f1692038407d88bd268211ca20cc8c9083a10642c988bb091e0f441ea857b17d6210c4528807070a26ec235459381c6231226bc3d107aa135c99844ff900e44fa20cc8c901f203ec27f431b843e038c18d9245235e3ffc8e18419083a263c2ac89a6883b038c2ad85611315106604680e307a20f5c1ea8419134e262c48587050c6a1f944028470883302341eb83d50a6e1c140bc87e5100a168208dc117023603f21e0c3d10fea264a1a3c0e30b620d1c4cb432581c60f441eb8bfd02ce24ec1c2869f1216133483991568637087c1e883d707a60c6c2c98419078210744c785c700a202341928501104a201c3fa4325820e044c4a9832502b1171e07083df0e0e11044d7441d8b2616c41e883d71fba2d2402580e105ea133c20e881a8783106410f85930b620c6c09683d107aa26643638fdd1692012c04682f5083a20141e0441d87ae0f4c1ea88230fca10742804419843e164c20c85b18aae15644c24419843e164c18d812d0b62206c29b83d107ae2d2407084cf02f210622d8c59306360f5c1e983d510461f9428085c70b6217660bc895e8b8f3f7429b45b18b622d2429b45b1811a038417a841d0096123c2398998883b0f441e9841c8b270c6c07183d107ae0f4c1ea89a7132e262c7ee8b490096157417a80e1099e206c41187e50a02107667c817100d2316218dc0e307a20f5c1ea8705083a3ed45fe92530aaa02343f286550b26201444086bb020e044c18d85a102f2242c1df898a8b430f441ea8901077e257a18dc31b129646cc47e441d8e2a1c141e883d707aa16c49b9841d0fca0dec40d88810b8e133c1f580e1126a059c04685a08b8f04b449b8e190d8d16c607185a9932e0fac49d453782f225b220ec179083913fe45e83eb115510764b0893107d71c141e883d707aa157c34f83ea87bf0f441eb83d50aae194a10fc0e3043e23b41ef855911c50f7e07188ed07a60f5c1ef86bb09fe1db4422841d0af50f7e1ef88f10b5223d43a385368b53038c47687070b521d541e188de8b530e241e883d707aa2bf41a6869b07d6239229bc0e311da14dc1d2855182f2237a29bcb7f0c5a0f441e983d50e7e191c20e84831026201c23488e2883b038c24a88ec87bf0f7c46d870507ae0f4c20e81130a010f7e1ef88f501c623b40bc88df06f64c5220ec3d707aa209a1efc0e311da0f4c1ea864d092a107424143c3892a16c210fc177043d0f0624d846a877f18d4238421f843e038c4cb83bf135605d408583df12d22094462856b209a03847f3808d06f60e940718ef712764be4485898b0782269c3a58ac315fa3fb41e583090d3618b413787cc87831c143c743bf8e0e038c08583df0b261db444a898b0ac2) (ReplayFast.packedGroup 6 0x6140f38f9325fd064e1de81b3248a28dc2038a3f241227ec54d88811f26064c4ea827d0785064e00283bd248a28dc2038a3f241227ec54d88811f26441439785e9110e1f3c446869f06e63604070812d075e05f43cd837b073e1c1445f920314160a4c35e87e9057607b40c987f8880f0e7c0d9826f080e09f44f48a2f0c9e47f2203c9d5073e06cc137863122f10f0e89389e8877b27040ba8a1906f605dc51f87591f3e282c0928109067a1d641a3ce3d02a639420d9c1b3078628647ee808d080e46bc51b8391077a1d4c5bf8ba30b1218b4521848b145e43f42ae8451219106ce1e18a19077a101c90489fb0366290c235830b068d06ce20383bd241227ec1e18a1908d60c241da830b141606cc23889d48367290420383bd241227ec1e18a190c624db44f48a410c620f0c50c8393080e19340d9867f0c162b92235ca41080e0ef490489fb0ace11cc505829308d60e147ff8a2f02d628dc2b0914488d7101c1a0846a88e7101c1de832d08d611c67d2802888d729041e18a1913aa09dc31886411d35107651191ec880f0f0c50c8175138102761c9809c87871d841deca3f07864d6c1de43d78e9e436a1deca3f077a0f0a1eac69f20c10f4e31a91b308f61ada1e8ca9b11023e4c87886bb08c90ef61de842d13d10ef651f83bd078705e450c43c18cae123c7c043bd948628fc32791271126225c7cb8863077a290409989d5145e18bc24d91ed0cfa0dcc30589fb065e49621deca3f0eaa436c1de43bf87420c8c1e243bd82ee27021a3c2e314150c962038448857b09f48ae429b8eb23e7a105c0fd26ad03960728024832b0a7c8ff41578daa1b2c012414d85062b92072c4b50535038e31c872a801f19441cd91e6800b038c007800507ae0f540728997029a269c382855f02ae267429188ed0fca22040ca89ab0c3a2a6c4a7893b065a4e620cac0e3001e03944cb800502ae267429188ed088225a41ea83d7029a269c2af87050fca2204998862f1315055e071800f02ae23b40ca89ab0dae05d44b44195801e038c0728997029a269c2af84d282af038c00780e5132e05344d3855f0e0a0f5c1ea815720ea24ea0abc0e3001e0fac462414d81c6003c0728997000a0f441eb83d307aa262c1a3804b032a267429188ed041626ac9678747088224ec57e8b7f029a25a435186ab0fca33e40bf903d129e044c1858c8319c6055c5a4420b81c6003c0728997000a06544ce852311da0d1c1eb83d50e0e1e1c44c91050e5e35c432786bb129e24841968fdd169223149b182f4832b003c071898b032a1d1c2d789aa832b03941a3800f01c6262c4cb814d1fde1e8c4d591c7007a0eac3238921015a146a0a6cb7f0c5a2bf434d83d107ae0f54402881b08e2135404680e102dd039600780e301ca269c4c5814d0ad6413427e8968829b003c07180e5134e0534462808d0e0a038c00783d107ae0f5404f898b083a0efa0a6c0e3001e15ac0a68fe712d1053600780e301f61332072c0e3001e0e2499e86e512d214e44d5409da66a0b92007c0e50e0e0534007809d1332155c1de8813131e123c3268472813b03940a68005013a082c0bd83c30329082e45e852d114106564b0852d11bd05ee3aa87c6813b0534002817b16923f7419282bd04160bd43aa833f013a0652192c17b0ada05340028fdd1f6a0c9445e88b10a5647d45148755067e22d491f83a10746065470e92b0864b3f745a491e305e905ee1e180e5829a003c002817b01ca266c296852b0a3e23d44c089a3064a06540bc86a4864b101424a899b0aae038c1e883d707aa2d247ee82f5011a0f0402584a5100a33f43f240e5800a003c0a6817b064a03941b1c747007a2dfc2ff836281cb05e4072820a86c71d1c01e862102910c963a3819481cb0394192419596fe0f441e98fdd224a3c220bdc9af1332147c0bc85a0829b003c002814d02f626bc0ca88f1248a14da0cac52702ea16820bdc3890dca4cf44b891af0ca90536007814d267a16bc1e1895e829b05ec92283c312d9003e002800f029a0652192c3250a5a149c4cd86d713290c9647a88e50dae147c4734195832a0dec1e883d30af205dc47a86d70e9e239c7cf85250492236c09281131c7e390421f8e4a832b05dc2a8414d801e00140a68195248a17620cac14d02f203944c986d712bd039610584411346147c4cd400f800a003c19283630a3e149c2ad857901ca0f0c0ca40e581ca1b1a0cac96112be3ffc0ca890086c7149c2ad88e30af20392192c987029b15e40a642bd9182147c45e420b92c6147c4b0400f801e156c38283d707aa082c7c3929306d21a6c15e871a8417003c002820b0ab61c141e883d707aa0c941b18bfd011a1f942bc880508d622ea1b1c55b0e0a0f5c1ea907511550c962ad8579064a0d8c1f5c0f901be2ff40ad83df823a03f21b1c55b0e0a0f5c1ea87e511022a6c0bc8930864b1c141eb83d5043e1f941e883d5100a220454d91531269087e19893988417156c382800507a20f5c1ea85790fca20148a98984801f05dc00741958c6a1a32007c00f11c605362ad80e58e0a0f441ea853107ae0f543f2400f891e238a002c14d000a003c0bb80e50ab61c1c1eb83d50fca21042bd848f11750396072855b0e0e0f5c1ea81790fca22040ca8369070a0dec38e89010c6a257a0cac55b07aa0f5c38387e51082)) (q (ReplayFast.packedGroup 6 0x1c940d842118e0a0842177c10d05dd14762f490050a3920e602589d0906f0e3c1c98b54903f125440f447d891e2a321f3d16b08fa419a1f2c3e707ca0892419cb9d23662b6a418c74700792076328881c897f419c23484bf09b92076319881c90530a4c9a5481f82f2207a261c36d098510661b78418904f0dd4139885c90433a049cb8104903f207c9b881771041209613981bc90434de45318a95015a2a34228862f0ca2146c409876f100e3e5c42384692366419c2bd8a4f098a4be4547481f904205dc40f48218e1a1d1c2b9803d0ada3f745a48a51237e4b342cc481f951a298c1e08a96903b09cc340481b8c5e2c62359c48f1429116e95f86b3004907ee22d81fa82df06a4024804502dd205e7388448902302b44f74803a24e2842400c33b03c51ffe09e8e428a2b442428a47fd8ae64aa23c4c0f501410d860cd83611f8114563c4866085f70bec28a47fba63618ea080c057020113262ff84c88ff3174420747f782c61fd641784488fd34654289406780ce078a3efc59b21c11f566c681411ad91f3675c87cb1ea219c47ab47cb8cda19dc7a9440f881e08d23d6c19b24fe3f023d5c55b0ab22aaa34bc6e908911a462a08711201e144a32ac69125c9153e2a7869706cd07ce0f986548f53387437485fb26ba14623d3c43d086236823d2c85914051e8e5cc8b9707c62e523cfc4b30a2601b4872479b8a2e144c08e8dda8f1f3d543348f5c88c715dc23140e3870e1aac071478983ea08da353c70f03e21a9a3bec59b0d721bf236ac62f266112a611b82350092015a231c4a908c63d3a08cc11d02321b523bbc08908b91dd60f091c108911b560508fdc8c7315b436a863902bd1dce50b8a1d153627ca388c54122bd1b9e2ad855714750b5637186eb05a90b2637b82c90dfd1b2e00092b68d8f0e4c1ce8b26896b12d4544830b14fd18e636586e30d3112d6187831116dd055e38586390c6e055c25a80248d33154438544b5896a1a62354c0990c3b047430e40a18132028220ec29d0d510af65e58bc515362dca13ec6e715f903fe08e8f988097012c38f80ff26e209f41d186d7057a08cc94e871102ee0e7c4e283730839012e07f85b70095037e24a819680970e147c3938909a6037c0bc8a17142a27cc24d8773143a15b45a48fdd009603b404c86c70d9e1cf400f87270dce4a7a3b9c49b0ecf1c143178a9b0ec3065c3a5c8811112202c39fc451243a11a2363c577049212a4363473d803e4a7c37586ce8c3b046400f40ff8c3a03fc395873d0e3e156436b8333081a4a741ce8177138a126c31791270c9e3f5c449826f1f2e066c7c687170d364e6a39ec0ff0e561c4438f861d0dae4a7422f81770d7a2712395c17713651c7e0bb89bc8e2305dc4da46ed891e28d21e0c39b015a0f0207fc61d067e129c30e847301fe026436744a7823203b40ae40ff88e601447c480ed0a861b3c0f984a681bf03fc06f46e58eaa256a367d175003d1b1e29592bc8c3b4dc426980df0c391a9650a86a5143918769b8861d0d8e05e436746c789a61b1a367c38526e23e1c4f086510d9d18760bc937109a60e147c389e1142e27cc50f861d224e284c4498f97153628745a48fdd009603b404c801f023a4a7c20281610dda1122367c9e1142a287450b89f3153602b424784511689037e07c80df17fa026400f811d079d1b1e5a48fdd01da026400f811d06c71b441b1851886a308c411a85c906a11af61b993688d4b126c0cb468d8c5e21ca32ac0990116150c7c445e5861a1792329cde1224d13fe27f86b68c3b278450f8a17224e127482490548c1f42847f084a28bdb49cc04283670b170b0c80f870b0b3e1cf2115c56d1fce47d4115858a8bd3007400981048b5315b42d445d9966a48fc3854325a35e00a402585650ea6057c83e860f0649171e0da8329262516c6403846c80ef1c9403b45af80ee4eaa050c0a1003d16a62d083ab07121c34967874715fa2dfc35186ab0306029c08a903d05860a849cb816e8b431d1c392815f240e029c36793aa8b330e2496786e50209164e32890b88aa318e431b80248a73194428d4537874e4752158c0f9056114c62cf8e7a89fb20bc22644d78abe15845ff44d58c9a06f21e8c68707a1134e1c29358899f42fc42644cd9f962a6a120c27d048108961fa8004843b08741128366894b03e40ae447b8c5e18c4580447381ee0284028446b8c8e4832203c711206d0016002859887eb00143b343d1800a21c21e1c55f0d3e1c7a1dec37524dd0aae8908e6911090a7e7cb8705055641a20dec375037907b61d2874f23c906ce7d8823107ea0a7c1104193832607b450c8179147e06cc137875316fe2e8c3168a43241e28ba0f6c1b3050e27540c9837d077a06cc1378755067e28a47cf8ac307160e8c5058a4313d21c1c0f487bd1fba2dfc4fd808d0c5a4d420c9ca410326290c0f68a1902f2115c51f41ed9482064c52184410779064e1de81b304de0e7c0c98a1902f228fc90489fb03da3ffc0148a37058e0c241858fa5141507b61de8193143205e451f920913f60dbc1cf81b304de07b4505830b1ed907b64ea83bd032628641b781b3051e0e9c19481b503da0d5417f86bb0e5e224c7cb91ed145d07b61de8193143205e451f920913f60e9c3188567036609bc7c382df02d628dc046855f0d3e2a6c1e892cb1102) (ReplayFast.packedGroup 6 0x22047c99113236e2a5a197c1310ac21b544408f93000a4b7c2b387150f120cbc3208431236e2972218c5610daa2224431880b04ee11a4245849f0d0a092432b916b050610c4760465794e215c43a6916b105a219a234c567222a29c424882831d750cbe19783f58ac21c543c4864f07ea138452743f586de4da2197c603149e0cbc54b4131800a0fd40988a8d14a6299c55582770e1a26f41c48fdd169202340708753001a09ac9da8b7f03ba29dc991869b0d561a8c31680d7235a045418583a7150504c60028131069a2712098c00508d204c454a8a5b0f1209dc9074131800a0fd432b8a4f14c618cc09846578aca11a4383865707123f74046875304d6351c7f68a5514ae18b42ae84ad08a212448ce4657a42611a61fa84690c822afc53787890e9a0b8c8ee8125150e2adc25ac1131cb511a6234883b152d11a6234883b14b911a631982770e1a0e247ee8b49011a038441d8a710ea6003413593b503ba29fc991869b0d561a8c06b91ad022a0e9c25a43f58c920fd45298aab03d220ec2348aac8c9718cc1b687b487eb17e41fa464984ea09cc52745f9873a07f63278451092207f22ccc1e908d3195c3d644358c664db21fec7f109850fd61fa803714b90fd641d8a5b065f159c88a848b10890bc60cd832f255e493c178939a85f31144246843481570494718400593860014216800501562aa45368651092211441458379212e0e2c1d28abd03fb02b47a040ab938607f455e8aa914b218cc00284910c9a02ac55d856106ea216c7cd40ab800a02ac3aa87d883fb02ac002874f0fb102ae5548a6d14b200de2488844800b270c055800504fe2a4c5548385013e446422c81671f620ff40d9853f110216ac3108f93072200dc87e8abc806f09fc05986a7045a411c17c80368157270c5498a6d04ea001455491190bf22aea002ca931552296431982770b32270c0fe8a9314b20db413b8aa90c6623a422884910bd22aec1fe85610b0e217444088890c8e19243258fef1016218c39b83db08d22ad4048808f1fe212c42578225000a121405583f48bd31d1c4344599a41e2af20feca6d152629641b68aa90c6607f443a8abc83fb29645368a93155218cc0fe83fd1112218c2f441fd8e1e29b41b692cf07123f745288b490e8e2dfc57e8a7d011a166407081fd0d36472c80e87b707521f3c3508a8490eb4da43da9341157521ce1d381b50656018c989453d8f3214f20fbc35703ee49ca438c0fd02d921b634f82b690d709fc7d8486987560e245a48a5103ba05242cc80d720f5219e1f18a6882631d4c2b2838904d604c45478fdd1a8e2a5c2ae808d152211442488707233d0d363a9834c90cb09dc4d8485f9e1a3d242198dba883b07c41d3841c89f34e3c11484f890b709cc2168a6c8d4f0e1435341c38da2070a1ffc36f0c090ff655d9267152508961fe83ff04491f661bd8de28a071f6428141a38346029a428c37920590f1e1bc828b0e9e0f1a109c2132651212680e810486331abc18c475d86fa11da1f2c75d07c906fe14181bf03b50efe14683be89f7126c2bd884110863e4c7f7870708a21934397848309f61e12364ca5121562d22265c233109205dc0bc8a8c88fb0db41b58ad087d318bc7b7423387d208cc36483e9046615cc0bc81770ab221449b8847d152a1c1422887370da2191c32c81b3149e04cc4408fef0fca132c24148518dae08ca1f3c3e31e2908ce0bc817707ce08cc9b88a9722323f744288a4e84670f9c0bb8233009626c494e8fdd10a318cc427c08d0d6d08ce1f483a307ce0a1411943e782f205dc4249371152e2a544278a9525f20f9c547484f95ba293a424c42d07d1209e8b891b2904345c48f6434d871215b47ee8a5116920d3441047eba74628723e8c7eb0fa106ce1c2809f04fe3ec431d838503e2027c98d40b383e216d204bc3a7070a07c404f827f012e16d40d9816700020124058901d016509a605780b1003d06ce1d3838503e2027c13f81b304d1207e1958283036a4bd21f4c81f0dae0fa23e2c80d0f892096328882487d3209c42483e902ee299a424c82702ee2ab21f4c8270e3e05dc41383e92232294c0f4864f04e61eb60568fa287d305dc413881f0f562aac89388931f2e04cc529828b013e4be40288aa5153629dc1f4862d0e2e1a6c19987ac904f209c424817714e12126413872b104e05dc4248fdd22320234525884b8c661ade8898e910d6d2126413817714de212456e8a4a909305dc4138a6f25f229a41f3c62f09361c1c2ac84512226224c4038f9707cd209e0bb83c109364a74413911914ba211613991f0904f05dc1e0849b157e21144138a5c908b05dc1e08abf253a4be4559862f0936156405686cd10261dbc4038f97108e45ac83384c50af520fe2ac8f20904f19444134535893614d241ec3790516417240ec08d27851fe603581208f971fe43d647898c5e18cc52d45518c5e18cc57141a7851a3e32029c0530aa208dc11a81f500ae069c01242fb85f6144a366c51b0c9a194453846cb86da0dbc58245e989222072105c017041514f6382853c8bb319e43e545c7870a1e22165c2cb0d9513de02285d880ef1d1c03b44a58662129219ac3a70b8d0ac619a82b0849b09cc12643998a4613da177c39905dd0656366819483db0ddc0f642eb83e20baa18ec3a706390ab62eb82ac8363))) (q (q (ReplayFast.packedGroup 6 0x1d1c392839700ee2cf432880ad090e20643cc91a902e62f5c08388310da20b340bf41a3967a19441ca849108a202b4243812990321e649a3405380a604a20cecbdf15da068c0ce80b717362f74102829516ed08162488451072e15843828633052608142e58a2509561a6c34f90c317a108161ba85610e0a18cc04691c317a21a7c8bb8881110e22243f287e30f9e202c10282dd05750c5e8e180fb062b046c0ae42b78f7e0a443f141a397be0d840ce41958e8e06520cecaed012300dc59e4067800a06740488067034618bc60f41a3834618bc5b28275056e2ecc5b2828906820e3c9298335171e079c1b5830b05260edc663906e856f18b420e406780ce307c18a836f23da221c3e78187176a09fc1b792f924a602cc60c8b91031e1a7c18582b6830f09fc0da914f05d60ca40c34315983e180c5b34237862a0fda033c067034702dc080c38524a606cc353809f0b56407c0b34067862e019c13a8b650ac2107459792f9070a494c04f8b59266e20a4590406785120d0474d83b3034647b44448863083a0a2422c838509a6027c29f8237018e059c203835d01da4ae40338100883b0a2420e43f785120fda0d1c289034610761d486d325020fde22c8385013e14fc11b92850e890c5e14483f706de47b444387cf083a09d41a083170de618ec0fa8b2f06de4be492985b516b24cdc590818f10d910761b791ed1112218c405856107220a248bf8309062e1bcc31d85a307ba101e06380cd09161a1430581e300ce401a1fbc28916ca09d41a0831717661bcc31d81f5066b0e14929809f0b6a059c5c7818f01c20dac1858293056a3ef4835431785120ea43699281062b116429f91090e8902460ce80050c8249ec0488c1f0eb62c5c13b8ed3062a0a0c5b3431586de47b444487b911021c141c781e90832472c1a487e3011a0a945fe8b9084970a0c1a08ed301530ed477c40918152067493d8b150ac24cc4444880b000a02441ed808d005502a6002819d012209dc054927b0c820a0c1a08e9b1b22068c2b09331110222247f7880b10c61144248916b07b61a14167808d090a02941a741a386823a6c5d9830b052a2e3a054c19d0152024205bc32d0da64d8c1419361036a453c0ed8335077602bc0d1801e815309dc93d864109220a0c40f84a11d75024604880b7000a067493d80a915922d941b68561266222343b882b903830a5499b40a9833a02a20ccc08d17f902a630181c08123067493d86410da6020416d80050152092c2b09331110222243dc8199062e0e3c20c83150fba1f6c811886f01210c5e196939916410666196939915a90246382836f03d22e041a487e301220664345858d0d890ae617283b704ea2b22125cb8f01df2ff408d831681530dac00286d301de02a45648b6504ee1c142b093311102222440588630496191c3fe8b5f08a20f6c57a808d23862d62125c5611f3619fc24584990c162d1c12581ac81530014369808107520ae4328827506d60cb40548b150ac23e6c245849915f206b430c824b89fa17ca054c27507220dac0f484070f82218485c824b05221a0433f80a922a212642de83f6880f0dac7f48781054a4b7215cc705038103be1c882b915922d9407782e485730dac13a906b0fde3e5c8f681c1806e2c520ced1190571061e05880af033a007a03bc3ab0e8e01da029c3ab04fe07c41c381870162107420380530382196c116417f8a321c440bf8fec84ab186425041298e8e0e1c369903d02523fb486b825488d702b429c42b9800a0ae41b1c56d1fba2d247da82f509ee203a1b0c3ab06c10d3e14180c68573124422882b916ce2c5c1b686331fba46bc0468c19239615743dd42b98922114415c8ac9235e0e443288275015a2c2429c85c30aba20643b7834f0f321f9c0b984ad020e0d8c58742b986da18cc3a380370ada3f745a48fb5235e08ac57e808d01c22c845ac8b2f266e1a6c2ae829305721f441ed43618ada2d247da838901da1d1c0ca81dd15fa0524349907a81d71264075434d8c5a1a6c5c091830d4108ae0ee8b7f221240f203bc5a10a7e482c3a0865900ed06568ef86d3207a0cb42a3853f0cb619640ca80250d561be4391413185120d82002c005026212d411582e78ade1d92115c9bd04560b9c1a68ef7138a158431789b506e629921a6c7a1138d0b9e1158193069a1c1c173808d138a1584317849108d626fa1a6d0a7138d08ae3ab822b06991b3653880ad0d99195e2b08a648b830dd42b084c089c3193427044b582621e34002446b895a172a20dc561083511a631a83f523650ff695d91b287eb498c444429996862202098c005053204c2197c4510c9a170214ccfc713723f1c4de8fc72006023414c89c5055f0dbc38442999f8e400c046883b138e124422892df1126201c3a9826b16fe26fc3168fbe847b0ff48e54131800a04c414c89bd13721c54320886506de26c411e89b30922486c42e846b138d08f638a8789047a0fd414789c70e9a3b4a14cc1310e2a1904002832f151a294c31885670532122c90d8aad0e9a0b8c6a38a83024a12d455342998e2a1b2c52986310ace09dc1c8846914ce445455692df0c9a224c44d84c11f2e1dc42af871905ca2a9434d8ef7053229dc73882af0506398a234c1e90ca202b43b58fa30916445455644318c9e1302197c00502620cbc52785672366) (ReplayFast.packedGroup 6 0x15cc3688309001649ec01e87450de20e2c177818980a6002c0c0813507ee112c20280950ac20dcc0c4917f056501061b18040847b08f43d3885e847b10ac21b84391b49033e02983f7001604d431780cf04ba076430c82490932128415c8ee483fb07f411e44079b323b942118eda819f0a2406743f782ea2f221e8c62f171d0e1e6dd937f084a36b21a6d3751b7106061b08290819f0a0c067413582ea2f72067c13504ba0604061800b24f6014c11e80cf029e0c446ae80ad167908f66cc81511dd5060609a825d063a06020fec23d03fa2dda18ec415001649ec029831d0573033c0a78311057236f218ecef11dca10ec6cc42b39fe62ddc5cd85e517a106061248053026a0604113c6d30dfa11344178612830309240c08e711fc506060f08e1d089504d612e81cd03a604d4005927b00a61cb419581810de21bac0408227025a0104276829d046e3dac0a88dd0846f178c343823723910a766e481511ec50606005927b00a6128409684150082471c368857306a6059c348816c80832ebc0928e231c3e35dc72980410b7a1cea09ac32b03a60734184800b24f6014c096825d0e1e1cb41a686f10dd60bbc040836105221784225831d0bfe1ce4330861b0b3a189c15984ed053a04d47458f511eb206042f885bd07a10a76029817505390ace5d7812524ee395c70f90b3056640bc703436189260e1a18ec25d00a604b4195831d0bc2112c20280c9017a008c09085a7206204ba1a6c32b001649ec029812d04ba0d34166836105220d8c8e386d10ae60d4c064816d02ce220c2a0856b0a390e1e6de8f51087a3d2a1b1cbaf024a3914729843b1aed0d86195834d00160d7c5d781251cb50d7e38786d10ae6178437b844b0bae17fc01286b90c4e40ea1a6c03d063b2ebc0928e451ca619bc72a4307967a2f740f4824685df2e3c56a8b85164210645bb42c3802a489215ccbc909322efa15ac2890c810976144825c853b12445e4429197f22d1c5f38603177d09760058640849717f4012423d861e0c445b64237906a1b0a115c1171f5d088e20b8248842f01ac0b041eb851616fa0dfc28b1f6d002e88c800a83230b0c111410d815e1dea080c2ef0d7e043428140cf82ea2dda005c17b00150246331806d088d015619691168017002c0968052801704045768fdd011a2f24319821717be01540058ef717a2157454583da80172a4c5cd810917be0e7c5e486331fba02342b68b7706ca2f5c00586ad0966138c248911307c216c4449400b95262ddc7ee808d179218cc38383710526016c1868b4901c229445e881050aba033c22884910c9a0f6c40288091fde1f4c3f187cf09060bb40f582b50322002a02dc27323d501561c4856d01220e9c02a8297273a41ec0c1863f00b6175434a4055815202447ee809514a22d241158055065606fa115c10521560a7485842178bd202460808aed01222f220fec30d1735070620986fc833b0edc835839316cd018e031831c82df168c32d85ae82970d9c12e8306820305d41d7805281df12641af40b786da08f2054c3890ada47340b74053800a014c0548c0b016e03bc606814b02022e9c0ce811b16a104060a58101030e2d42080d12711263e5c7ff8a9b180103be05b814b181602dc0778ba7033a04045a8419d979209d49a48fff180103be0c380ee8297494c5c240ef87521b4c1449281046d02de5e48c0b1606190493d8277016e30343ad8ed302962e9c077828316a1052e5e48b0304ee3b4c1418b0317922d449b68329062a2e1205bcbc918162c0c1c8927b0c8202dc5d380ef16a2302c581814b052a2e120a5c27706de0c2c83082c7076e30043f791c301f63fa4046821705660a0c70540ef979209dc1c881e9017e2e147da8bfd0aaa02342679330817f0dbc185829f273d02de05b83a91792302c581927b16a20cb436980ef170a19440f4827707220dbc382829f0f821fbc14882b9029608448a840a980a62f2400280a9181a44643de8b03170a11f40bf8ba70526165c1b18b5081534464002836100a62c0c5e4800516a202a45d387471fba2d243de8b7f15fa0234070834d170902a63a3822a80a7014c0ce80a917ba0014410837306ea2ddc9298aec8153014c0ce8005015202fc08dc38509a6027c0b3834f01da09a205fc72d0eb6190493d824a8153014c0ce80050152027c1c98289018e0334052848b017e0dbc34640bf872607f45b240a98e5a1d6c320927b01520d0477c83b3017e4da40e040bf880e0e1a054c39306523be405483b31da60c541fb9117080e4da45af841d017e046c7ca8dfe883b2b242b08de5238608445ac8e83095a39c42c384611e45101e5b2936d16290fde1c3936916410c565fe80f906290e1e5b28b15171e06643da43358c5e299216ec61d02c106760ce8053000a446416e836316790b76576863315da09cc0f4839d0e0e3f743de808d16ee0dc403b92f102950aee1c987f2833b44640ce420585260c2c88e419d800a014c1b191190339068e052832e833b0e4c7ee87bd011a05fc0ce81a306d60c2c99a82b883472b543258b20833b2b84597843516d905fe7ee80778682046c0b040678c9e09d476b405380ce014c002819d17be01dc080807717360d040d141298a72402c70c4077830e0ca459e80ad073604a429c4053800a019c0ce8bdf070e014c5cd84510922)) (q (ReplayFast.packedGroup 6 0x11f607d856b21861394358912288db18640f08e1d089111862098696886b2c1c21a8b5488ab0cfc14692870429105e05d841685770dac15d441d883a2d72229c431180d10d64128c0e85770c2c15d443196c214d4588441d961a209460d41bd962609cc0de44178ca22edc58c8395052612540f482730af621043f1828d19b100d628f8034880f147c0cb43e587a2465a031c0630aae15641f28406881f05dc4df440782ee3bdc55243e580c615547da413382662f621e9c4a117790c065fe92db272e03e419c821f07624222114c229258d06e61ba81b884bb4bf47eb406382ee05e4031825d052a293c54a8ef709960c0454640eb857e2f1a02ec113095a1c1424d862f0af620fc8ce88411086222c22a84530f22208c40391ed20ce46a4925850101d611b41a2869d0ed21b0402e83e484bb07b4031817902ee101c77b825d149e2a3454a84cb0603304c15f425d9dee101c031817904ba103c18a83eb06022ba45e28bd317320ff45e7430180c6101c12e840f07d60c545fe808d02f2105c20c83d30602147c148857b091e2e5a1e9c3d3178d106656d829115d5105e5ce829117b1103e5fe808d02f2287450a83d31399097677b817917c22bc450f8bcd17aa0fac12e8bda880f018c0bb82a306ee0ccc14a806117f6422c4e2929d136209bc26a4063a59e05e40bb82a3081a1ef477b8061152e132c5478063063a0a44540440597b2044c5ce43f788f62c4210fc0f907020a5c1d3821f09e90c7e40d8b06862b0c7c18a43d195d2147c57543bb88fe14021d8c339257e1b4439b865b0cb2029c22d92d70df90e0e5e3851f17890d8e95f86d10e6e1854053436180ca4b521afcbfd272e4b6c0954331975a35c460d42f1979a35c45cb40638d5e1c2c1c183a7052e0c84169907b0baa018a166c391072e2a02114c00105a5083e31783da83774e3c27c82290376083a15cc4231e61087e83d80d283333b0c0cc866d0ce23d8a0cccf690cee3d92030c199054e018410f839b03da05dc276840d1dee1eac15c851f15620b34552912723ee224c1788a5485730184206817703da0ae419887ab232d0cc64208f93224e21047f781ed0d990ae63d58aad0bea449a10fc1ed02ee4a742068ef7137e1b9c28f9127113220342bd849b0e3d01860bb84ed0aee3bdc10f87ab02f22a343048a8f095a0182152c53d042101860bc8a950e0a126c030421fa6e24b3c88c8179043d08ce55682cd057e297210fca8d05722a5a0ccc199054a0a9c0c9821f05160ddc88c809f02ce4a2c19981a50336103a10fc177043e295c01b8aa68333066411980f9035a08ca0ccc2a5054e132c19887bd06be28cc41c819906950d7e07c8bfd012a026c30e8158869b06140b0427984f209221a5c1e904e6133c099430782ee2a9a17dce1d05f50a9618382a7054a05e40c98bc7063a2f649bc849b24a62ff4926862f15d602345e781e904e60dd45f583b1098a4b2a152c6af0f7a4b3c3858177063a2ae431682a5154d0c1e0bc84cb060e0fac265804b139a285403f8a1d051e45a432086b517fa03e415f849b1c16285c04684c70e250cee318837508610c760bb8a90860f1ef426542a7863a05e458d89dd163e0a9c2208b25073e0cec04f828b060d0cee18e82a702f22c6c2208b2513ba2c7c92284b7158218cc0bd84e116450c7614a82a6852335c435f811305210bc67cb82f0860f068c06342b393da4cf44f3421d8ab604cc24e901681473ed42a280f906620ddc1d082970b22087442a4085a5c2021405142a7854e05dc52f42a7860e05dc2658a6714d6156424d872b03da29c42068ef714de0a9c5f5857b1496210441e8f9305650c1e0bb817914c50c0e6b889de85df1dbc17741bd962606f460e43019082210c7c98f971ae220cc5cb42b9949e0e7432482b885df13bc24142cd8a4e147c55942b98c9e18cc8fd42b39ae22982153c2a70a4e14b45ab42a794d2147c53542a58936492214fc51f0ca50a6627887e4852314cc925425d8a3e0afa0dec6510379014e1b8839b00a508de0da832b0da61b6c1dd80a70c2e078a00cc5730e6e1b4432d879f0031089e08986bf2135085619d880103b6185c9a94211873641fa088c11104c907f60b189770e01074e0e981d986e61c149904117822e0c0209ac3730d3e157c09a84ad0a4244e20e9c7c1030106762af8a64830302b42c9405383d218c43828053054a084402d41358d3e49f2029c70522a20a9c969821480830a34020826f0016014c5c28b7717220f44907405385060104005875b00a609bc14482b524f6352c09a831115da2f2459e8bdf17ba06041b891b303d20e7414c4135801649ec09a8b0318162f243658b51106e06740f48189853e1fba09ac00b00a649ec09a83730ac21c74440888d1f261dc40ce8b3d224e2f7a0c0caed060e2f22067c23d0699011600b8013025501061468053019e0314005828905060ad493d804103b2073c30c81fd0da60c0c14891950572101a020c00b051249ec15a8053019e01040e9804503fa2cd436986fc8083002c144927b056a014c06780c5008207f418e82270491010600582b5051249ec1418053025a033c062826f06120734195804104ba0604378800b05de49ec368808109da014c046872d06c2062409a83f7053a08dc1a583910ac24b2c5764181a4f60b341af818084bb) (q (ReplayFast.packedGroup 6 0xf1624d8b3f0ece2ce21c1c2bd17962cdc5e28881006a1e447c98bc7224e2f343688517020e08421a6cb7316f22dd4153862f093611442358813100e3e5c25f43359c3222047f7846a863b132c18e40ef8aba03ba18dc55f2309025e08d8096837b006c0de43078656121a17ec36b09550ace2658306846f0a0c11b42a18b3e21ca13fc37b17f506fe1bc81be816709fc059427d8f56001213cc2a7164101861518060843b14fc348418b8b8a062a0dec02305f903ae3a787c681bf037c92280ea83773e9400f41af839606ba099c1bb0491037e06f81bd13a6037c0de806315a603ac0998b0b06e62bfc1bd833f08822fec5869369158d06f60de827901be03ac220821d13b605fc4ec41bd84f203ac06f8063042a06f429589ce84f3037c13c821d01d60cfc1bd8bfb026609f42ab82a106e60cd2150c3c1159509f65828021158909e606f813301d60874220855716322c1c18f87051536126c3b0421d80c6272c03180eb08822b641bd833f17f62b441e082a682ff45c454d40df843a037c075817f00c627e451d86e7088228f41b88aa0843b03ac220837b01be05fc03187150eaa3f7451485bf08ee2dfc046838b074609bc31689f9147a0acc50483710e0e07a49a740df843a037c0bf827904fa2a6c444880b11023e4c38280eb0882155c3188641085a06b418d82a1066328d489389e486371a7c0cb8f6b091620bc7f142a189361cfa13ec37501d611042ab80631542280213cc21d02fe03ac220833f14920e7c03f8a3323ee27b41d183c504de45e210ec0df01d6018c10ac755067e0df40548fdd239e2dfc23b83a3224a11b206fd3bb02fe06f40318249042a155c06f80eb0882292413c842d13d9085610e89fe837b03ac3aa8462822b0a8408a4181869a058a0bfc0eb088205fc19f813326e60dec5fd818106e209f420e417f81d60cfc0b180f701da0dec5fd8063042a05fc09980eb26e6147c220837b067e2fec18d81bd06e2114c23d804f098106f6075833f02c603dc076837b17f6018c0de82158d9e015404a8fe70a8214fc17d828d042906f6075837b067e2fec22081bd16c50c6e0318031054e0c6c2bc91e086370a9c4128b9284fb0e7c5508c0323ee2d6a0c0c06300622e0c5c682a7093647820bfc0eb04fa05fc031833f077e1f841468215035a11543d481af03c905fe075844102fe156424d857b10823e4c15f80eb026609f40c083bf07060c6c19843838862307218dc0eb04fa18cc24d82bf0ab20efc1b8831b23c2105a18dcb3105222da20c0c0eb0882018c0bf813301d609f40c082a684fb0dec19f8bfa83030e6c15f91f7172505fe075813326e605fc603837b08820cfc6048bfb06762d3a0bfc06301d605fc9b9837b0302300c220833f180a2fec19d8b4c830303ac22080eb04fa164414280df03022d4a13ec0eb06f60cfc5fd827d16562eac19d8ba884fb0a4421a417fa6e62e1c1bd8441067e2e245fd833b054d05be06a812a826705ec075c17901d627340b784b515d22b9c0998aef00c62b3454d88891016220438285590c5e126c39f819682df03ac0bc813315de2b9c2ac8063159a18bc24d8e191112222c405880d0af60f4407d83dd225d04ce0758179139a2b9c2ac91af169229447ee8ae901c203b4046809505ea125c124807708a209f45748aeb07a20f9420c84ad10822bc418d87e481d704cc0b7817f02f228740758383142e03ec57d912f07c202343598712870705e40bf813302de287431a91b31112202c44087050ab2018c4f986b30e7e1a92099c0eb096a05e40bf806302660e0c8d9888106ea1c145ba84bd035a015408e8b9905ea0e5c149802b0fc607a459c43838c660afc8d9888910162204382849b0ab21cfa099c0eb0266026c04a84c4826705bc0bc817f005600dc59f40eb88ea05e40bf816f0c6615641c18bcf17b204cc38280eb09361d2a1c1c17902fe05bc31986410ab20e0c5e987052366126c15f888111121494405824908a245ac3f283e109e613c427784951cb602042098f42892b11443f284f101021bac23081608707147c256817f02de18cc3208559093615ec4208d2b1fed05be7ee808d02fe0e0c0bc816f0c66065435b8a1e87073f745288095098a05be7ee808d235e018c0bf817910960e0c0b78747092a2dfc31684b7006e2cea25bc559006e0f6c59c88070a3e44fa1c1c55917aa2f6c319849b0a3e13fa0bfc179142a018c0bc817f070612dc02a8b96896f12d41cb8b7305262f2c3828371057a22043f181e9166e12f401581ad023a0bd21c1c17902fe2f2c0318b73178e0e0c5cb8317065a2f142d68034870705e40bf8063070611d607d81ac87072f1c0898b73072e2f2c3829379178a0af41c184ad1102222c0cb87870f2211d40b9417f96923f7404a80e102f246bc528817f172e12dc262c61d097912de0bc8bc527162f1c1c184ad02f2018c0898291179a05bc3a38b3715fa084434d92c30f2509f613e86ce892f156424b83e30a5644fc40381c509b109f65a480ed14a24a7c39e827c896b03ec57d912f008e025430e815a832b20c43a3917c82df15b43a383890e4e1aac351870f032a0eac0b781150b162d22255c38d275912763188c0e862f0cb418b448fa5921342243c3ab0da64a820c0c39b04e6465c3e28180890b09cc0074117865a4d8c1d38117003d) (ReplayFast.packedGroup 6 0x157c25684570e0a2a6c44087e508a228c20c8c6310c5e2b9a02ec191001e01744f0837b248a429c4f389ef15361d6444082531f260c0a02ec191001e0dcc02e8759067e0dec12990a7248a065c2568161020e06c4152823283630a9451a4197947a4da4516405d8322003c1b9805d26d228520c8c035001e0dcc50d89eb248a110451c8a470d3e01862af8ed1224d003e00789ed00c2003c0bc827508ae292432791050576225c50787c3065a3e9401489d9032209320bcc0351489003e007817882f7122c2ef417981be115c4f7870707120b7c04691af13ce12b43a9858916fe2794245862d0bbd037e01a89ea801f018406f838905be0ebc007875316fe4ce45b882f700cd003e5a4838905be1c341d7800f0ea62bf45bf845702f5003e1c482df011a0dac20082750ea62dfc316817913b6472c3d987bf001d05e65bf856d005218dc0d840df80c2037c01a8707071e0dac13a91270576224c44d8fdd169228343b8808d01da41ac0bc89d71f4e028206fc061006a09d452383af1fba1d1c5bf9339017202b46f5406180c2037c0cb81c506f627b43ac8253141e1c0c87b89d8838b0a8c051c757248a028a0cbc03501be0184522837b006a27ac3aa82530c8628320bccfe90425037e0308177143a3f748d7875316fe18b40468707142e2854256855d0b12122c2e5406180c205e406f806081471b9405140df8dca037a0bcd245017211045b48c0f02f2306a030c03500c246bc05c817710762d045ea8bcd02f3204405d8651095a1574228853918c21f220bbc0351435037e92282a30882018c3ab80a3842a41f2031c035148d01865ee845717c1017622b8a1e809700d452490a7148900d60bc8035085a017201ac04b00c605dc01a806113661c7c18e936906e626d202ec04b006a4dc2025c197069601740cb806301be3ffc0f5804b03260714376849b066228b41488893140e3e5c0518a9b13ed017606f8fff03d6018c02581930ab6071402e83310b4a28b202ec0df1ffe065c0f580630096064c0e28299054e017451e89f90c5e4da4327839d0146439c1a28a09044e08fc39a405d80c6037c7ff8299054e07ac02581930ab6147c2bd88411f26449c0f5806301be012c0c9851f032e156c0e288cb1402028c5fe805d07050a660f580df0096064c0e28373080e28f49b489e6832f018c06f8fff03d6012c0c9855b038a287c50b8a150a3e126c0cb857b13e621047da8f930a8a449c6b887a513c1018e1d68063053200d414f817713890a7e01a80df248a0d2c0259383146628ec4f6829f03250a660318a1d03d60afa031c3c1074a00d41e8819300961d74216803500c605dc14c89b51366199c4db43d1874a00d43ae8177136e0a4499e840e878300d49b8803501be3ffc0258a17271228540c9851f09f50eb601a81c51492287c94e83a58dca037a1c1c1c5006a28421a6c38510d50d2e2db80de863b05dc0e289c684fb0e140508fb0838b00d40e2827d052a4dc20e2c179063a07ac0e2827d02ee29ca18ec1c504fa05e44f942cd941e499c50341c582f200d40e242bf82ee2a520e2c27d038a012c06f9370838b09f40c9937101be3ffc9c586b3142e147c25681970af62874421874703890ace13b89d28533037c4d8405d811a017213ec74f074a0dec98e41c595fa071434d848e8467190c5034191815a27b20bdc3ad0321052680a80eb80d2031a040c47d238500d604080eb02f602040f584cb02ee00d41598ab9156e10b40308a6b0d7a29ea01ac081085a07ac0bb817b04fa018401a8a7714fe0a9c1cf849b224e47dc44c8a4d101a4be42bd851f14f100d60f5817702f609f4040803514ce2ab4555837306760e0c529883d150500d60bd808102ee07ac01a8149157e29c452e8233103a0d2a0a4c17b02ee07ac1cf814906e60a649b48a4b07fa298214cc3bf0101052653791f714b500d60bd808102ee07ac41e92f9013e052402880e105322afc01a8ab2853305dc13e9127093622641a68f2082f705ec040414994e229841488a6881030f040f584cb02ee05e4546831d0ab20f741d583d100c6293c53983710c66052454a86410e0a0afc8f688811112202c04082cd024a2a0408982930fc60f6c10182831c55020654a87050da602042288298829307ac0bb8179063a0f741e083ab07a2018c5a4838907ca162c83d874703ba05221f2c3dd046e0f021e8c1eb03e2027c1c280b307a2059c1658a7287bb07ac0bb8179151a0c740308a6314e60f4401b8a4e87a307ac88c83d115290f060bb81eb02f22a3454b855907820f9454a862f07ba018c5278a7306e229921eec1eb063a05dc97c809707b90f960f58fdd02f205dc5469119149e18cc4278a9687bb2a041488a8e878307ac0bb817907822a5a1e8c1eb013e0e1497c8167151e038401a43c183d605e40bb8a8d0782298a1a6c4cb15620dcc0bb834d0a3e4da4534434d82ee2a942038aaa866b1b1c5a08395173d0a2e368879b007907ae0f5833501be0a2c2bb834d013e0334250828b013e031c0df833f229a05843ef8065078b401c97a43838c9e0a4c7d6822704861cd21a6c0df0b6e0cd20f5c0df03d60cd60bc80df2232027c929811b1ffe11642aa838502ce0d34070853f0a820e0c1e280df1ffe0cd424d85550bf211ac5f088190ede1e6442382110af6041c31586d10e21))))) (q (q (q (ReplayFast.packedGroup 6 0x46007819300e202a41c28f8700c2004402e808589a60e140b581670d521c4202ec0e1006a27f450d8a0d06160212008c0a902322d247ee8519043603b4050805d00210186007819300e202a40f884d3070a16a42b983ab0e6e153c3cd8517253e187403081f28153134c1c286d9023e045c388809902d900762b390c50052006c00e856f0b0a1cf42514071817201c2042c03513fa2914506831b147101c6269800f032607cc262406183e20e1400781930e6e1d8c848865921ea1fec13e405d823a01a428c4025806a4bb2008c56d01c60074204806f02be0094122801102ad00962b6815f01c61c341c28fd10d32045437886ef04ae078a008c6a30e424984012400f801e01740088241043e13b41af84a4802300d4008806100ba003c10f920913ae28340388a4707fa28c2038c05d001e0c04008c03500ba003c030821f2412286c5188a0d06de15840088a47010a1a6c1584011806a0174904800f14360e4410f8a0d0226018407c8a3100e205cc0528339252a0eac008900080e349a43c9406180c20174904817880c31ef402ec00f00c24804038817b00ba02a40308457140227dc90989ca8153018402e9003011a27fc4fb862f015101c60308567001e46bc3a9832503ee0574038907c82f701744f9413593fe280490d89ca815327fc4fb841b24cd0176030800f240211d4030805d015241f4276813482bb41f427691af026b0d040e240a9868201843a9805d08ae13b405481d503f60aac0f5817b03620574070807f026905760ae8884826b04d418582bb06360aca09aca09026a28120bdc641032e05ec4408f931ae20bc43d18b95173215442908f14832f19045e0819717962f4c05a83e683f703ec8e1815da5b605720f5c06101521d4c02e8457143e06ec524415d910a05749cb812a83ab01742768475038b06b430c80ed02c204ac035806d0ee906ee5088a3d13b60c2c0bfc38d07a905ee70c82bc81530184014816100d601940838fff0152400c046800f03e21d4c02e845704f6098c1b0838b0c8e05ec0bf81bb1456123451a417f82fe06ee3998893112a3e5c3eb9305059906c61028a0e82ff0dac5158a35149217dc51e417b80c23ffc3a98457143e1ccc4498f970ee502d65e0852117a502a6030802902c2003c035827b25e90176030805d065a003c83e8471065a06d4958861903f901c600784ed1fba0b4496d80a880bb11d4030817b055605fc3a9832d001e0e9c22b856709da06d47d28029202a19040fb81bb04de071402e9271016a09641aa81fb05fe0a8403886e30dd2177202ec26d0c8e01741c9873311263e5c1b5807f0362483c519405d80ba058c0708a13143a04d450b41c583aa04ca0ddc56703ee06d41d382e904ca4d547e781a903b505ee030832d001e11c40bd82df06aa06ea0d8ca9b0e3a1584516405d832e01741ec8a9a832f2bbc3198bca82ff0184007817f1ffe3e1c1aa81bb094602042a3864482ff01840d882df06aa065c3a9832d001e0e9c22b81b503760bfc15586e302fd06ee19683a7036a4ac485882ff1ce211820d8c061032e1d4c22b8567001e07dc96d909102f60aac1d381b504da3f447e786b902ff128c3208a3d145601fc24993be82f701840cb92db2122159c00781f709da02a619683a7036a186413690a30ee9018605b800f00c20dec7ec4061815205dc0308035141a0c2c1498373146200d41c6800f0ac218bc933917f110209bc13b87911f261f4c4eb8d7103e2291c1d5811323524bcc17640a982ee018401a800f0e0a28c42b09267072222043c88f930152291c88290f10c8e1aec1278be308c902a601a800f060e0d542288f8715ea28e2030c035148a01840bb80a9006a081450640a980c205dc007817b015200d44eb839304ee00d419683a7036a4ac4513803513ae15b451882d103ee18cc24c825c82f7003c0308177006a0e4c518832f014a0baa030c035148a003c01a85a9148d003e0078061241227740309209001e06c41bd91f9074205fc03081b106f647e41d0924502f6115c904800f171a2dbc2568113054a2e220d8c1b102f60184904800f13e60dbc0bd80612412003c9b489f68363018422b800f24122802051d2090145065e196847082f7018422b9209001e27fc50091af0ea63f7438389f916fe162404684ad0c5a05ec4fb417f8c8627c2030c03500c227aa042d2bb0e35018601a800f00c202dc0428a0d006a044c1c08a311f0e28e425682a4810b1ef40bc4061801e0cb4030837b1f3e0e842c880b701f20a5c42a82d5038e4c0a030c00f016e0e0407c905909ea0c6434d8179010a00d450d8a4714720dbc0304085870203e4196829710aa433c0428bfc816f00d44fe405d8c6218bc57f40219fba0e242b685ec801f01741d78021016e3ffc147916901f622140bf800e816f00d44f58021001e017405b8fff075e0a3c8b480fb110a05fe38a84ed0c8201fc9cb90a925b637a40b88e2b02560cb40b140b7806a09d47ff91c313ae02340298631016d008600781b1004227bc0bf89e6804300840d8800f06e6065c0078a9b11023e4c02e8391075e06ec8b482c7224e014c4ed41bb9536221c3e788811f261a7c2b38391070a00a4269816b0036007407086a1038a0c240dd8802838b09d41634021806a06c40078a3913d6008452341b1806a003c22b8a39006a) (ReplayFast.packedGroup 6 0x8921b0c0df0006422a1a2c4ad22260e3c449889509ba1db41dd4327893e0c9a169c36f06ea057a088c3ab014e0442072c381052e433c36f87fd0bde1804314845b01ca0b4a19cc39904250cbe3ac87d885730cbc19c82b9068a36ba193c3610302032a191c1fd236607ea142c28506464f12142c323036a0c9c14286e903c50e2e763866b1d910c9e193838a871f25e4889438d8c6207521c5c3a717f60d54950431986321e3c335866f1ef10c463d78584861f0c3c1888258870f07ac109823d0bca094a163c28f058e08ea0c4c38f03d2062426140678eb600d405d80668707047c10281190d7a07aa1bed21304f50d8624f80cc86bf3b8c1af8ef50cea3bca1afcee306be19bc778435f8cd63b8a1a5ce351b2a04fc7704345867210846e04339865e0ae421b841f1b610ae621d843905710cc60ba811e865f0e1c9bf843d084e3caa192c32502a604e472743259dda04ec71d431f8a82456a18ec17500090c6e326865116a90c667bf8f7b0cea3d7a183c64d0ca22d02181c0ad1c920842180c71121890be6904800485370dec14d42eb85d6057c13a829085e3084c13a827c80cf3b5c175829101c2019c0af42eb84e609dc08f42e9a3a2094a16acf3f0cee3cea143c2a70c8212842498f5c833f067c9e38d8c833f067c21984271d410a0699682811d5e10f47584281884e10a475f41f39e96109c6de419d8c620dd41c68277061e45fa073c17b0016065a05cc1d5077a07ca04cc0990c3a0f3a001c003051a0a0406f400380060a3414089ed051a0a1c05c40a381ce003435680a3264502e63ab837d1f3e413c07385d10c7e16ac0c185651f9a351c370860e80070a04146828713921d643188715051a0a1c14080030172429c0ce86411bfd06761ba8631102206744f342d18abe1302001c759051a0a0413783750c620cf46b585710b12122c001869b0e320b444f740038006497c4f142d1910222247c988630d0a182c973872e859b0c7c14cc6330939016e16882cd02f23f74046856d053202dc149839705aa065c1b891f5067a18b4561805b0e0e018a16ac2cd08be05e2166c299072e02dc1bd870506e60b340ab801d1f0e065c12282d50c620f0a16ac29311021f8c0f48fd901bd0b3614c8109072e0b3403190fd11321e5c10882d1885a037a166c74f016e0a641868109025a1b5c092833d1c790b1e13e825d0bca09e20d0c1790c5e09b2072c1a101c90afe2ec87cd0ce619ec7ba42b38c5e04d201ac0352611010601a8040801700d40054005806a001203ec03500f90ac601a8bae855b00d499542a7806a49ea150c035266d0a7e01a8a58853300d45064291806a2b22147c03514d909f601a8b6484f700d4605426d806a28c2132c0351821097601a8b2e84b300d45b64257806a2e9a129c0351735093e01a8bb2849b00d45da4245806a28e2120c035180108fe01a8aae847b00d45e8423b806a2d62119c035182d08c601a8c18844f00d45eb421f806a2a4a10ac03512c9084e01a8bdc840b00d45e441fd806a2b520fdc035170907de01a8a7c83e700d45c541eb806a2dda0eac035171d071601a8b9082fb00d40be41bb806a2a120dcc035157906c601a8aba832f00d44eb4195806a2b820bdc035162905b601a8b0282bf00d4576415d806a2c220abc035138504d601a8b50823f00d459e4119806a2f7a08bc0351819045601a8c1e81df00d45b340e1806a2c5a05ac03517ba03bc5ec80e1022e02d42b191b7022a2f8208bc03501de2f640708bc107f62f7408a8be11796046408f82f9102a1db408b8504823f00d45ee86470ca2483459f4119806a2f7408a8be10ae21aec08c86470ca2411c59f4119806a2f7408a8be101de2f6408c84ad0a762f4a08cc03501de2f645ee811517c22f2c0708bc105f220543b683fb0a02045e1718404822b03845e080ef17b219343bf82f9179503be01a8bdd0ade2f2c0708bc10ace3f1c2c18aef091618cc3208451022a2f8432691131126225c403876f10c603bc241867d17a60fe421284b304763da454c865c822b00d45ee81138ade159c8da40e38dba4a92070c03517ba159c07040c9819a0324141923481c300d45ee849f218a2f642c1857117c21934882889910561e5c38380e117a612b40718a950a46042c28092ef08fe1e1c2ae8bca81c700d40708bd3095a2f7424f882b0f2e038c97780a5019603241378077173a1afc28383f90896182c23c40e389da044a070c79709da03840718113820e3ebc20240e3806a2f7424f821125de2cfc0528bbc81c31e5c54a810b04222cfc77b8b7906ca207c5ce40cf875637f2054c353229101c60328f9880d301a485140618142159c0078193218a122c22b801d00e204d4054856f0946018402a921b037502a600781930142159c862848b08ae01c400e8a4904ee01fc8b340a1806a28c401a8071148a00744eb800f032600d42b082772426180c24881b9148e13ac4f54071806a003c0c9801d0ada06542228a4713ae003c0c9856d088a00d49098a3080c30074007819325263e1c8e18afb07da0d6482582ac80bb033c11e805d10be10bc789405d88764e4a00ec00f0326004419f84a70b6e007202bc38500ae0284118401d88e603fc00f80b903e50046007819309a600740078193070a3e1c00886bb0da218e401a89fd148a291c51c84cd0e5d)) (q (ReplayFast.packedGroup 6 0x8fc0bf81ba81430c3c05040ad870e087a00cc7370cb215cc36884b521ca1e7c7d48018815308dc029407780a608dc00580530dae084c01681d506d60e4439b864707560104012824f02ea0a4c0d8811b02f609dc17287ed0f223fbc3e9807702e60bb405281ab04c6079c3f182a70c82335203bc00b02e2146c13d4053801601dc016827d00a60104368809f0016116438880cd04f6041c245872880ef014c01680410ae61b4403b8745070a027c22c85150a82132203bc02d00a601dc05686d10682010404f80a9019a1d7c2f384a0815b12d403bc31d0dae047c01686d703d602b4094820480a71b5c029811f02be07a41cd802d03d6002c10982eb0c62074a029c053009a014c03b802d072209c40f480b701720b6c31880bf03ee0c3c07240b980a602e40ba81ba81730e44016800b00ee014c05b870503d209c436883a90ffa0cac074863101721ecc4408349109a41a401c8175040102e632390c1056d02de005807d82ea06c2029c00b00a605ec05c8055049d014e36b82eb068204b401680410da2014c0fe805500fa0c2c0ca405380ee02e4138802d01e2014c05b40f180aa096205cc07703d209c41a0812d005a002c86080410ae61b4416d807d061612d41a0800b0172387417d932f0a3244ac2a0811d025e401c3d4877c81730d04005804103b602e41c6818f1fa901f674c8e9d1b0a01f474b8e1d03b64bd4738824908663a5203bc02d001609f403b82a1052243041c886d701320bac318917e81d300b403b80e587221b5c16983b70fde3e5c01683230dae0b4c1db87ef1f2e499c05b816c80ef01dc13c40e3a3b60842026c175053d00b619b804d005a016a053c275066100b601680e3063900b601692bf01ca1cdc95180a681cb013436b811f005a0e6c1c0820501d20bac07240e9813e04c2072c18904261c140af82d3236607a44408247251e1f8a071d187005b03e4026802d0dae03941b1803d063a087c129810904221e543b7846b040900b6016857301c61cdc32c845b257e029c36886170df900f6198828e805b03e402686d7005a013425086d1007a40d4734805c807b013401e80f9000a1284124849301ca1ea40749195032e0d2a074c189116e190415381f31e59037e87284b30fd100f68e3803d049201340c4805b01be0a1a026c5730da21d3417180e905921864026858102420a2c10e404d8da21d3407482c90c32013425140e9866e0372026c1c30e9a1b446a3804d08223eec38840bd8a5e0922048c49f063e08e486180f721660242044c49f02c2058c042844d105e0702037c61900de1fd43ac80d5082601b437f833f058101be3ac8701067e0b9c14d8124809b15bc18840218042190c0c9402183261afc3ac812d05b6049408490a7009a01bc1d18dd300420d944e589ff0c6239740b28e5a80433604386802080df01340c9836513b901363ac812d05b604940848333068d00060009009087e071c02680cb00b501362ed804d00de402421f86070885020e15f87cd037e0e2a000d1c100020134804843f038e07340f684db0112020c074408983da136c0e68001009a402421f81c90bb6071c0e580bd04c2097c12d82cb03520224078813d00090226037801f04d2022402d81a50aa504f606b822106be065c0a0813c817b01bc00081cd03da136c804843f038e02f4041c0830112154c0d280cd00b507b60e480dc839b072426f80dc837f1f3433786751d990696303806f0ade3fea0d0c1850c25056e326865113dd03760b186130009036606c80dd01b505563a9800a81b7056c06d413b8412117404480c6826f04dc0a8813b1af104de72781371b89050633c86731caa05047b4413d8faa055409e8e26832f065c0aa87fe80bb017491841979b7205046b941898016016a0bcc1250562394a0bbc125056238a20abc125056238aa06fc19b06b6493c0d28d7c814306ec18581f6810b112c112406387c6092202dc05b00c602140f68176810b02140b5817502ad021602d8063014205e436b86d102ee06240ab80f90762037c13681a124ce22243dc808517fa4a240cb418980c61b5c0ba817680c7018c050817900b606241998ef7048a157c0df833b224e065c4498f9703421c5c34d819b27364aba0dfc36100b5062603180a102f205dc1b7860504d9028602d856d01423ed401640a1881a016e02d8177014200b205bc6310311016e02d837b016e41747cf875d00061d3c0bc806306e64da4136416b801e064a0b2cbef0a621b82097c6fb0caa1bfa090c5412781036e0978004819315242c240119f8e482400840238682008c1ac854505e601ac802816a804706fc11c802303a20ae422682f300d60e3c80381c905e601ac80281210192014401640c9a72e0e142e391252581008e0df81d10572112c287838f039a0bcc03590070546002c06d812100460324065901b04be096c1b3816506f64b34104875b06310ae60e8824920120ae21c7c1bf03a2100c3038224854706fc36b8341037e0bcc0e68891005a15cc03580cb019a406c07e873701ba0bea112c2b9049106fe7fc81d1089609240e882b880ef037c0ba828f062e08ec54d88810f220a8c02083911f5e01dc0838b7b018d02662b0813480e30cfc04c8289013e031c06681bf0236002c8a684a10fbe01c41e2409988e6007400780f917fa02640c941ef83de) (q (ReplayFast.packedGroup 6 0xaac60a80631d52060c20580528037115c604826b183a0abc0ba808d23860012004c4570ace1164001800904d6006c0188c088037006c001808102ea02740028309064d006e2b3845908ae2c4c00d8b0081030024322854701020c72004c4570ace116400185890ea6002400d80318c822c4c14c827709223aea00dc5890ea6159c22c83ff24262c42004cc09180e1b2c32684d708f61302001c0f7011600241468003003602245ed401b81160a34004826f05122bac2cc82831675000e0188175000607242b391b70012022c1468bcf01160a340048bdb0c9a0a24575809b03820dd416840098006159c0188175000615bc2c180c505be0da40b48e7d093e0024245828901fa19040ac8031051a09bc0e0809b01be182c04881cd05564664817859b0386006c80940df8d0a0a7443086e91f2e037c8f682bc82b3000c2b78b7081fb16cc001408b806207240ba82b50382000c22b8283006205d414684ed00620c1c05d8f6902a6022a07bc1750061030e3419166811704b47b48dcf1dea04fc19581251ca9022629d800280ab04cc7fa804e80630014018832900063e9c1158faf00aa037418b80fd01ee022416f83f1003e0aa41aa835306ae04cc0e782ff21b2030c04586e9019102260448002820f3c5c78380731b51040631983f6809f013c048c09124561e2c6e140919b6603c4799404f9b923d8c0398f38806304040018005020e00c424f816302c2013c22380850b9a20bc0484031820e001402780308173011407b8158809f058406e806d02dd00c608380050506000c06e80b90b120be407d87530006122417b8571051209bc32081bd03a60704166803106160aec02781c68173001400180dd020e0a0c14481c90c820be407d8457037a02ec14680b9018a0a2413782cd038200c438390c103a60c2c15d82fd0526013c1fb87ed0fc6081c6ee41d38aa22ea43188ade820f041c00241cd839a370c6d380331b9107360e68f1501e23c6a0e6c59500b23d8a0dece6903cd041e14480030b6607b400c82cd0382074c061848b051a0a0c05c8161023a041c06e856f0ace2dc41f580f7006218740de844f0a9a0bec0e681e112ee1bf435d8731112a1f5c3d8855106360c0c59541ed83a6030c001849f051216cc3208161023a03742b782830ace2dc425a80f7055618740de854d05f607340f089770dfa14440ecc1d91b66370c9158dc883cf07646d98dc32452369a0ecc1d91e2a01cc78241d980b2043c79941d38472000a0e6d0210dd2144a0e4c0030ea616240628fdc838f366c77381131db9070e2ce845c83830a341448191832202d20a0c1411d4a3adc0948d8c837f0a9c32082eb1da50006042800100b906ee38383951126225444c87810fae1e5c176824325dd02860508165043d06ce04f835083574aac3fc41a98b56407c94d41a583e20e9c42c8848833f36340878ea4833b01cc9148d86826304c4097c12f243200cc757418b86a644a20bfd2e306821bfc0b084130fed05960508253061a07aa0aec34103c9052e6e680331b5505060a08be5005a361a0a0cd8b00b23a8a080c3410009038e17080ca81131864044403983d2193c88288931f2e3fa41ce870706ea0cec0ec8349109a1e0438c855f00721a240c540d781c61212069c56f0ac616149d886f101b901063cf90128017159c0078d470325000e06b8041062a0c74144814b0016034c13d80b5006e000a069c28900160a9c080855f06ea1c7444487b90082035c14b826f0282000c08f83a7070241ec19080d304510506144800b054e050408040d785120104080828d02fe06740cf800b02ca0db400582a70abe035c0ae419f80161904153809b0abe0cec1ba871d023222243dc91cb011a2ff40028253021212ec00c819e833b05fc14681010082002c141827d023e09742af819d052a0a3a0cfc609024a39320bfc28902fe0a0c148417f851a0a24073815f0c0605b20b8c7b30f723e4c4449127236604520a0c55f06ea05020b2c03704f505761fa871c82970a340af41418e3a22043df848482030a34141804105123bdc005823302ba08ec11e824108d2035e0ba808d17fa0012006ca15001a285c080805b08a215c450f87070ade064c32684912226035c449889705de1e12080c05b0ac209ac04d40d78ae2035c7b88fcf020222cc03d85688203026c6be83e881af15c42be87531e9a026c7e78d7d08cd003602d856f032612ec006800f1371025608585230689003602d856f0326042c2b88a1f142e148c00683450135003650b805b0ade064c2b88a1f001a27cc0808a030c9a1d4c291810b025a2dfc57e85d10712152c36493231692393c06b86210282025417b41418d1e092a09ec563261d03262a180c882633a9c75892291d7d04be752922b1d4101d620a807480f3105403c4129885e0922090c5290491044e211824881f3107c12440f1887a0922074d119036503962b0820e817f027c1a640b9a74a0cd205bc013041502a614485b4813702d450e400d801a062204ac3a7029501de9d4805c80a709240cf8e61050100660898018805b10ac12440198032016a015c1eb040a12442288e192016120a00cc07700a61cdc32c802d0dae02a400c80b7012a026c0154095805a014c05486d70e6e196403b8019016e0d0416e8095005502de00580ad036605d405081f7053e) (ReplayFast.packedGroup 6 0xb5c07f84bd006e079402481af214a14447c5881700a901ae0c482a6806f00c402d8003100100c604b8005006e026401881cb03a2025c2fd805b000606241bd827f03660f3480387a9054e1904035809c806f02640118097006e028401881d10c32006443d82b1024a029471940378152026401b80230062072c0e8809703120e040d58005054e190404c809700320276158809c806f00c40e581d100b6000c1e686ef006d02966b780730149026601881b5013202a4175803103a2025c02d800302020012054c031039602aa04cc3bf00b5025e04c832d015a186402d8003030202a2048c091012e067475040ad80b618640019204813300c42fd805b01320cfc25e861900d6401c056818107a502b602d8619000602a204cc031015a06dc04c80bd025603540d640bd806207440b040ad806207442fd8217200d02ae02d800303120e140d9406780b6000c0c48066814b38dc37a8e50813b396c6bb86f5029e38e2018c0ad014a00c402d800303121bd40df8031015617240eb809c8157016c001809f03ae08d2052c03100b6075c0598031014a016c00181890156039c05680b504ee1bd41538ed2815b0cf401840ab806202ac1a0833d053e05d40af40ab8062029402d80030c6202ac7698dd504ee0d0419e8f6f02a2087a055c6f5006102962e4805b031202940558d7d045902ae02d800303122fbc2988110814b172402d8003031202ac7ed863d0c4a27d405240ab81560cf401140ab9f224c42054c4a10199029629b80228063016c00181db0062029411782550199029601881890c8102760c4805b0c7607d4054403180b6000c01881da8133006401140318c32382402d80030c32184412a80cb1ce600c40a08679019d025e048819d00b23622040d2f9009b062410f80bd044d00f6001809f0199008e012803d06de016c00181890eb6008c062803504ea03bc04c82b30981008e0c4875b004a00f4011804d00b6000c0c4811b010218c43208ed281030204070404d807a008c02d8277009a00f413b8023004a02061b7911311263e5c8f6805b023605b2026c11b01c100f6011805b007a013425a823c809b00f40118119004a016c1f581eb15360274440403d80460464129802500b6089c321811f0236057c1fe82048047008c08c864d0046087c04b8119004a44144498899100e1e5c97780a500b6000c0638205011a0392011c02506de008c02d827504ee020401e819f11263e5c02680bf0c5a04e2011c2ad004a016c00181890046122c3ad80c5010219347eb862d0c5e18c405f816c8047008c02d8003010202ac74f819f11321e5c18e805b0006087c04b8e310422051401e9103200a3832055c1890eb5020608c81750371008e002833700460c24156805b000606240ba8253023207ac056809701020a4c0cf889903761e5c01e8173014a062c88180f4813b3e4c0cf40978212094a011c02303121d6c002805b000638c46c9813f1d8901f602d8003056202aa012c189022a016c05a802500fa062402d925306fa039a012c0250312016c05a8175036207540408391022a000c3ad809d076a031404b881f054e030a04ed0fd11361dc40c4805b016a02741db817b030e0bc2012c18900b602d40ba81b1022a000c012809d0eb605ec08d82f1018905a60018168834703c4758419fa5be0ba2079c0f31ae9063602893c3215505be0ed81e30092485a0a5c1510c1903e68e082350ba635f2062c0bb018900b607880591e3d00860a58dc680232f9407c802d1b3d002e00589f70022008450a4011801627dc02d817505f1002e0b780050016285402d801100c22742008c01100b5002e02d87590016016a0b7c18d02de28d20c6c18d02ea28520c6c05b031a0b9c0c9418d80b60d9414d8a0682df115c02d4061a41201820b4c0470199056675a92191d5904e638e855508b1040e2d9816a81e704e46cb40bd847a0ce40f540a3817a048413240959d4a197c757404b819a449402e402180b6482400290a7004228d402d8d810206429c51e80f306ee0b9c3ac80a30666064c02583c9095a042c1d182a513dd008602d9209000a008414d805b1b02040c0798a0905ce028c0c98095141d008602d9209000a0b9c010408186d60dcc109403180620202080c1011d3205446c24101829e054c6c640f58ad603d443840df81be3a6a07ec003019903de7568eb524523b1206fc1531d81033e0678f0b1b4201cc77f40cf819e01640878f28819f36b49148db88103020478740c5806a3b5a048c19f1d5d022e2b7850916e202262bf8664810315d479640638b9e033c8964037a736069a018c0310446044c6d340319e0a04a46d940098f1a002200dc37526d1002600484570ace11645758bdb178e18cc00d8fdd0c9a00c200dc45700122f6c1cf8bc70346115c004856708b22bac5e3863317b619340188b490036018a018cbdb0b8202d200dc0090ace11645758003178e00dc59d845717b619340c1900d04ce06dc17a90af026e2a42004c56708b20024245849f003600c458082772436030c603862d00c71d4c5bf403180360024245856708b200c413580628063006c004848b0ace1164018806380c604048b3406384ee2c441fb836f0cad00c6004849f0556006c3a981dd16fe102c316818d0265006e004849f08ae159c22c80031626302413b86330036)))) (q (q (ReplayFast.packedGroup 6 0xf7c030800501f612e2060c0eb020e48a40764061812603ba021c061000a011c020800900d2000c0e6803b003e010c1548e79012f19b409b404380d2002400f900901b2001400184b30a16036c02181050036036c16281de80c301a4070405580c248643c58daa808f01a403b8056808301a40448056801317ac03491210006025c891859d03f2166c023804100aa19dc03485eb012e4484891859d03f202dc00280c1019e370461c8121028e359c81780790011033e0a88df71e6234a40a18e15205e12040388fcf1ec9025e891859d03f2448432f809580f2025c2598088808301d40208cd31b1e3afc03980951d61010603a83e1008230b46c6922b1b120256809865f00da01e428690e4808301d4078878b19a2025475780790a1a010205bc069019100ee01d8ea71d7e01646c7407780ce1f7c03b80dd0626033c02e80110dd2102c8ca80b6819f033c2514077819e1bd4251808500ba01dc9be40cf80ce024c3204011819e004406780e91b46088c6d7408180060ee406540778102197c03b40ef80fe05d40c840ed821e3712075cf35020e01646da40e9819e044c0948f0081cf0b54338866d1e710386064834100061d22064c003003e38240ae4045808a04ac1f880d90191013e02781990cee19b479d80731b95037e0ec86771e7a01867b392291e3d0006030800081af040c000408b81160002044c0890001018e03180008013002400040d59cfa0002069c0d30001032609e800080df01bc00040c581920002061c78d000102fe1068000817b0cbc00040b9864e000205bc301000102d64598000816714ec00040ad85360002055c489000102a618f8000814f16cc00040a596e20002051c2e30001028617b8000813f3604000409da18a000204cc2df0001025e8ec8000805300a400040939f8e0002047c88500010206863800080fb428400040798ade000203ac563000101c62b8800080d71d440004069893e0002033c753000101963a6800080b7162400040578b0a0002028c583000101362be80008093159c000403d8aca000201dc03b1d4a16546c6403b81e200cc6c34039830644643ef40378c4604ea01ac069019500c63ac8000804b46dc000402388ae000200fc4490265006e00d814b01e5006e0a9800782964f2a000c05b0036007c011837900020e8c142809f00620142000c189003e008c003801b000204b402d883d25f20b1a003c0070312009408a85f904f5009601180070036000402d883d25f200941b9803526d209342f28230806b000412b85e504810096003801f03f617e40e24023800205d40118007004a007c1c1402380360004096838500b6027c0b384590a8a4be40038023016601240d24031835203a2003c01f00360004096805b000e0f1c00c92f902ea0132017c5ff005700ac80940078036016c0018851000e0eac00d801f00b60e1404f80e90352059a003c0010032001c053801f00360004096808100b5001e000812d003e059409282b10062016c001807d02ee389437886eb1c5a38bc2dc85e300b6000c713801b0002001c97c80a2800f016c001801b013e37640ff92ad1ada214c42b802f0f060c14049800700e9007e19b801b00b6066c04f801e8057000c075401f80360dfc02d800303121f2c11a401b8036007c0c4805b005610b405a402b805610b400d402b80d600d400c801f00d600d4102815f0ac2114424882d323da2224405846f011e02348b5803b0e0a222c3c388810312190410a822715ea12c4257823d24da00dc10180390b7619c40f7802a807301ac00d8001025a00c402d823702f100de035801b000204b402d8003046e055a01ac1890c82007c018805b0006026c102875b02320b4c2b08ed3012e3de200dc035003e000400d811f00ce0064113810b01ad006e01a805b0006006c01b935b01dd00de09a8189104e09f200dc05b0006062432082a7006a09cc769874f003609ec01c81168037016c0018189054e190401a82731da61d3c1bd905d006e093c00d824c806f016c0018189054e190401a82731da61d3c1bd905d000204b40b881091c56434401b827303d200040968189031a023410c884d06e2075201bc05b00060624153864100020ccc06f4035803e000402d800302be0a441bd816d20ba065408491e8803f05d4000c005068200c402d800303ca007c77b91c10001007e02d80030062079401e8e710003016c001803103c600040c4803d0c820a9c01a8057029a06dc0118037075602e4086801f01da06b202bc05b000600c40f1803505d6019c74d8ea91b223b1c00c82cf1ff23aca01ec03100b6000c0c4811b24a60e1404f92f9007a134c2508167018e03b41a0816100ca015c25491c10fbe1d7c0f1817f08c217cc80340018062016c00181890002046c1c2809f25f2145401e84a101f217fc2244001831219041538647006a00c402d800300f20d0474d81e503c601c40c7800109161a044308fe9013202d4073827d07664a5a04cc189054e1a044308fe905a621740b68349026901e601a82eb068201c6018805b029a000c0f181b720360d3c17a81ac806b016c0c4837b000a02dc9228071054e190404c805b000a0dec19f8bfb00060f5c0c480710c820a9c1d780bb006a373c0be879d0ef201e204cc03107e2073204bc671098100de00c8023067e016c00180710062) (ReplayFast.packedGroup 5 0x4e00d8003003201a48cc83f3002a004c00b803f1786031427386ef003f013c0128198802f01a41f980132332006404a80dd01b6005c1968044802f01a48cc801907e6004c00b80950246036a00dc01900d2009c00f8617035a037400d84e8803f00ac0048003018e01a4016802b0012000c0638069225a007c16183f2804f00ac0348027005e44b48cc801e805f00ac01380090006031c034802d84c2077c704801e804f00ac0048003018e0064034919b0c2e00bc05980bf0186079c05d80af0162018402f8004803300b4015800901aa023c0498069004e00641f78003018e00dc019816e806f406c13080a3017500ce37a858e805b00b401c802100d201dc00c83ef0b1d00b6013802d00d200641f7804100d200641f78003012100b6004800322f6031a013c06900320fbc001803b004e00cc016806900320fbc001802b033207343368f1d00b2372a013c03300d200641f78009000607640648131000a037c01380371fba018201bc06b017a02ea019c039004201a400c83ef00ee00da016c06900320fbc001802d00ee00e4017802102b219c4021402f9afa446403d402d80d200b40e6867700d2000c015812e805b01a4001802d0cd219dc7558033033100b603481cc8033000c00c8fcf005a185c017859b00d2011c7bc937d004200da023c00300323f3c0168617005e166c03480470ce23b4c9be802102b1011e00180191f9e00b430b802f0b3601a47bf937d0042010e79292191e8900be01786690cee3b5a017cf7b0cda3b2a016c0191f9e166c034800300ee00840168617004f06640ec81310cda19dc07392291e3900662ce859b00e2006403280630e860d4c017803d004d00be00c806500c6002400180710e860d741a9931b008601a430b8641005d010e2ce859b00d23e1480980d1011500be01680df01ed00b6730804f00a5006601580190c2e007a00cc07100d2398473483f1002a004c7368ddb0032022403180b705b2036a00cc06907e2005c2cf8019097100ae0048069005d00960128073034500966c4922b1b1d008600480690055006e1f7919907e6036c06e80d30656049a004c0690012006c03c804d00424ea42c7402180360134010401b8092006a010c00900d200840168f670b2a3c6200dc025003500de02a8f3d1e1216546db4025a37e000c01b800900d20094048804183ce19b40604025818a07e42d191bf000600dc043800900d200fc205806d04361ba40e6803b012e0384002401b80d2010c02b86f5004a46540b0801b0009009602080470086015c012800900d2000c04881e70cda01a400486f501ba00c40aa80d901823f440308005097a)) (q (ReplayFast.packedGroup 4 0x224c7cb84bd023a000c000800b0052004c3f5401b814e026a008c0190e5a004200cc003000200340118a1e800300240008017807a019c02b4001800605d4002800b052a0074000802300fe4dbc4ec865713b500564f98ef7142d004e00180d68023000c1cf8391143d0036004803101490026001800900e20034216815a801b01e4004801900220054092800d067a0c92008c0ad0011003600480a1074601c47e8854b013e0dec01880ad23ca0f2c80f82508013000c03c816b000a000c0ba800c800f114430f400380060024024809d0042004c0424003802200240018017000a016c37a8101003604dc0038673032d001e00880050036001a00bc009002e01e405540178006002406580852282166c2d18083002e007a010c009000600d200fc0090006012a00dc0090006032c0d080cc8033005400240178c7602d431f40118682004200ac33f02c2058c008807d00de128a008c00301720042009c61900230044004816901fa005400990510109005603a912080230024001801500b602a400880cb01fa020403c86e90dea145c0c280dc802b002402e40138012000c028807901c5002600480690006031c00d8013002a02442c780770081005600c800900d2000c01081490b461ddc04a4013803601a400180130b3617342e98021003d) (q (ReplayFast.packedGroup 2 0x26c317838101320234072880510163e4c444834321f9001e0018005014e064a002c00300160004004809b0ac2006438384510c9a444c0028893112e1e143b784ef000d001600180190c9a000400585610c5e003c002810b09820d141b98014801f000c00780108013002400b40118006064c008801921fa) (ReplayFast.packedGroup 1 0xd0006000400281930036000c000800713e60064326800b0c5e15841b984c0800f000c000801900163bdc50b855d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32536 : (runProg 6 (evenMask 217) (s32536,get4 s32536 0) p32536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h39 h56 h64 h68 h78 h79 h80 h84 h102 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s32536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1096,(R Z4837 u8 8),Z1096,Z1096⟩,⟨Z1789,(R Z5797 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2614 113),Z7167,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3873,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u84 Z1232 84),Z4991,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u39 Z1996 39),Z6252,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7559,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u78 Z503 78),Z4327,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1409,(R Z5475 u102 102),Z1409,Z1409⟩,⟨(R Z2211 u47 47),(R Z6544 u108 108),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7734 u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4587,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5616,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R Z2482 u108 108),(R Z6809 u68 68),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3366,Z7846,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1128,(R (R Z4859 u8 8) u102 102),Z1128,Z1128⟩,⟨Z1824,(R Z5956 u68 68),Z1824,Z1824⟩,⟨(R u113 Z2708 113),Z7323,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z290 78),(R Z3975 u8 8),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1304,Z5019,Z1304,Z1304⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R Z6376 u108 108),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R Z2970 u60 60),Z7643,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z559 u79 79),Z4403,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u124 Z1443 124),Z5516,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2244,Z6608,Z2244,Z2244⟩,⟨Z3195,Z7761,Z3195,Z3195⟩⟩,⟨⟨(R u84 Z924 84),Z4687,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1580 93),Z5666,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),(R Z6840 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1155,(R Z4892 u8 8),Z1155,Z1155⟩,⟨Z1847,(R Z6024 u68 68),Z1847,Z1847⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z7369 u64 64),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z383,(R Z4027 u8 8),Z383,Z383⟩,⟨Z1342,Z5418,Z1342,Z1342⟩,⟨Z2145,Z6440,Z2145,Z2145⟩,⟨Z3019,(R Z7668 u108 108),Z3019,Z3019⟩⟩,⟨⟨Z575,Z4470,Z575,Z575⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5541,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2314 109),(R Z6672 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3260,Z7789,Z3260,Z3260⟩⟩,⟨⟨Z980,(R Z4745 u8 8),Z980,Z980⟩,⟨Z1647,Z5715,Z1647,Z1647⟩,⟨(R u49 Z2529 49),(R (R Z6863 u68 68) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3827,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1193,Z4967,Z1193,Z1193⟩,⟨Z1931,Z6155,Z1931,Z1931⟩,⟨(R (R Z2836 u103 103) u120 120),Z7504,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z459,(R Z4086 u102 102),Z459,Z459⟩,⟨Z1368,Z5449,Z1368,Z1368⟩,⟨Z2182,(R Z6492 u64 64),Z2182,Z2182⟩,⟨Z3051,(R Z7705 u108 108),Z3051,Z3051⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4527,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1493 93),Z5575,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),(R Z6748 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3319,(R Z7816 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),(R Z4815 u8 8),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1712,Z5752,Z1712,Z1712⟩,⟨(R u49 Z2576 49),(R Z6994 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3674,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1106,(R Z4842 u8 8),Z1106,Z1106⟩,⟨Z1811,(R Z5806 u102 102),Z1811,Z1811⟩,⟨Z2626,Z7207,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z233 65),Z3877,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1239 84),Z5001,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z6268 u108 108),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u49 Z2902 49),(R Z7604 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u15 Z518 15),Z4350,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1413,Z5489,Z1413,Z1413⟩,⟨Z2229,Z6560,Z2229,Z2229⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7740 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4602 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5624 u102 102),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6820 u68 68),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,(R Z4866 u8 8),Z1134,Z1134⟩,⟨Z1828,(R Z5976 u68 68),Z1828,Z1828⟩,⟨(R u113 Z2720 113),Z7337,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z3998 u8 8),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1315,(R Z5024 u102 102),Z1315,Z1315⟩,⟨(R (R Z2082 u102 102) u120 120),Z6392,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z2979,Z7647,Z2979,Z2979⟩⟩,⟨⟨(R Z563 u79 79),Z4419,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u84 Z1447 84),Z5522,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2251,(R Z6632 u108 108),Z2251,Z2251⟩,⟨Z3208,(R Z7769 u108 108),Z3208,Z3208⟩⟩,⟨⟨Z934,Z4706,Z934,Z934⟩,⟨(R u93 Z1592 93),(R Z5678 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2514 113),(R Z6844 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1169,(R Z4903 u8 8),Z1169,Z1169⟩,⟨(R (R Z1868 u68 68) u108 108),Z6052,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z7375,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),(R Z4043 u8 8),(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1349,Z5426,Z1349,Z1349⟩,⟨Z2152,Z6452,Z2152,Z2152⟩,⟨(R u124 Z3026 124),Z7674,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z579,(R Z4478 u102 102),Z579,Z579⟩,⟨(R u29 Z1473 29),Z5549,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6684,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3293,(R Z7797 u108 108),Z3293,Z3293⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4799 u8 8),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1655 u80 80),(R Z5720 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2549 113),(R Z6869 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1198,Z4972,Z1198,Z1198⟩,⟨Z1945,Z6188,Z1945,Z1945⟩,⟨(R u56 Z2841 56),Z7523,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z483,Z4101,Z483,Z483⟩,⟨Z1377,Z5457,Z1377,Z1377⟩,⟨(R Z2186 u108 108),(R Z6508 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3083 124),(R Z7711 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4535,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1500,Z5586,Z1500,Z1500⟩,⟨(R u109 Z2361 109),(R (R Z6763 u64 64) u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3326,(R Z7823 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4820 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1735,(R Z5759 u102 102),Z1735,Z1735⟩,⟨(R u49 Z2586 49),Z7113,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R Z4848 u8 8),Z1114,Z1114⟩,⟨Z1815,Z5838,Z1815,Z1815⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z7247 u64 64),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z266,Z3881,Z266,Z266⟩,⟨Z1254,Z5006,Z1254,Z1254⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6284,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2927 113),Z7625,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z528,Z4366,Z528,Z528⟩,⟨Z1425,Z5497,Z1425,Z1425⟩,⟨Z2235,(R Z6576 u108 108),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7747 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z900,(R Z4618 u102 102),Z900,Z900⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5646,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2494 49),(R Z6824 u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3732,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,(R (R Z4871 u8 8) u102 102),Z1142,Z1142⟩,⟨Z1832,(R Z5992 u68 68),Z1832,Z1832⟩,⟨(R u56 Z2749 56),(R Z7342 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z332,(R Z4007 u8 8),Z332,Z332⟩,⟨Z1323,Z5040,Z1323,Z1323⟩,⟨(R u45 Z2096 45),Z6408,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z2986 124),Z7654,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z567,Z4427,Z567,Z567⟩,⟨Z1451,Z5530,Z1451,Z1451⟩,⟨(R Z2266 u60 60),(R Z6644 u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7776 u108 108),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4736 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1617,Z5697,Z1617,Z1617⟩,⟨(R u113 Z2519 113),(R Z6850 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1178,Z4956,Z1178,Z1178⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6092,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7382 u64 64) u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4062,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,(R Z5434 u102 102),Z1354,Z1354⟩,⟨Z2159,(R Z6468 u108 108),Z2159,Z2159⟩,⟨(R u124 Z3031 124),Z7680,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z583 16),Z4506,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5554 u102 102),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2325 109),Z6696,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3300,Z7803,Z3300,Z3300⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4804 u8 8) u102 102),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5733,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6875 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3569⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3852,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1203,Z4978,Z1203,Z1203⟩,⟨Z1949,(R Z6208 u108 108),Z1949,Z1949⟩,⟨(R u56 Z2847 56),(R Z7539 u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z489,Z4115,Z489,Z489⟩,⟨Z1386,Z5463,Z1386,Z1386⟩,⟨Z2192,Z6520,Z2192,Z2192⟩,⟨(R u124 Z3091 124),Z7718,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4551,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 Z1505 29),Z5598,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),(R Z6770 u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3339,(R (R Z7829 u64 64) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4826 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1760 u102 102),Z5772,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2590 49),(R Z7136 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3688,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1119,(R Z4853 u8 8),Z1119,Z1119⟩,⟨Z1820,Z5846,Z1820,Z1820⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7285,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u78 Z281 78),Z3885,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1286 93),(R Z5012 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2042 56),Z6359,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2942,(R Z7636 u108 108),Z2942,Z2942⟩⟩,⟨⟨Z542,Z4378,Z542,Z542⟩,⟨(R (R Z1439 u20 20) u60 60),Z5508,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2239 u108 108),Z6592,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3180 u64 64),(R (R Z7753 u64 64) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4667,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1566 29),Z5656,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),(R Z6834 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1146,(R Z4884 u8 8),Z1146,Z1146⟩,⟨Z1836,(R Z6008 u68 68),Z1836,Z1836⟩,⟨Z2778,Z7348,Z2778,Z2778⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z4014 u8 8) u102 102),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1330,Z5046,Z1330,Z1330⟩,⟨Z2133,(R Z6424 u108 108),Z2133,Z2133⟩,⟨Z2997,Z7661,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z571 16),Z4450,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u124 Z1455 124),Z5535,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2299 45),Z6656,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3245,Z7782,Z3245,Z3245⟩⟩,⟨⟨(R u84 Z970 84),(R Z4740 u8 8),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1637,(R Z5708 u102 102),Z1637,Z1637⟩,⟨(R u49 Z2524 49),(R (R Z6856 u68 68) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3800,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1184,Z4961,Z1184,Z1184⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6131,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2828,Z7390,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z441 65),Z4074,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1359,Z5442,Z1359,Z1359⟩,⟨Z2170,Z6479,Z2170,Z2170⟩,⟨(R u124 Z3035 124),(R Z7696 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4515,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1488 93),Z5567,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),(R Z6712 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3309 124),Z7809,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u84 Z1033 84),(R Z4811 u8 8),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5741,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),Z6920,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3578⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3857,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R (R Z1222 u8 8) u20 20),Z4984,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u39 Z1984 39),(R Z6232 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2856 56),Z7543,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u78 Z497 78),Z4318,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1401,Z5468,Z1401,Z1401⟩,⟨Z2199,Z6535,Z2199,Z2199⟩,⟨(R u124 Z3100 124),(R Z7726 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4572,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1528 93),Z5606,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u16 Z2453 16),(R Z6775 u68 68),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3353,(R Z7836 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4831 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,Z5781,Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R (R Z7157 u64 64) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1098,(R Z4838 u8 8),Z1098,Z1098⟩,⟨Z1799,(R Z5800 u102 102),Z1799,Z1799⟩,⟨(R u113 Z2615 113),(R Z7169 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3874,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1233 84),(R Z4993 u102 102),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6255,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7560 u64 64),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u78 Z504 78),(R Z4334 u102 102),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1410,(R Z5476 u102 102),Z1410,Z1410⟩,⟨(R Z2212 u47 47),Z6548,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3105,Z7735,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4588,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1533 93),(R Z5618 u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6817 u64 64) u68 68),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3373,(R Z7847 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1131,(R Z4861 u8 8),Z1131,Z1131⟩,⟨Z1825,(R Z5960 u68 68),Z1825,Z1825⟩,⟨(R u113 Z2713 113),Z7327,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z296 u102 102),(R Z3990 u8 8),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1307,Z5020,Z1307,Z1307⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6380,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z2973 124),Z7644,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4414,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u84 Z1444 84),Z5519,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2246,Z6612,Z2246,Z2246⟩,⟨Z3205,(R Z7762 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u84 Z925 84),Z4691,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1581 93),Z5667,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),(R (R Z6841 u68 68) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1160,(R Z4893 u8 8),Z1160,Z1160⟩,⟨Z1850,(R (R Z6027 u64 64) u68 68),Z1850,Z1850⟩,⟨(R Z2785 u102 102),(R Z7370 u108 108),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z389,(R Z4030 u8 8),Z389,Z389⟩,⟨Z1343,Z5421,Z1343,Z1343⟩,⟨Z2147,Z6444,Z2147,Z2147⟩,⟨(R Z3020 u60 60),(R Z7669 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 Z576 16),Z4471,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1468 29),(R Z5542 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z6676,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3261,(R Z7790 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z982,(R Z4746 u8 8),Z982,Z982⟩,⟨Z1650,Z5716,Z1650,Z1650⟩,⟨(R u49 Z2530 49),(R (R Z6864 u68 68) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1195,Z4968,Z1195,Z1195⟩,⟨Z1934,Z6156,Z1934,Z1934⟩,⟨(R (R Z2837 u103 103) u120 120),Z7507,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z475,(R Z4087 u102 102),Z475,Z475⟩,⟨Z1369,Z5452,Z1369,Z1369⟩,⟨(R Z2183 u108 108),Z6495,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3079 124),Z7706,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4531,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1495 93),Z5576,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),(R Z6753 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3320,(R Z7818 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u84 (R Z1040 u68 68) 84),(R Z4816 u8 8),(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨Z1723,(R Z5754 u102 102),Z1723,Z1723⟩,⟨(R u49 Z2577 49),Z7029,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3675,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1107,(R Z4843 u8 8),Z1107,Z1107⟩,⟨(R Z1812 u103 103),(R Z5809 u102 102),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2628,Z7233,Z2628,Z2628⟩⟩,⟨⟨(R Z244 u77 77),Z3878,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1241,Z5002,Z1241,Z1241⟩,⟨Z2030,Z6272,Z2030,Z2030⟩,⟨(R u49 Z2908 49),Z7607,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u15 Z519 15),Z4351,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1414,Z5492,Z1414,Z1414⟩,⟨Z2230,Z6564,Z2230,Z2230⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7741 u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4603 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,Z5633,Z1553,Z1553⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6821 u68 68),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1137,(R Z4867 u8 8),Z1137,Z1137⟩,⟨Z1829,(R Z5980 u68 68),Z1829,Z1829⟩,⟨Z2731,Z7338,Z2731,Z2731⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R Z3999 u8 8),(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1316,(R Z5027 u102 102),Z1316,Z1316⟩,⟨Z2083,Z6396,Z2083,Z2083⟩,⟨(R u124 Z2983 124),Z7648,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4420,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5523 u102 102),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2253,(R Z6635 u108 108),Z2253,Z2253⟩,⟨Z3209,Z7770,Z3209,Z3209⟩⟩,⟨⟨Z936,Z4707,Z936,Z936⟩,⟨(R u93 Z1594 93),(R Z5679 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),(R (R Z6847 u64 64) u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1170,Z4952,Z1170,Z1170⟩,⟨(R (R Z1869 u68 68) u108 108),Z6080,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7376 u64 64),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),(R Z4045 u8 8),(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨Z1350,Z5429,Z1350,Z1350⟩,⟨Z2156,Z6456,Z2156,Z2156⟩,⟨(R u124 Z3028 124),(R Z7677 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z580,(R Z4479 u102 102),Z580,Z580⟩,⟨(R u29 Z1474 29),Z5550,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),(R Z6687 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3294,(R Z7798 u108 108),Z3294,Z3294⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4800 u8 8),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1656 u80 80),(R Z5723 u102 102),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2550 113),(R Z6870 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1199,Z4973,Z1199,Z1199⟩,⟨Z1946,Z6192,Z1946,Z1946⟩,⟨(R u56 Z2843 56),(R Z7530 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z485 u14 14),Z4102,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1380,Z5458,Z1380,Z1380⟩,⟨(R Z2188 u108 108),Z6512,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3085 124),(R Z7713 u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4546,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1501 29),Z5588,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6766 u68 68),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3331,(R Z7824 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4821 u8 8),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1736,(R Z5760 u102 102),Z1736,Z1736⟩,⟨(R u49 Z2587 49),(R Z7117 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1116,(R Z4849 u8 8),Z1116,Z1116⟩,⟨(R Z1817 u103 103),Z5841,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u84 Z2664 84),(R Z7264 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3882,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u29 Z1255 29),Z5007,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6288,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2928 113),(R Z7629 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4367,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1434 u20 20),Z5498,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R Z2236 u108 108),Z6580,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7748 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z901,(R Z4619 u102 102),Z901,Z901⟩,⟨(R u29 Z1557 29),Z5652,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2496 49),(R (R Z6828 u64 64) u68 68),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1143,(R (R Z4874 u8 8) u102 102),Z1143,Z1143⟩,⟨Z1833,(R Z5996 u68 68),Z1833,Z1833⟩,⟨(R u56 Z2750 56),Z7344,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4010 u8 8),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1327,Z5041,Z1327,Z1327⟩,⟨(R u109 Z2110 109),Z6412,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2987 124),Z7655,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z568,Z4430,Z568,Z568⟩,⟨(R u124 Z1452 124),Z5531,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2267 u60 60),(R Z6648 u108 108),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7777 u108 108),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4737 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u16 Z1618 16),Z5700,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2521 113),(R Z6851 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1180,(R Z4957 u102 102),Z1180,Z1180⟩,⟨(R u45 Z1879 45),(R Z6100 u64 64),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u39 Z2801 39),Z7383,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z429 u13 13),Z4063,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1355,Z5436,Z1355,Z1355⟩,⟨Z2160,Z6472,Z2160,Z2160⟩,⟨(R u124 Z3032 124),(R Z7681 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z584 16),Z4507,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1484 93),(R Z5557 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6700 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u124 Z3302 124),Z7804,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4806 u8 8),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5736,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6876 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3572⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3854,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u56 Z1205 56),Z4980,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1950,Z6212,Z1950,Z1950⟩,⟨(R u56 Z2850 56),Z7540,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u78 Z491 78),Z4118,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1394,(R Z5464 u102 102),Z1394,Z1394⟩,⟨Z2193,Z6524,Z2193,Z2193⟩,⟨(R u124 Z3093 124),Z7719,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4564,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u29 Z1507 29),(R Z5599 u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2420 109),(R Z6771 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3341,(R (R Z7831 u64 64) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4827 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1761 u102 102),Z5773,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2591 49),Z7141,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1121,(R Z4854 u8 8),Z1121,Z1121⟩,⟨Z1821,Z5852,Z1821,Z1821⟩,⟨Z2681,(R Z7291 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z284 78),Z3886,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u93 Z1287 93),Z5014,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2044 56),Z6360,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2946,Z7638,Z2946,Z2946⟩⟩,⟨⟨Z546,Z4382,Z546,Z546⟩,⟨Z1440,Z5510,Z1440,Z1440⟩,⟨(R Z2240 u108 108),Z6596,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3181 u64 64),Z7754,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u84 Z920 84),Z4671,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5658,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2506 113),(R Z6835 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1147,(R Z4887 u8 8),Z1147,Z1147⟩,⟨Z1837,(R Z6012 u68 68),Z1837,Z1837⟩,⟨(R (R Z2781 u102 102) u120 120),Z7349,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z4015 u8 8) u102 102),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1332,Z5049,Z1332,Z1332⟩,⟨Z2136,Z6428,Z2136,Z2136⟩,⟨Z2999,Z7662,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z572 16),Z4451,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u84 Z1456 84),Z5536,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2306 45),Z6660,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3246,Z7783,Z3246,Z3246⟩⟩,⟨⟨(R u84 Z971 84),(R Z4741 u8 8),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1641,Z5710,Z1641,Z1641⟩,⟨(R u49 Z2525 49),(R Z6857 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3806,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1186,Z4964,Z1186,Z1186⟩,⟨(R u109 Z1917 109),Z6132,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2831,(R Z7391 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z446 65),Z4075,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1360,Z5443,Z1360,Z1360⟩,⟨Z2171,Z6480,Z2171,Z2171⟩,⟨Z3038,Z7700,Z3038,Z3038⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4516,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1489 93),Z5570,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),(R (R Z6730 u64 64) u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3314 u120 120),Z7810,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u84 (R Z1036 u68 68) 84),(R Z4812 u8 8),(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5742,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),Z6951,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3581⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3861,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1228 84),Z4985,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u39 Z1987 39),Z6244,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2859 56),Z7544,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u78 Z498 78),Z4322,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1406,Z5471,Z1406,Z1406⟩,⟨Z2203,Z6536,Z2203,Z2203⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7729 u64 64),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4582,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5608 u102 102),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z6778 u64 64) u68 68),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3355,(R Z7839 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4832 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1770 39),Z5782,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2605 113),Z7163,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3671,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1101,(R Z4839 u8 8),Z1101,Z1101⟩,⟨Z1800,(R Z5801 u102 102),Z1800,Z1800⟩,⟨(R u113 Z2616 113),(R Z7181 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,Z4997,Z1235,Z1235⟩,⟨(R (R u39 Z1999 39) u47 47),Z6256,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7587 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z509,(R Z4335 u102 102),Z509,Z509⟩,⟨Z1411,(R Z5479 u102 102),Z1411,Z1411⟩,⟨(R Z2214 u47 47),Z6552,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7736,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4595 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5620 u102 102),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6818 u68 68),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3403,(R Z7848 u64 64),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1132,(R Z4862 u8 8),Z1132,Z1132⟩,⟨Z1826,(R Z5964 u68 68),Z1826,Z1826⟩,⟨(R u113 Z2714 113),Z7332,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,(R Z3991 u8 8),Z300,Z300⟩,⟨Z1309,(R Z5022 u102 102),Z1309,Z1309⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z6384,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z2975 124),(R Z7645 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4415,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1445,Z5520,Z1445,Z1445⟩,⟨Z2247,Z6616,Z2247,Z2247⟩,⟨Z3206,(R Z7765 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z927,Z4702,Z927,Z927⟩,⟨(R u93 Z1583 93),Z5671,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),(R Z6842 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1165,(R Z4896 u8 8),Z1165,Z1165⟩,⟨Z1856,(R (R Z6028 u64 64) u68 68),Z1856,Z1856⟩,⟨(R (R Z2786 u102 102) u120 120),Z7372,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z395,(R Z4031 u8 8),Z395,Z395⟩,⟨Z1347,(R Z5422 u102 102),Z1347,Z1347⟩,⟨Z2150,(R Z6448 u64 64),Z2150,Z2150⟩,⟨(R Z3021 u60 60),(R (R Z7672 u64 64) u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z577 16),Z4474,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1469 29),Z5544,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),Z6680,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,(R Z7793 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z988,(R Z4749 u8 8),Z988,Z988⟩,⟨(R Z1653 u80 80),(R Z5718 u102 102),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2531 49),(R (R Z6865 u68 68) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1196,Z4969,Z1196,Z1196⟩,⟨Z1937,(R Z6168 u64 64),Z1937,Z1937⟩,⟨(R (R Z2838 u103 103) u120 120),Z7514,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z480 u14 14),Z4095,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1370,Z5454,Z1370,Z1370⟩,⟨(R Z2184 u108 108),Z6496,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3080 124),Z7707,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u78 Z717 78),Z4533,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u93 Z1497 93),Z5579,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),(R (R Z6757 u68 68) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3324,(R Z7819 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u84 (R Z1041 u68 68) 84),(R (R Z4817 u8 8) u102 102),(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨Z1729,(R Z5755 u102 102),Z1729,Z1729⟩,⟨(R u49 Z2578 49),(R Z7030 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1108,(R Z4844 u8 8),Z1108,Z1108⟩,⟨(R Z1813 u103 103),(R Z5810 u102 102),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7237 u64 64),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z247,Z3879,Z247,Z247⟩,⟨(R u84 Z1244 84),(R Z5003 u102 102),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u39 Z2031 39),Z6276,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2916,(R Z7611 u64 64),Z2916,Z2916⟩⟩,⟨⟨Z522,Z4352,Z522,Z522⟩,⟨Z1416,Z5493,Z1416,Z1416⟩,⟨Z2232,(R Z6568 u64 64),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7742,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4614 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),Z5637,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),(R (R Z6822 u68 68) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3427⟩⟩,⟨⟨⟨Z35,Z3725,Z35,Z35⟩,⟨Z1139,(R (R Z4869 u8 8) u102 102),Z1139,Z1139⟩,⟨Z1830,(R Z5984 u68 68),Z1830,Z1830⟩,⟨Z2734,Z7340,Z2734,Z2734⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z4002 u8 8),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1321,(R Z5028 u102 102),Z1321,Z1321⟩,⟨(R u45 Z2084 45),(R Z6400 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2984 124),(R Z7651 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z565,Z4422,Z565,Z565⟩,⟨(R u124 Z1449 124),Z5526,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2255,(R Z6636 u108 108),Z2255,Z2255⟩,⟨Z3211,Z7771,Z3211,Z3211⟩⟩,⟨⟨Z954,Z4730,Z954,Z954⟩,⟨(R Z1604 u79 79),Z5691,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2516 113),(R Z6848 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1172,Z4953,Z1172,Z1172⟩,⟨(R (R Z1870 u68 68) u108 108),Z6084,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7378 u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),(R Z4046 u8 8),(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1351,Z5432,Z1351,Z1351⟩,⟨Z2157,Z6460,Z2157,Z2157⟩,⟨(R u124 Z3029 124),Z7678,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z581,Z4494,Z581,Z581⟩,⟨(R u29 Z1477 29),(R Z5552 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R Z6688 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3296 124),(R Z7799 u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4802 u8 8),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1657 u80 80),(R Z5724 u102 102),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2551 113),(R (R Z6873 u64 64) u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1200,Z4974,Z1200,Z1200⟩,⟨Z1947,Z6196,Z1947,Z1947⟩,⟨(R u56 Z2844 56),Z7531,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u78 Z486 78),Z4103,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1381,Z5459,Z1381,Z1381⟩,⟨Z2189,Z6515,Z2189,Z2189⟩,⟨(R u124 Z3087 124),(R Z7714 u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4547,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1502 29),Z5593,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6767 u68 68),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3333,(R Z7825 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4824 u8 8),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1753,Z5768,Z1753,Z1753⟩,⟨(R u49 Z2588 49),Z7124,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1117,(R (R Z4850 u8 8) u102 102),Z1117,Z1117⟩,⟨Z1818,Z5842,Z1818,Z1818⟩,⟨(R u124 Z2668 124),(R Z7272 u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u78 Z275 78),Z3883,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u29 Z1266 29),Z5010,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6292 u64 64),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u113 Z2933 113),Z7633,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z536,Z4370,Z536,Z536⟩,⟨(R (R Z1437 u20 20) u60 60),Z5501,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2237 u108 108),Z6584,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3158,(R Z7749 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R Z904 u20 20),Z4651,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1564 29),Z5653,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2497 49),(R Z6831 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1144,(R (R Z4875 u8 8) u102 102),Z1144,Z1144⟩,⟨Z1834,(R Z6000 u68 68),Z1834,Z1834⟩,⟨Z2754,Z7345,Z2754,Z2754⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4011 u8 8),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1328,Z5042,Z1328,Z1328⟩,⟨(R u109 Z2121 109),Z6416,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2988 124),(R Z7659 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z569,(R Z4435 u102 102),Z569,Z569⟩,⟨(R u84 Z1453 84),Z5532,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2268 u60 60),(R (R Z6651 u64 64) u108 108),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3237 u47 47),(R Z7778 u108 108),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u84 Z967 84),(R Z4738 u8 8),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u16 Z1623 16),Z5701,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2522,(R Z6852 u68 68),Z2522,Z2522⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3797,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,Z4959,Z1181,Z1181⟩,⟨(R u45 Z1880 45),Z6104,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u39 Z2803 39),Z7388,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u65 Z434 65),Z4066,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,Z5438,Z1356,Z1356⟩,⟨Z2161,Z6475,Z2161,Z2161⟩,⟨(R u124 Z3033 124),Z7682,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z585,Z4510,Z585,Z585⟩,⟨(R u93 Z1485 93),(R Z5558 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,Z6704,Z2329,Z2329⟩,⟨(R u124 Z3303 124),(R Z7807 u64 64),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u84 Z1028 84),(R Z4807 u8 8),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5737,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z6877 u64 64) u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3574⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3855,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u56 Z1210 56),Z4981,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u39 Z1981 39),Z6220,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u56 Z2852 56),Z7541,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u78 Z492 78),Z4119,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1395,Z5466,Z1395,Z1395⟩,⟨Z2197,Z6528,Z2197,Z2197⟩,⟨(R u124 Z3096 124),Z7723,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4568,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 Z1509 29),Z5601,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z6772 u68 68) u108 108),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3351,Z7833,Z3351,Z3351⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4828 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1762,Z5777,Z1762,Z1762⟩,⟨(R u113 Z2602 113),Z7148,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1122,(R Z4857 u8 8),Z1122,Z1122⟩,⟨Z1822,Z5862,Z1822,Z1822⟩,⟨(R u49 Z2682 49),Z7312,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z285,Z3967,Z285,Z285⟩,⟨(R u93 Z1292 93),Z5015,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2047 56),Z6364,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2952,Z7641,Z2952,Z2952⟩⟩,⟨⟨Z547,Z4384,Z547,Z547⟩,⟨(R u84 Z1441 84),Z5511,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2241,(R Z6600 u64 64),Z2241,Z2241⟩,⟨(R Z3182 u64 64),Z7755,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u84 Z921 84),Z4675,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1568 29),Z5661,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),(R (R Z6838 u64 64) u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,(R Z4888 u8 8),Z1148,Z1148⟩,⟨Z1838,(R Z6016 u68 68),Z1838,Z1838⟩,⟨(R Z2782 u120 120),(R Z7352 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4023 u8 8),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1333,Z5050,Z1333,Z1333⟩,⟨Z2138,Z6432,Z2138,Z2138⟩,⟨Z3012,Z7663,Z3012,Z3012⟩⟩,⟨⟨Z573,Z4462,Z573,Z573⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5537,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6664,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3258,(R Z7786 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4742 u8 8) u102 102),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1643,Z5711,Z1643,Z1643⟩,⟨(R u49 Z2526 49),(R Z6858 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1187,Z4965,Z1187,Z1187⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z6144 u108 108),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7397 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4078,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1362,Z5444,Z1362,Z1362⟩,⟨Z2179,Z6484,Z2179,Z2179⟩,⟨Z3042,Z7701,Z3042,Z3042⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4518 u102 102),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),Z5571,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),(R Z6743 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,(R Z7811 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u84 Z1037 84),(R Z4813 u8 8),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5745,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2574,Z6988,Z2574,Z2574⟩,Z3582⟩⟩,⟨⟨⟨Z194,Z3866,Z194,Z194⟩,⟨Z1229,Z4986,Z1229,Z1229⟩,⟨(R u39 Z1989 39),Z6247,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7545 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z500,Z4323,Z500,Z500⟩,⟨Z1407,Z5472,Z1407,Z1407⟩,⟨Z2209,Z6539,Z2209,Z2209⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7731 u64 64),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4583,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u93 Z1530 93),Z5611,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2469,(R Z6798 u68 68),Z2469,Z2469⟩,⟨Z3357,Z7844,Z3357,Z3357⟩⟩,⟨⟨Z1091,(R Z4833 u8 8),Z1091,Z1091⟩,⟨(R u39 Z1782 39),Z5788,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2612 113),Z7165,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3672,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1105,(R (R Z4840 u8 8) u102 102),Z1105,Z1105⟩,⟨Z1801,(R Z5805 u102 102),Z1801,Z1801⟩,⟨(R u113 Z2617 113),Z7183,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3876,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1238 84),Z5000,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6260,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u49 Z2895 49),(R Z7596 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,Z4342,Z512,Z512⟩,⟨Z1412,(R Z5480 u102 102),Z1412,Z1412⟩,⟨(R Z2215 u47 47),Z6556,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7737,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4599 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5623 u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2485 u80 80),(R Z6819 u68 68),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3410⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1133,(R Z4863 u8 8),Z1133,Z1133⟩,⟨Z1827,(R Z5968 u68 68),Z1827,Z1827⟩,⟨(R u113 Z2719 113),(R Z7336 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u15 Z314 15),(R Z3994 u8 8),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1311,(R Z5023 u102 102),Z1311,Z1311⟩,⟨(R (R Z2081 u103 103) u120 120),Z6388,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z2976 124),Z7646,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z562,Z4418,Z562,Z562⟩,⟨(R u124 Z1446 124),Z5521,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2249,Z6620,Z2249,Z2249⟩,⟨Z3207,(R Z7767 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z928,Z4703,Z928,Z928⟩,⟨(R u93 Z1590 93),(R Z5675 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),(R Z6843 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,(R Z4897 u8 8),Z1167,Z1167⟩,⟨(R (R Z1866 u68 68) u108 108),Z6036,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2787,Z7373,Z2787,Z2787⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R Z4042 u8 8),(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1348,Z5424,Z1348,Z1348⟩,⟨Z2151,Z6451,Z2151,Z2151⟩,⟨(R Z3023 u60 60),Z7673,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z578 16),Z4476,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1470 29),Z5546,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),Z6683,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3291 124),(R Z7795 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4750 u8 8),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1654,(R Z5719 u102 102),Z1654,Z1654⟩,⟨(R u49 Z2532 49),(R (R (R Z6868 u64 64) u68 68) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3837,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1197,(R Z4970 u102 102),Z1197,Z1197⟩,⟨Z1943,Z6184,Z1943,Z1943⟩,⟨(R Z2839 u103 103),(R Z7521 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z482 u14 14),Z4099,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1374,(R Z5455 u102 102),Z1374,Z1374⟩,⟨(R Z2185 u108 108),Z6500,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3082 124),Z7708,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4534,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5580,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6758 u68 68),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3325,(R (R Z7822 u64 64) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z1042,(R Z4819 u8 8),Z1042,Z1042⟩,⟨Z1730,(R Z5756 u102 102),Z1730,Z1730⟩,⟨(R u49 Z2579 49),Z7087,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3679,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1112,(R Z4847 u8 8),Z1112,Z1112⟩,⟨(R Z1814 u103 103),(R Z5816 u102 102),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 Z2662 124),(R Z7241 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z257,Z3880,Z257,Z257⟩,⟨(R Z1251 u120 120),Z5005,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u39 Z2032 39),Z6280,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2921 113),(R (R Z7617 u64 64) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4362,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1419,Z5494,Z1419,Z1419⟩,⟨Z2233,Z6572,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7743,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z883,(R Z4615 u102 102),Z883,Z883⟩,⟨(R u29 Z1555 29),Z5645,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),(R Z6823 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,(R (R Z4870 u8 8) u102 102),Z1140,Z1140⟩,⟨Z1831,(R Z5988 u68 68),Z1831,Z1831⟩,⟨(R u56 Z2748 56),Z7341,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z329,(R Z4006 u8 8),Z329,Z329⟩,⟨Z1322,Z5037,Z1322,Z1322⟩,⟨(R u45 Z2095 45),Z6404,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z2985 124),(R Z7653 u108 108),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4426,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u84 Z1450 84),Z5527,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2257,(R Z6640 u108 108),Z2257,Z2257⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7775 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z957 u20 20),Z4731,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1606,Z5693,Z1606,Z1606⟩,⟨(R u113 Z2517 113),(R (R Z6849 u68 68) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3506⟩⟩,⟨⟨⟨Z88,Z3773,Z88,Z88⟩,⟨Z1175,Z4955,Z1175,Z1175⟩,⟨Z1871,Z6088,Z1871,Z1871⟩,⟨(R u56 Z2796 56),(R Z7379 u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z406,(R Z4047 u8 8),Z406,Z406⟩,⟨Z1353,Z5433,Z1353,Z1353⟩,⟨Z2158,Z6464,Z2158,Z2158⟩,⟨(R u124 Z3030 124),Z7679,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z582 16),Z4495,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1481 29),(R Z5553 u102 102),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2323 109),Z6692,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3297 124),(R (R Z7802 u64 64) u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4803 u8 8),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1658 u80 80),Z5732,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2552 113),(R Z6874 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3850,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1201,Z4977,Z1201,Z1201⟩,⟨Z1948,Z6204,Z1948,Z1948⟩,⟨(R u56 Z2846 56),(R Z7538 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z488,Z4114,Z488,Z488⟩,⟨Z1383,Z5462,Z1383,Z1383⟩,⟨Z2191,Z6516,Z2191,Z2191⟩,⟨(R u124 Z3089 124),(R (R Z7717 u64 64) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4550,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1504 29),Z5597,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),(R Z6768 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3335,(R (R Z7826 u64 64) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z1065,(R Z4825 u8 8),Z1065,Z1065⟩,⟨(R Z1759 u102 102),Z5769,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2589 49),(R Z7127 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1118,(R Z4852 u8 8),Z1118,Z1118⟩,⟨Z1819,Z5845,Z1819,Z1819⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z7277 u64 64) u108 108),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z276,Z3884,Z276,Z276⟩,⟨(R u93 Z1281 93),Z5011,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,Z6352,Z2041,Z2041⟩,⟨(R u113 Z2939 113),Z7634,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z541,Z4374,Z541,Z541⟩,⟨(R (R Z1438 u20 20) u60 60),Z5502,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2238 u108 108),Z6588,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3179 u64 64),(R Z7750 u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z906 u20 20),Z4655,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5654 u102 102),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2499 49),(R (R Z6832 u68 68) u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1145,(R Z4883 u8 8),Z1145,Z1145⟩,⟨Z1835,(R (R Z6004 u68 68) u108 108),Z1835,Z1835⟩,⟨Z2769,(R Z7346 u108 108),Z2769,Z2769⟩⟩,⟨⟨(R Z349 u103 103),(R Z4012 u8 8),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1329,Z5045,Z1329,Z1329⟩,⟨(R u109 Z2122 109),Z6420,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2990,(R Z7660 u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z570 16),Z4443,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5533 u102 102),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2298 45),(R (R Z6652 u64 64) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3242,(R (R Z7781 u64 64) u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u84 Z968 84),(R Z4739 u8 8),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1628 u64 64),Z5707,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z6855 u64 64) u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1183,Z4960,Z1183,Z1183⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6116,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u39 Z2807 39),Z7389,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z440 65),Z4070,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,Z5441,Z1357,Z1357⟩,⟨Z2162,Z6476,Z2162,Z2162⟩,⟨(R u124 Z3034 124),(R Z7684 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z594,Z4514,Z594,Z594⟩,⟨(R u93 Z1486 93),Z5566,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),(R Z6708 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3306,Z7808,Z3306,Z3306⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4808 u8 8),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5738,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z6882 u64 64) u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3575⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3856,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u56 Z1216 56),(R Z4982 u102 102),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u39 Z1983 39),Z6228,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2853 56),Z7542,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u78 Z496 78),Z4314,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1396,Z5467,Z1396,Z1396⟩,⟨Z2198,(R Z6532 u64 64),Z2198,Z2198⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7725,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4570,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 Z1527 93),Z5603,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,(R Z6774 u68 68),Z2435,Z2435⟩,⟨Z3352,Z7835,Z3352,Z3352⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4829 u8 8) u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1763 u102 102),Z5778,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2603 113),(R Z7152 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1127,(R Z4858 u8 8),Z1127,Z1127⟩,⟨Z1823,Z5868,Z1823,Z1823⟩,⟨Z2705,Z7315,Z2705,Z2705⟩⟩,⟨⟨(R u78 Z287 78),(R Z3974 u8 8),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u93 Z1293 93),Z5016,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2074,Z6368,Z2074,Z2074⟩,⟨Z2965,(R Z7642 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z548,Z4402,Z548,Z548⟩,⟨Z1442,(R Z5512 u102 102),Z1442,Z1442⟩,⟨Z2243,(R Z6604 u108 108),Z2243,Z2243⟩,⟨Z3183,(R Z7758 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u84 Z922 84),Z4686,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5662,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2508 113),(R Z6839 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1154,(R Z4889 u8 8),Z1154,Z1154⟩,⟨Z1845,(R Z6020 u68 68),Z1845,Z1845⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7361 u64 64),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z382,(R Z4025 u8 8),Z382,Z382⟩,⟨Z1341,Z5056,Z1341,Z1341⟩,⟨Z2144,Z6436,Z2144,Z2144⟩,⟨Z3018,(R Z7667 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z574,Z4466,Z574,Z574⟩,⟨(R u124 Z1458 124),Z5540,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2313 109),Z6668,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3259,Z7787,Z3259,Z3259⟩⟩,⟨⟨Z979,(R Z4744 u8 8),Z979,Z979⟩,⟨Z1645,Z5712,Z1645,Z1645⟩,⟨(R u49 Z2528 49),(R (R Z6862 u64 64) u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3826,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1191,Z4966,Z1191,Z1191⟩,⟨Z1930,Z6148,Z1930,Z1930⟩,⟨(R Z2835 u120 120),Z7493,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z455 u77 77),Z4079,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1365,(R Z5445 u102 102),Z1365,Z1365⟩,⟨Z2180,Z6488,Z2180,Z2180⟩,⟨Z3044,(R Z7704 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4519 u102 102),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u93 Z1492 93),Z5572,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),(R (R Z6747 u64 64) u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3318,(R Z7814 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u84 (R Z1038 u68 68) 84),(R Z4814 u8 8),(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5746,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,(R Z6991 u64 64),Z2575,Z2575⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3868,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1230,Z4990,Z1230,Z1230⟩,⟨(R u39 Z1990 39),Z6248,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7551 u64 64) u108 108),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u78 Z502 78),Z4326,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1408,(R Z5474 u102 102),Z1408,Z1408⟩,⟨(R Z2210 u47 47),Z6540,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7733,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z830,Z4586,Z830,Z830⟩,⟨(R u93 Z1531 93),Z5612,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2475,(R (R Z6805 u64 64) u68 68),Z2475,Z2475⟩,⟨Z3359,(R Z7845 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z1095,(R Z4836 u8 8),Z1095,Z1095⟩,⟨(R u39 Z1783 39),(R Z5796 u102 102),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2613 113),(R Z7166 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32536 ok32536)
