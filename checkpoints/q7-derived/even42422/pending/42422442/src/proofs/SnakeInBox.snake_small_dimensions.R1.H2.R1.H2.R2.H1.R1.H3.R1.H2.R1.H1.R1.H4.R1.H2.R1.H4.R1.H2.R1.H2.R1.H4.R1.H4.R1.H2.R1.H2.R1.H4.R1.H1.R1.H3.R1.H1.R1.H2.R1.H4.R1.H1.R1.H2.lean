import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s34795 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178761) (lf 90117) (lf 90117)) (node (lf 8560118009301034123428) (lf 1135019267223158860) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147913) (lf 9371846809433940754486) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487591464) (lf 828744804203675660) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 22541129293829) (lf 3162439) (lf 22541129293829) (lf 22541129293829)) (node (lf 8781505959783715651726) (lf 810743593928343568) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388905489) (lf 1144052852273938528) (lf 44535388905489) (lf 44535388905489)) (node (lf 8855504637150434525356) (lf 1107986674543935526) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 9150485872852442087464) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288983) (lf 1130537656955863062) (lf 6510288983) (lf 6510288983)) (node (lf 68727597867123) (lf 7969930296323065118788) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 99517145063557) (lf 94568939520044) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 810743596881182766) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1130533264412213352) (lf 1990887) (lf 1990887)) (lf 66528440393817))) (node (node (node (lf 1335443) (lf 3162391) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 131948912312355) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262142083443753096) (lf 9298276005921082507318) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835670185) (lf 936845489046421518) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 2885804043) (lf 3473749) (lf 2885804043) (lf 2885804043)) (node (lf 7717969971) (lf 918834384642424848) (lf 7717969971) (lf 7717969971)) (node (lf 712787) (lf 1130517864806744072) (lf 712787) (lf 712787)) (node (lf 16175194343) (lf 891820490170613828) (lf 16175194343) (lf 16175194343))) (node (node (lf 5838659591) (lf 131954482479139) (lf 5838659591) (lf 5838659591)) (node (lf 136351858475188) (lf 9372026945722454507560) (lf 136351858475188) (lf 136351858475188)) (node (lf 136354006221000) (lf 16845832368) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104933028069) (lf 127557308317776) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 56628540203047) (lf 963865983540813870) (lf 56628540203047) (lf 56628540203047)) (node (lf 918844288368394372) (lf 9371864819434403758126) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693637) (lf 76974940848136) (lf 7315693637) (lf 7315693637)) (lf 1121531563521933528))) (node (node (node (lf 10000375941) (lf 3309863) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 1117024657037197347) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827885064449117683724) (lf 9372026963314640552008) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930667) (lf 129752305074196) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11610988683) (lf 3162467) (lf 11610988683) (lf 11610988683)) (node (lf 101716973740197) (lf 1117004865827602448) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262308438036) (lf 1130512367516958732) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 62129856913489) (lf 15839133804) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 153937533648916) (lf 13087014928) (lf 153937533648916) (lf 153937533648916)) (node (lf 1564851) (lf 7527091331768779194412) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 138004548485228) (lf 2056403) (lf 2056403)) (lf 69827109511223)) (node (node (lf 8486322024707362447522) (lf 107214464090164) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127008023044231) (lf 819754094670823476) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449944167) (lf 936845488643768328) (lf 7449944167) (lf 7449944167)) (lf 14020088513050675216444))) (node (node (node (lf 4764917767) (lf 3359031) (lf 4764917767) (lf 4764917767)) (node (lf 11142328842320922066958) (lf 810740295393411088) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16040730827) (lf 9372081008709192351820) (lf 16040730827) (lf 16040730827)) (node (lf 132507057873069) (lf 792724804888477732) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745222791) (lf 3342703) (lf 11745222791) (lf 11745222791)) (node (lf 30239992635415) (lf 1144050653250650128) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 138000521658388) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919587504) (lf 1062963873617641552) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 352291) (lf 900827139132686376) (lf 352291) (lf 352291)) (node (lf 1040447) (lf 963864884700430380) (lf 1040447) (lf 1040447)) (node (lf 12986944728738600517712) (lf 1130533262130511942) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 136905775440055)) (node (node (lf 101716705222823) (lf 109962102308936) (lf 101716705222823) (lf 101716705222823)) (node (lf 57730333745221) (lf 9371909858729212428340) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 107761266884616) (lf 16040911015) (lf 16040911015)) (lf 140204310388927)))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 1106053) (lf 1106053)) (node (lf 8560118009301034107016) (lf 1144026468625399884) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668906181) (lf 9298077847537477845046) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404841) (lf 91268860657676) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 4899282953) (lf 3293511) (lf 4899282953) (lf 4899282953)) (node (lf 132503030849709) (lf 963865983540641808) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192777) (lf 2056219) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 127554489745446) (lf 1957999) (lf 1957999))) (node (node (lf 945853788350218387) (lf 3441021) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135801968320663) (lf 8855355982071061905448) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 16845668388) (lf 6510288969) (lf 6510288969)) (node (lf 8389599349) (lf 9076770969544670511172) (lf 8389599349) (lf 8389599349))) (node (node (lf 125905692565637) (lf 1080971124496269356) (lf 125905692565637) (lf 125905692565637)) (node (lf 1614019) (lf 9371756733043346669614) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 16846225512) (lf 1925315) (lf 1925315)) (lf 1693419988264484952))) (node (node (node (lf 872488965) (lf 3490073) (lf 872488965) (lf 872488965)) (node (lf 59926403964941) (lf 136347495694371) (lf 59926403964941) (lf 59926403964941)) (node (lf 1925323) (lf 9150503904843137646664) (lf 1925323) (lf 1925323)) (node (lf 9150634525732254580904) (lf 12349194254) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624270987) (lf 3490135) (lf 13624270987) (lf 13624270987)) (node (lf 16308936883) (lf 1135007169977434128) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771729391762) (lf 1130533257969762312) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175194287) (lf 1044943977013116998) (lf 16175194287) (lf 16175194287))) (node (node (lf 14429642899) (lf 107214061027344) (lf 14429642899) (lf 14429642899)) (node (lf 516157) (lf 783720899605282860) (lf 516157) (lf 516157)) (node (lf 761939) (lf 138003206242392) (lf 761939) (lf 761939)) (node (lf 1135043461982863588) (lf 134154915053656) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 88859811120685952352403462) (lf 107214061436974) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 9371909855430677545006) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 792714907404632072) (lf 15906709733) (lf 15906709733)) (lf 1121531562716496056))) (node (node (node (lf 13221666949) (lf 3440941) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 1135039058432458864) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 8855401037858544992332) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722662989) (lf 101166882144278) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 112711552835717) (lf 3309923) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322573477) (lf 1080981565829988368) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 1130533258238197772) (lf 48934106488855) (lf 48934106488855)) (node (lf 1657386792662138960) (lf 891820490707484740) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 221203) (lf 136347495456784) (lf 221203) (lf 221203)) (node (lf 2056371) (lf 9297978762848117375020) (lf 2056371) (lf 2056371)) (node (lf 794717) (lf 2056376) (lf 794717) (lf 794717)) (lf 69826975162455)) (node (node (lf 1384489) (lf 100062001020963) (lf 1384489) (lf 1384489)) (node (lf 48933166964805) (lf 7896107282434980642868) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 882806691161735176) (lf 7986864231) (lf 7986864231)) (lf 139105000128748))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 97318524510351) (lf 1134999473395925008) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040730767) (lf 1144031961552781398) (lf 16040730767) (lf 16040730767)) (node (lf 139104396091621) (lf 11812503588) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44531361898509) (lf 3482023) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437512784544503578662) (lf 6715398561528040243240) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804116066455) (lf 1130522263658627092) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085497268139327664) (lf 14497022040) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1400995) (lf 92369916264488) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 1080958476085887020) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401323098192) (lf 16845946950) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 140204310323415)) (node (node (lf 128105521160359) (lf 1117002669690388552) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852041) (lf 1144013269855109172) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870068535266164902) (lf 108860778528776) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 140204511707326)))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 1597573) (lf 1597573)) (node (lf 7181017131) (lf 1080981565829988419) (lf 7181017131) (lf 7181017131)) (node (lf 119311039013001) (lf 9150548930943806783542) (lf 119311039013001) (lf 119311039013001)) (node (lf 136905372803301) (lf 936849886958714892) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 92368171745412) (lf 3457357) (lf 92368171745412) (lf 92368171745412)) (node (lf 131953275027628) (lf 1135002771930857488) (lf 131953275027628) (lf 131953275027628)) (node (lf 12396716473473078755400) (lf 1130485978969063432) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826438324271) (lf 114361558761552) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 434197) (lf 3359103) (lf 434197) (lf 434197)) (node (lf 9076626847213796245654) (lf 963862685677174824) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 991321) (lf 1130512369261789222) (lf 991321) (lf 991321)) (node (lf 8389566565) (lf 130855037943876) (lf 8389566565) (lf 8389566565))) (node (node (lf 8412490009117514285188) (lf 1144008874291871788) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 8855256906177794457646) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 1130537662861443182) (lf 1597603) (lf 1597603)) (lf 136905775554745))) (node (node (node (lf 4630618117) (lf 3227941) (lf 4630618117) (lf 4630618117)) (node (lf 11068532857727317475340) (lf 138546787385379) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388921925) (lf 8855401035659521736776) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960235) (lf 792716007721582612) (lf 16040960235) (lf 16040960235))) (node (node (lf 42332338626571) (lf 3318163) (lf 42332338626571) (lf 42332338626571)) (node (lf 1482805) (lf 109957605818384) (lf 1482805) (lf 1482805)) (node (lf 7852466245) (lf 9127026696) (lf 7852466245) (lf 7852466245)) (node (lf 17114718439) (lf 1062963873080770640) (lf 17114718439) (lf 17114718439))) (node (node (lf 14429905047) (lf 109964249595920) (lf 14429905047) (lf 14429905047)) (node (lf 1007677) (lf 6715425585324827770924) (lf 1007677) (lf 1007677)) (node (lf 778315) (lf 138005085290612) (lf 778315) (lf 778315)) (lf 1135041812513980596)) (node (node (lf 100616656707719) (lf 1135002771931029550) (lf 100616656707719) (lf 100616656707719)) (node (lf 98531217821732469624815622) (lf 1144009971320225838) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 792723703497785352) (lf 16443613413) (lf 16443613413)) (lf 1040507))) (node (node (node (lf 1006706695) (lf 3359023) (lf 1006706695) (lf 1006706695)) (node (lf 1062944631225090188) (lf 1144046259834699888) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 1117004865827766348) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792429645) (lf 11812388886) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 25839664226315) (lf 3309929) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702591025301) (lf 131948912312336) (lf 134702591025301) (lf 134702591025301)) (node (lf 103366625961301253300994070) (lf 1130511268139532302) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192107185) (lf 13154844740) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14765162636) (lf 138551552344080) (lf 14765162636) (lf 14765162636)) (node (lf 499757) (lf 9298059827641410191404) (lf 499757) (lf 499757)) (node (lf 1024093) (lf 1130522266879852612) (lf 1024093) (lf 1024093)) (lf 113039213249465437307715638)) (node (node (lf 57727112224777) (lf 1080963977066709046) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874311) (lf 9298059832039456702516) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 1044936277747367944) (lf 7986798631) (lf 7986798631)) (lf 2089087))) (node (node (node (lf 13355835527) (lf 3473729) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221927) (lf 900814488306286608) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040648847) (lf 9298276023513268551766) (lf 16040648847) (lf 16040648847)) (node (lf 139104396091565) (lf 114360215797796) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10035389073414974177288) (lf 3252619) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101717107957927) (lf 810740298346299432) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108004270018969750) (lf 1130537656821645332) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16577896691) (lf 1108016362565845102) (lf 16577896691) (lf 16577896691))) (node (node (lf 88253503491431971867082756) (lf 1116985074618228776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 9298239971626505338924) (lf 17114325167) (lf 17114325167)) (node (lf 942183) (lf 1130538760359821392) (lf 942183) (lf 942183)) (lf 9372063017957968363734)) (node (node (lf 101716168319113) (lf 963882476215304227) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125765) (lf 9298276004821570879540) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731139051561) (lf 8560262102494514708488) (lf 57731139051561) (lf 57731139051561)) (lf 3293443)))) (node (node (node (node (lf 1597575) (lf 3457297) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 1135024762163740739) (lf 11611234443) (lf 11611234443)) (node (lf 7969930299079227113608) (lf 1144014369366736950) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899561) (lf 114358605185036) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 109962438189190) (lf 3211601) (lf 109962438189190) (lf 109962438189190)) (node (lf 3691421747) (lf 1116991671687872528) (lf 3691421747) (lf 3691421747)) (node (lf 16174948553) (lf 882780298318929928) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735787) (lf 130854233178222) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237015) (lf 3506559) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 1116985074618466344) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120901705) (lf 1130537658029604902) (lf 8120901705) (lf 8120901705)) (node (lf 112434676557187077582389300) (lf 127556637229126) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 30239724216359) (lf 819750800632234030) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713432342661) (lf 7896125293534955274286) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 16846323828) (lf 7852597349) (lf 7852597349)) (lf 136905641238745))) (node (node (node (lf 9463472261) (lf 3162407) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 139646433230883) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 1117002666804510792) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 936849887495585812) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652990688889487364) (lf 3473761) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11363464594523139899412) (lf 1144024264971190288) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12544308438262711205956) (lf 138000521592844) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 9372026984762366017710) (lf 1062977067220303976) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5972877333) (lf 117653516083216) (lf 5972877333) (lf 5972877333)) (node (lf 1007679) (lf 8855247897879028072492) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 2056368) (lf 1810643) (lf 1810643)) (lf 66528440377431)) (node (node (lf 127005875364007) (lf 1144021519413788718) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 9298276001523035996206) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 91268592222216) (lf 16443547813) (lf 16443547813)) (lf 2056427))) (node (node (node (lf 1543626759) (lf 3424565) (lf 1543626759) (lf 1543626759)) (node (lf 61026049810471) (lf 1144050653250650179) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132620) (lf 9298239989218691383372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623630630956) (lf 114359276273686) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1215997189164187654) (lf 3162479) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1098979476296319124) (lf 1117024657037197328) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804250415315) (lf 1130538755930636302) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507057856689) (lf 1107994372333289542) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12751913102) (lf 774711505823563816) (lf 12751913102) (lf 12751913102)) (node (lf 8389107757) (lf 8855355984270085161004) (lf 8389107757) (lf 8389107757)) (node (lf 2072797) (lf 1130537660042870852) (lf 2072797) (lf 2072797)) (lf 140204444672231)) (node (node (lf 97318121824421) (lf 1135007169977540662) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259986953) (lf 9150503893848021368884) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 7674728314962298044424) (lf 15638257863) (lf 15638257863)) (lf 14093884496544902529086))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 1080958476085461008) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855843971214) (lf 1135039055815114848) (lf 130855843971214) (lf 130855843971214)) (node (lf 130307497500845) (lf 101166882275366) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 7527172394363048755240) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 1130511268676403222) (lf 5973401673) (lf 5973401673)) (node (lf 16577880243) (lf 7674737355146901635140) (lf 16577880243) (lf 16577880243))) (node (node (lf 88255274414894044026257412) (lf 819749701120606252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 21475344444) (lf 9372080991117006307372) (lf 21475344444) (lf 21475344444)) (node (lf 1990885) (lf 1130534362850115672) (lf 1990885) (lf 1990885)) (lf 9372063017957162926262)) (node (node (lf 128105521225897) (lf 112163273048140) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107132035271) (lf 7896107283534492270646) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820872) (lf 134149546344456) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 155653) (lf 155653)) (node (lf 8560081976655523119240) (lf 1135019269370642508) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119311039013061) (lf 918834385984782390) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751488355205353373736) (lf 792724803277864972) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 2751602697) (lf 3211591) (lf 2751602697) (lf 2751602697)) (node (lf 8781505959783715618958) (lf 819750793317302288) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 9298276037806919712880) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368015970476) (lf 12349390886) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12013723795) (lf 3375485) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 9298059825442386935848) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526426882121) (lf 10066550806) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121131123) (lf 8560226106682844512324) (lf 8121131123) (lf 8121131123))) (node (node (lf 125906229469349) (lf 94564442988588) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 8855247898978539700270) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 1130534363923857512) (lf 1892547) (lf 1892547)) (lf 66528440295513))) (node (node (node (lf 1597587) (lf 3277079) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 131952334995552) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 9372080996614564446262) (lf 1679563) (lf 1679563)) (node (lf 9150666052579048063176) (lf 11812323342) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9597722763) (lf 3490133) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 100062001020944) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839151123) (lf 972852292208517128) (lf 5839151123) (lf 5839151123)) (node (lf 132507192058031) (lf 936856486444400708) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838921751) (lf 92369915805712) (lf 5838921751) (lf 5838921751)) (node (lf 1116994424628740264) (lf 9372062974519473537064) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 136354006221000) (lf 138001864065092) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104933028021) (lf 129756331606096) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88859811120685952419553314) (lf 95663954444323) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412634141899923931268) (lf 963865984212058158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 792711608869699592) (lf 7315693605) (lf 7315693605)) (lf 1121531563521933496))) (node (node (node (lf 11074117765) (lf 3326247) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 1117024659922944112) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 9298276015816687157320) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478797) (lf 134150351650836) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13758472331) (lf 3195235) (lf 13758472331) (lf 13758472331)) (node (lf 101716973740181) (lf 1135019264605519888) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262711091220) (lf 1130517865075179532) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 62129722695761) (lf 15973351534) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1261056275651919880) (lf 131952334995472) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1564843) (lf 819749696624312364) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 138004682702958) (lf 2056395) (lf 2056395)) (lf 66528440148023)) (node (node (lf 8486285992611741450374) (lf 1144013272338382900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 8855256909476329340980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986815079) (lf 972874285662797832) (lf 7986815079) (lf 7986815079)) (lf 14020088513050138345532))) (node (node (node (lf 4765048839) (lf 3424567) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 963862685005709328) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027415695) (lf 1080981565830070358) (lf 14027415695) (lf 14027415695)) (node (lf 139104127639757) (lf 91270471270436) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171591) (lf 3375473) (lf 1171591) (lf 1171591)) (node (lf 65424633258023) (lf 1144052852273938448) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 138001058529300) (lf 135804116164807) (lf 135804116164807)) (node (lf 8892402629997261095088) (lf 1071971072872398928) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 417827) (lf 918826688060915747) (lf 417827) (lf 417827)) (node (lf 4228309039) (lf 8855401020266358947884) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 1130534361642156102) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 136905775308983)) (node (node (lf 97318121824393) (lf 109957605818435) (lf 97318121824393) (lf 97318121824393)) (node (lf 48933166948361) (lf 1080962874132398132) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 7674737322161552801800) (lf 16577781959) (lf 16577781959)) (lf 140204511772910)))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 117658683703382) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 9371864823832450269238) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835915977) (lf 101166882062348) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 79791760605864921497911300) (lf 3342663) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 132503030849705) (lf 95663954444304) (lf 132503030849705) (lf 132503030849705)) (node (lf 53331750363153) (lf 1130480481410842632) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856929839) (lf 134151559610406) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 9150503887250951602216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967257) (lf 138000521805862) (lf 8120967257) (lf 8120967257)) (node (lf 68727597867061) (lf 118760409858116) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 125906229436549) (lf 1116987276527599660) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630403) (lf 7379517380278345973806) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1130534364192292972) (lf 1925283) (lf 1925283)) (lf 1693419988130267224))) (node (node (node (lf 2483101701) (lf 3522841) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 136350381572192) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663115) (lf 9298077857433082495048) (lf 1663115) (lf 1663115)) (node (lf 9150666052579047833768) (lf 114358739402766) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 909820592747806859) (lf 3359067) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12282388627) (lf 1144014369366392848) (lf 12282388627) (lf 12282388627)) (node (lf 7852417093) (lf 1130534357481406472) (lf 7852417093) (lf 7852417093)) (node (lf 17114718443) (lf 13288996934) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782145171) (lf 98966985670672) (lf 118209782145171) (lf 118209782145171)) (node (lf 499763) (lf 9150368781461153497132) (lf 499763) (lf 499763)) (node (lf 761931) (lf 138004279984232) (lf 761931) (lf 761931)) (node (lf 9298276040563618513076) (lf 135254426697816) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 100617059377319) (lf 1080959579020197934) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736550504451858498) (lf 1080959575597514798) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443580645) (lf 81372987424776) (lf 16443580645) (lf 16443580645)) (lf 1121530463204868280))) (node (node (node (lf 13221798021) (lf 3457325) (lf 13221798021) (lf 13221798021)) (node (lf 792728653582860428) (lf 1135039055815114819) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724033677) (lf 9298122895628379537484) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930637) (lf 936845489583292438) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13758734477) (lf 3342691) (lf 13758734477) (lf 13758734477)) (node (lf 134702322573461) (lf 1117010363385823248) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 1130537656284774412) (lf 65426915254295) (lf 65426915254295)) (node (lf 1657386792527921232) (lf 936856486981271620) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1220749) (lf 136352529055760) (lf 1220749) (lf 1220749)) (node (lf 2056363) (lf 9371765739143089799212) (lf 2056363) (lf 2056363)) (node (lf 6510321741) (lf 891820483057057819) (lf 6510321741) (lf 6510321741)) (lf 69826975162423)) (node (node (lf 22542605918217) (lf 100066497658934) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 900818887963639860) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 891813890416492552) (lf 7449927751) (lf 7449927751)) (lf 139105000128732))) (node (node (node (lf 13355786375) (lf 3375425) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221931) (lf 783720896249823248) (lf 131403519221931) (lf 131403519221931)) (node (lf 16040681671) (lf 9150666042126304673878) (lf 16040681671) (lf 16040681671)) (node (lf 132507057823949) (lf 972878685588357156) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44531361898505) (lf 3277173) (lf 44531361898505) (lf 44531361898505)) (node (lf 11437512784544503578646) (lf 7379481348182792060968) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108004270019068102) (lf 1130531059751780372) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1990771) (lf 1108013064030961768) (lf 1990771) (lf 1990771))) (node (node (lf 1466531) (lf 107213658783784) (lf 1466531) (lf 1466531)) (node (lf 1564855) (lf 1116987273641721900) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 1130531063778312272) (lf 843877) (lf 843877)) (lf 140204310323383)) (node (node (lf 101716705222821) (lf 1135017070347386952) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729796874249) (lf 9150666023434607001652) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 7969930263337716285448) (lf 1908841) (lf 1908841)) (lf 1148555360443678910)))) (node (node (node (node (lf 1138823) (lf 3162383) (lf 1138823) (lf 1138823)) (node (lf 3154468875) (lf 1080981571400237142) (lf 3154468875) (lf 3154468875)) (node (lf 128107132035209) (lf 1080963973644025910) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388489) (lf 972878683977744396) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 109960357789828) (lf 3490125) (lf 109960357789828) (lf 109960357789828)) (node (lf 131953275027624) (lf 1144009971319816208) (lf 131953275027624) (lf 131953275027624)) (node (lf 12396716465226405969936) (lf 1130494775062216712) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 69826438291503) (lf 118759605272664) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12147925139) (lf 3383707) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 9150548923247225389096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 1130522264866586662) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329300533) (lf 8560226107782356140102) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 8412526037914533249156) (lf 1144008871808360492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5167980613) (lf 9297978763947629002798) (lf 5167980613) (lf 5167980613)) (node (lf 8929278100447367282850) (lf 1130538762373087342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 136905775456473))) (node (node (node (lf 2483200005) (lf 3260709) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856059404) (lf 138549404860512) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51132727140421) (lf 9150548940839411433544) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906726091) (lf 8560036929110215540756) (lf 15906726091) (lf 15906726091))) (node (node (lf 24740152582149) (lf 3375457) (lf 24740152582149) (lf 24740152582149)) (node (lf 64324987412517) (lf 1080973869248479248) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973254165) (lf 16845438984) (lf 5973254165) (lf 5973254165)) (node (lf 140203773452463) (lf 1071971072335528016) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782145159) (lf 112161125400592) (lf 118209782145159) (lf 118209782145159)) (node (lf 516147) (lf 7379508371979579588652) (lf 516147) (lf 516147)) (node (lf 778267) (lf 138005219508342) (lf 778267) (lf 778267)) (lf 1135043461982748852)) (node (node (lf 127005875314855) (lf 1135014320159031342) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430052551) (lf 9150666020136072118318) (lf 14430052551) (lf 14430052551)) (node (lf 15906676933) (lf 828752500516749320) (lf 15906676933) (lf 15906676933)) (lf 2072827))) (node (node (node (lf 1543577607) (lf 3457327) (lf 1543577607) (lf 1543577607)) (node (lf 1062946280693858444) (lf 1135043453861691459) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132676) (lf 1135019264605683788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792429613) (lf 936849887629803542) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 25839664226311) (lf 3342697) (lf 25839664226311) (lf 25839664226311)) (node (lf 134702322458773) (lf 136347495694352) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 1130531059349127182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074449) (lf 936857586492899398) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237135) (lf 139648916504592) (lf 1237135) (lf 1237135)) (node (lf 1024061) (lf 9371846803936382615596) (lf 1024061) (lf 1024061)) (node (lf 8389369933) (lf 1130531062973005892) (lf 8389369933) (lf 8389369933)) (lf 140204444672243)) (node (node (lf 1333088032240467976) (lf 1080963973643788342) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 44535120453641) (lf 9371846808334429126708) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 1107986672530669576) (lf 6912794663) (lf 6912794663)) (lf 69826975227999))) (node (node (node (lf 11208417415) (lf 3506497) (lf 11208417415) (lf 11208417415)) (node (lf 131404458762415) (lf 918828887084204048) (lf 131404458762415) (lf 131404458762415)) (node (lf 130855844004038) (lf 9372062999808240975958) (lf 130855844004038) (lf 130855844004038)) (node (lf 132507057627309) (lf 118758262374436) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1225023080250851340) (lf 3277175) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 101717107957911) (lf 7379517376979811090472) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108003719927611542) (lf 1130538756333289492) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443662547) (lf 15973417070) (lf 16443662547) (lf 16443662547))) (node (node (lf 88255274414894044227608610) (lf 1134999476013858856) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 2089151) (lf 9372026947921477763116) (lf 2089151) (lf 2089151)) (node (lf 106994141370981130044981282) (lf 16846028880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9372063017957968363702)) (node (node (lf 128105521160357) (lf 963882483530252364) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147973) (lf 9372062981116543303732) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 118756383326216) (lf 66528037642313) (lf 66528037642313)) (lf 3326211)))) (node (node (node (node (lf 1204363) (lf 3490065) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 1135024766928781398) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 9150666024534118629430) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803273) (lf 118756651761676) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 109962438189188) (lf 3244369) (lf 109962438189188) (lf 109962438189188)) (node (lf 3557187603) (lf 1135006070465789968) (lf 3557187603) (lf 3557187603)) (node (lf 132505178579145) (lf 1130511267736879112) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194347) (lf 134152768061556) (lf 16175194347) (lf 16175194347))) (node (node (lf 3691175955) (lf 3539327) (lf 3691175955) (lf 3691175955)) (node (lf 136901614297257) (lf 1134999473396383784) (lf 136901614297257) (lf 136901614297257)) (node (lf 136903762043081) (lf 16845684774) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104933028083) (lf 134153707094086) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 56628003282983) (lf 918829992434565166) (lf 56628003282983) (lf 56628003282983)) (node (lf 125907571875973) (lf 918829987938271278) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258181) (lf 16846340214) (lf 7047258181) (lf 7047258181)) (lf 136905641238713))) (node (node (node (lf 10000343173) (lf 3211559) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577771) (lf 139648916504672) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 1135017065582428232) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 12349243412) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11363716799950764785700) (lf 963882476215304208) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12544200349672228290580) (lf 101164465217548) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 1974385) (lf 1071984266475061352) (lf 1974385) (lf 1974385))) (node (node (lf 5972877321) (lf 117660831105040) (lf 5972877321) (lf 5972877321)) (node (lf 417835) (lf 9150395803058917769260) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 138001864130628) (lf 1810635) (lf 1810635)) (lf 66528440377399)) (node (node (lf 127005338427527) (lf 98962489376803) (lf 127005338427527) (lf 127005338427527)) (node (lf 118210990497927) (lf 9372062977818008420398) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 101166882029576) (lf 15369543845) (lf 15369543845)) (lf 2072701))) (node (node (node (lf 2617368583) (lf 3473717) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 1144052854756982908) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 9372026965513663807564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016382146554406048989228) (lf 118757322850326) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745222795) (lf 3211631) (lf 11745222795) (lf 11745222795)) (node (lf 1098977826827436180) (lf 1135039055815114768) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441748119) (lf 16845488142) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057660081) (lf 13289062470) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1335331) (lf 783718705078321192) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 9150503889449974857772) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 1130538759554515012) (lf 6510338135) (lf 6510338135)) (lf 140204444672215)) (node (node (lf 101716168335525) (lf 1144014371850010678) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933703852101) (lf 9371864822732938641460) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257831) (lf 7969876220142187741192) (lf 15638257831) (lf 15638257831)) (lf 14093884496544902398014))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 7010555477762724118670) (lf 1116987273641295888) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130855441318030) (lf 1144046255204073568) (lf 130855441318030) (lf 130855441318030)) (node (lf 139104127393965) (lf 1044931881714122790) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669479) (lf 7896107275837910876200) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901719) (lf 1130522263792844822) (lf 8120901719) (lf 8120901719)) (node (lf 16309182643) (lf 7969885260326791331908) (lf 16309182643) (lf 16309182643))) (node (node (lf 99517413531813) (lf 918828892922937388) (lf 99517413531813) (lf 99517413531813)) (node (lf 21475344444) (lf 6715425586424339398702) (lf 21475344444) (lf 21475344444)) (node (lf 1876163) (lf 1130537661385048152) (lf 1876163) (lf 1876163)) (lf 9372058511608756486326)) (node (node (lf 128104984289417) (lf 1080976071694614604) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614601) (lf 900819987475267638) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487820840) (lf 135249057988616) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3482023))))) (node (node (node (node (node (lf 286727) (lf 3293449) (lf 286727) (lf 286727)) (node (lf 8560118005452542083208) (lf 1144026466477916236) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035269) (lf 8855355989767643299894) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803303) (lf 828753600296828940) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 4899086345) (lf 3227975) (lf 4899086345) (lf 4899086345)) (node (lf 8781505959233624260750) (lf 900815587817930768) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 9372081028500401651824) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298226494919463764140) (lf 114360350015526) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161207443) (lf 3391869) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 9371846801737359360040) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401673) (lf 16845553686) (lf 5973401673) (lf 5973401673)) (node (lf 8389566579) (lf 114362363281476) (lf 8389566579) (lf 8389566579))) (node (node (lf 99517413499013) (lf 107213927219244) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 9150395804158429397038) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 1130537662458789992) (lf 1892515) (lf 1892515)) (lf 66528306077785))) (node (node (node (lf 7158066364012550996100) (lf 3408153) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 131948912312387) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 918844281589432392) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579048063144) (lf 936849887092932622) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476770955) (lf 3539285) (lf 11476770955) (lf 11476770955)) (node (lf 12282405043) (lf 1080963973643681808) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 1130522262853320712) (lf 16309215443) (lf 16309215443)) (node (lf 17114734831) (lf 1044942877501489220) (lf 17114734831) (lf 17114734831))) (node (node (lf 10256777044238822162438) (lf 94568939094032) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136351858475176) (lf 6641611587432091074604) (lf 136351858475176) (lf 136351858475176)) (node (lf 16644776136) (lf 138001998282822) (lf 16644776136) (lf 16644776136)) (node (lf 136905641205941) (lf 134154378182736) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88859811084653856798556166) (lf 95668451147822) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026930679425286276) (lf 8855401021365870575662) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564517) (lf 828740405888663560) (lf 7852564517) (lf 7852564517)) (lf 1121531563521802424))) (node (node (node (lf 13221601413) (lf 3457321) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 1117024657037197379) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 9372081006510169096264) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792478765) (lf 90170020102166) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11610988677) (lf 3228003) (lf 11610988677) (lf 11610988677)) (node (lf 134702591025331) (lf 1144026463994478608) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 1130522263121756172) (lf 1761367) (lf 1761367)) (node (lf 1657386792662171752) (lf 16376004724) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 153937533648904) (lf 131954482479120) (lf 153937533648904) (lf 153937533648904)) (node (lf 2056383) (lf 8855256905078282829868) (lf 2056383) (lf 2056383)) (node (lf 137453719142602) (lf 138005085356148) (lf 137453719142602) (lf 137453719142602)) (lf 69826975260759)) (node (node (lf 8486322021408760414342) (lf 1144013269854871604) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 9297978767246163886132) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 1044931879700856840) (lf 7047274567) (lf 7047274567)) (lf 114852565098911132447113276))) (node (node (node (lf 9597689991) (lf 3359035) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 92365419511824) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040730823) (lf 1117010363385905238) (lf 16040730823) (lf 16040730823)) (node (lf 139104127639725) (lf 101166882258980) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1433743) (lf 3408241) (lf 1433743) (lf 1433743)) (node (lf 65424633159703) (lf 7379472340983537303592) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 1130511268542185492) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919390896) (lf 1107999869891428432) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1351843) (lf 918826693899681832) (lf 1351843) (lf 1351843)) (node (lf 8523341879) (lf 9298122878036193493036) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 1130537660177088582) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 140204310421719)) (node (node (lf 128104984289447) (lf 109964249792584) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 1116991671688233012) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 7969885227341442498568) (lf 16577781927) (lf 16577781927)) (lf 1148555360443678910)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 117654187327555) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 963870382258569270) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915945) (lf 936845488912203788) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 110512261111943) (lf 3457353) (lf 110512261111943) (lf 110512261111943)) (node (lf 132503030833321) (lf 1080959575597105168) (lf 132503030833321) (lf 132503030833321)) (node (lf 62127843385361) (lf 1130481580922486792) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856897071) (lf 107764488994884) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3556941843) (lf 3506557) (lf 3556941843) (lf 3556941843)) (node (lf 9076653869361651925158) (lf 9298077839840896450600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794713) (lf 138001058676774) (lf 794713) (lf 794713)) (node (lf 8121131109) (lf 127556503011396) (lf 8121131109) (lf 8121131109))) (node (node (lf 6641602578041397330052) (lf 1135001675037114412) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 7896026214343152943150) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1130537662727225452) (lf 1990851) (lf 1990851)) (lf 136905775554793))) (node (node (node (lf 4630585349) (lf 3178789) (lf 4630585349) (lf 4630585349)) (node (lf 11068316684945203691532) (lf 136347495694403) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15772246155) (lf 9371864833728054919240) (lf 15772246155) (lf 15772246155)) (node (lf 9150666052578913616040) (lf 118756785979406) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1155085) (lf 3391835) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 918844280247222288) (lf 16308953267) (lf 16308953267)) (node (lf 6241853509) (lf 1130537656016338952) (lf 6241853509) (lf 6241853509)) (node (lf 140203773485231) (lf 972891880533196880) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12282159239) (lf 100066497314832) (lf 12282159239) (lf 12282159239)) (node (lf 499755) (lf 9297942734051098345516) (lf 499755) (lf 499755)) (node (lf 761883) (lf 138004548419692) (lf 761883) (lf 761883)) (node (lf 1135043461982863540) (lf 134155988795496) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 96218610196615) (lf 1116988376039227438) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027664485213765386246) (lf 1116988373153349678) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241477) (lf 792716006916276232) (lf 15638241477) (lf 15638241477)) (lf 2056315))) (node (node (node (lf 7231862348606289805445) (lf 3506477) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062946280693907620) (lf 1144046257687216240) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323533) (lf 9371909871923351961676) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930605) (lf 972874286602321942) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828891447050372) (lf 3178857) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973625493) (lf 1135024762163740688) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 16845471756) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 972885284000301124) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1810581) (lf 138549404860432) (lf 1810581) (lf 1810581)) (node (lf 137451705614506) (lf 7527172396562072010796) (lf 137451705614506) (lf 137451705614506)) (node (lf 8389402717) (lf 1130512371275055172) (lf 8389402717) (lf 8389402717)) (lf 69826975031351)) (node (node (lf 57727112241189) (lf 100062001127478) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 8855337974269622157364) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 936849886690279432) (lf 7449927719) (lf 7449927719)) (lf 139105000063196))) (node (node (node (lf 10134610055) (lf 3408193) (lf 10134610055) (lf 10134610055)) (node (lf 105015240155303) (lf 810742494416699408) (lf 105015240155303) (lf 105015240155303)) (node (lf 13624729743) (lf 9298239994716249522262) (lf 13624729743) (lf 13624729743)) (node (lf 132507057823917) (lf 1107986674409717796) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361882121) (lf 3211639) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512780695877238806) (lf 783718700582027304) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 972895731106496662) (lf 1130533258775068692) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986913395) (lf 15570763880) (lf 7986913395) (lf 7986913395))) (node (node (lf 1351717) (lf 1080956280485314600) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 1135001672419639340) (lf 17114325175) (lf 17114325175)) (node (lf 942181) (lf 1130534362313244752) (lf 942181) (lf 942181)) (lf 140204310192311)) (node (node (lf 97318121808009) (lf 1144024264971190339) (lf 97318121808009) (lf 97318121808009)) (node (lf 57730333745161) (lf 9298239976024551850036) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642343) (lf 8560226073697495678984) (lf 66528037642343) (lf 66528037642343)) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 7181033515) (lf 1117010366271782998) (lf 7181033515) (lf 7181033515)) (node (lf 128107668906121) (lf 1116992771199860790) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388457) (lf 12349177868) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 900812293645844612) (lf 3539277) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131953275011240) (lf 98962489376784) (lf 131953275011240) (lf 131953275011240)) (node (lf 14027432137) (lf 138000521560072) (lf 14027432137) (lf 14027432137)) (node (lf 110621361578709332567834670) (lf 127555698294888) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12147925125) (lf 3441023) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 9371909852132142661672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 1130531060959739942) (lf 6510288969) (lf 6510288969)) (node (lf 8389566517) (lf 114362497499206) (lf 8389566517) (lf 8389566517))) (node (node (lf 8412526040113556504708) (lf 1144021519279570988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 9371765740242601426990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 16846274670) (lf 1876069) (lf 1876069)) (lf 136905775456441))) (node (node (node (lf 4630683653) (lf 3309861) (lf 4630683653) (lf 4630683653)) (node (lf 11068532865973856010252) (lf 138546787385411) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928820162629) (lf 9298122893429356281928) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 972874286468104212) (lf 15906726059) (lf 15906726059))) (node (node (lf 42332338626565) (lf 3408225) (lf 42332338626565) (lf 42332338626565)) (node (lf 64324987412501) (lf 1117002666804314128) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852466197) (lf 1130481581190922252) (lf 7852466197) (lf 7852466197)) (node (lf 16040911023) (lf 13960085584) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870385950048390) (lf 112163272884240) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516139) (lf 7527082324569524437036) (lf 516139) (lf 516139)) (node (lf 680011) (lf 1441819) (lf 680011) (lf 680011)) (lf 2023543)) (node (node (lf 127004935774343) (lf 1144009973803499566) (lf 127004935774343) (lf 127004935774343)) (node (lf 15503794375) (lf 9298239972726016966702) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 90169080578056) (lf 15906676901) (lf 15906676901)) (lf 2089211))) (node (node (node (lf 2617319431) (lf 3195187) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 1135043458626453624) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 1144026463994642508) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 12349259798) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1215980696489771014) (lf 3178861) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 828761849185206420) (lf 138546787385360) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103367511405016791359471638) (lf 1130533258372415502) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507192074417) (lf 972886383511928902) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1564823) (lf 139646432993296) (lf 1564823) (lf 1564823)) (node (lf 4094074925) (lf 7896125292435443646508) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 1130533261996294212) (lf 16980353229) (lf 16980353229)) (lf 136905775538391)) (node (node (lf 1333122667058085896) (lf 1116992774085738550) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 57730333745223) (lf 918833286473154612) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 12349145096) (lf 16040927463) (lf 16040927463)) (lf 69826975227967))) (node (node (node (lf 13355901063) (lf 3522881) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221903) (lf 963864884028997648) (lf 131403519221903) (lf 131403519221903)) (node (lf 114362766901390) (lf 9372081014206750490710) (lf 114362766901390) (lf 114362766901390)) (node (lf 139104127590605) (lf 127554355527716) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1225023080250851336) (lf 3342711) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135802102669491) (lf 7896026211044618059816) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 16845537300) (lf 1777753) (lf 1777753)) (node (lf 16443662515) (lf 16376070260) (lf 16443662515) (lf 16443662515))) (node (node (lf 88255274378863047984037892) (lf 1135014319756378152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 21475344444) (lf 9298276000423524368428) (lf 21475344444) (lf 21475344444)) (node (lf 1892581) (lf 1130531064315183192) (lf 1892581) (lf 1892581)) (lf 9372063017957968232630)) (node (node (lf 128104447385737) (lf 112161125564492) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 9372080995515052818484) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642281) (lf 127552476479496) (lf 66528037642281) (lf 66528037642281)) (lf 3350935)))) (node (node (node (node (lf 1335435) (lf 3522833) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 1144031961552699459) (lf 11745452171) (lf 11745452171)) (node (lf 8560262138234951729288) (lf 9298239977124063477814) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803241) (lf 129751768203276) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1006739467) (lf 3391829) (lf 1006739467) (lf 1006739467)) (node (lf 7717953587) (lf 1144013269854748688) (lf 7717953587) (lf 7717953587)) (node (lf 131955422757064) (lf 891787497707888648) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192090799) (lf 135252279689334) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5838659603) (lf 10939293712) (lf 5838659603) (lf 5838659603)) (node (lf 136901614280873) (lf 1144006672785342504) (lf 136901614280873) (lf 136901614280873)) (node (lf 14564376776) (lf 12349472795) (lf 14564376776) (lf 14564376776)) (node (lf 136905641320629) (lf 8560262142076933308496) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 56628540153895) (lf 918841538044854318) (lf 56628540153895) (lf 56628540153895)) (node (lf 125907840311429) (lf 8855355985369596788782) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258149) (lf 792710509358055432) (lf 7047258149) (lf 7047258149)) (lf 136905641107641))) (node (node (node (lf 11074084997) (lf 3227943) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 139646433230915) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 1144024264971386952) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 114359142055956) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887797121270329483274) (lf 3514795) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11363716799950764785684) (lf 112156629106704) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12544308438262711205908) (lf 101164466003980) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 62129856946281) (lf 15570698344) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5972860937) (lf 10939531280) (lf 5972860937) (lf 5972860937)) (node (lf 352283) (lf 9297969755648862617644) (lf 352283) (lf 352283)) (node (lf 2056413) (lf 138001998348358) (lf 2056413) (lf 2056413)) (lf 69827109511271)) (node (node (lf 127005875298439) (lf 98966986031156) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503909063) (lf 9372080992216517935150) (lf 15503909063) (lf 15503909063)) (node (lf 9003074085041038983332) (lf 882802293115224072) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 14020088513050675347548))) (node (node (node (lf 4764852231) (lf 3506485) (lf 4764852231) (lf 4764852231)) (node (lf 11142112669538808283150) (lf 1144052852273938499) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898083468) (lf 9298276018015710412876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091627) (lf 127553416003606) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171595) (lf 3244399) (lf 1171595) (lf 1171595)) (node (lf 1098979476296204436) (lf 1144046255204073488) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804250415303) (lf 1130485979774369812) (lf 135804250415303) (lf 135804250415303)) (node (lf 132506789224625) (lf 972891881070067792) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 303139) (lf 900812295390167080) (lf 303139) (lf 303139)) (node (lf 516151) (lf 9298077842039919706156) (lf 516151) (lf 516151)) (node (lf 8523620447) (lf 16845930564) (lf 8523620447) (lf 8523620447)) (lf 140204444672183)) (node (node (lf 92919941079177) (lf 1144014369366499382) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 963869282746941492) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 8560172030501967134728) (lf 16577847527) (lf 16577847527)) (lf 14093884496544365527102))) (node (node (node (lf 1140924423) (lf 3227973) (lf 1140924423) (lf 1140924423)) (node (lf 8781505959783715651750) (lf 1135001672419213328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 1135043453861691488) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167116) (lf 11812519974) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 900812290893873192) (lf 135802102669463) (lf 135802102669463)) (node (lf 729175) (lf 1130531059885998102) (lf 729175) (lf 729175)) (node (lf 9224480056519836713138) (lf 8560181070686570725444) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95119098552453) (lf 918841537910636588) (lf 95119098552453) (lf 95119098552453)) (node (lf 2621502) (lf 7379508373079091216430) (lf 2621502) (lf 2621502)) (node (lf 1876131) (lf 1130538760896692312) (lf 1876131) (lf 1876131)) (lf 2039929)) (node (node (lf 128105521160329) (lf 1080976073842098252) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906183) (lf 8855337975369133785142) (lf 128107668906183) (lf 128107668906183)) (node (lf 108807456308923179341512744) (lf 792711609138135052) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3514795))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560118009301034123400) (lf 1144026463994478659) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455598217) (lf 9150503894947532996662) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 8560036924712169029644) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 40134926016521) (lf 3260743) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318524526761) (lf 918829986595848208) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843418129) (lf 9372081032898448162936) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007367613317292) (lf 118758396592166) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161436819) (lf 3416479) (lf 14161436819) (lf 14161436819)) (node (lf 135802505322663) (lf 918826689403387944) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901719) (lf 138001058660388) (lf 8120901719) (lf 8120901719)) (node (lf 68727329415221) (lf 8560262135479863541828) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 125906229502117) (lf 1080958479508570156) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 9297969756748374245422) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1130538761970434152) (lf 1990891) (lf 1990891)) (lf 1693419988264583256))) (node (node (node (lf 1089541) (lf 3424537) (lf 1089541) (lf 1089541)) (node (lf 59926403964965) (lf 131954482479200) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980235) (lf 8855355999663247949896) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 972878684111962126) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476787339) (lf 3359063) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 1116992771199516688) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1130531058946473992) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735727) (lf 13154779204) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12282159251) (lf 95668450738192) (lf 12282159251) (lf 12282159251)) (node (lf 136351858458792) (lf 7527055302971760164908) (lf 136351858458792) (lf 136351858458792)) (node (lf 778333) (lf 138002669371472) (lf 778333) (lf 778333)) (node (lf 139104664461493) (lf 129756868477016) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88859811120682653817520134) (lf 95663954616366) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026932878448541828) (lf 9150548926545760272430) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6778560549) (lf 78074452492296) (lf 6778560549) (lf 6778560549)) (lf 9187586568371679461560))) (node (node (node (lf 11074183301) (lf 3391789) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 1117024662070427760) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 963882476886474828) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930661) (lf 91269531746326) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13758472325) (lf 3260771) (lf 13758472325) (lf 13758472325)) (node (lf 99517816152213) (lf 117654187327504) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 1130531059214909452) (lf 65426915254343) (lf 65426915254343)) (node (lf 1657386792662171728) (lf 16510222454) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 153937533632520) (lf 136350381572112) (lf 153937533632520) (lf 153937533632520)) (node (lf 1466539) (lf 9150404810258172526636) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 1507355) (lf 1810525) (lf 1810525)) (lf 69826975260727)) (node (node (lf 8486322024707295297670) (lf 918834390481076278) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 9371765743541136310324) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 11812274184) (lf 7047274535) (lf 7047274535)) (lf 139104664527069))) (node (node (node (lf 10134560903) (lf 3391803) (lf 10134560903) (lf 10134560903)) (node (lf 97318524510375) (lf 1116985074618007568) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027382927) (lf 1135024762163822678) (lf 14027382927) (lf 14027382927)) (node (lf 130307900154029) (lf 1044931881579905060) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9346855575561) (lf 3457393) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437260579116744491030) (lf 774711501327269928) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804116164759) (lf 1130512368053829652) (lf 135804116164759) (lf 135804116164759)) (node (lf 1085498367650955440) (lf 13960151120) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1368227) (lf 918841537642201128) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 9371909854331165917228) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457315920) (lf 1130538759688732742) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 140204310421687)) (node (node (lf 101716168335497) (lf 1080973874818842696) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333810761) (lf 1135006070466150452) (lf 57730333810761) (lf 57730333810761)) (node (lf 15503777959) (lf 8560181037701221892104) (lf 15503777959) (lf 15503777959)) (lf 140204511772862)))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 1335429) (lf 1335429)) (node (lf 3020251147) (lf 117660831187030) (lf 3020251147) (lf 3020251147)) (node (lf 128107668971721) (lf 8855401025763917086774) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108608430249) (lf 11812306956) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110512261111941) (lf 3391821) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318457409704) (lf 1116988373152940048) (lf 97318457409704) (lf 97318457409704)) (node (lf 62128917192721) (lf 1130484879457419272) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574767) (lf 108864000622662) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 172037) (lf 3539325) (lf 172037) (lf 172037)) (node (lf 9076653869361651925142) (lf 9371864816135868874792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729161) (lf 1130511269750145062) (lf 729161) (lf 729161)) (node (lf 8121131061) (lf 129755526299716) (lf 8121131061) (lf 8121131061))) (node (node (lf 8412526040113757855906) (lf 1135014320024813612) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 819750796135940142) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 16846258284) (lf 1990819) (lf 1990819)) (lf 136905775554777))) (node (node (node (lf 2483134469) (lf 3195173) (lf 2483134469) (lf 2483134469)) (node (lf 11068532865973856059428) (lf 136352529055840) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1679437) (lf 963880277863219272) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 129751902421006) (lf 7449976939) (lf 7449976939))) (node (node (lf 24740152582155) (lf 3490139) (lf 24740152582155) (lf 24740152582155)) (node (lf 8929043885775664726162) (lf 963880277192015888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852499033) (lf 1130538755527983112) (lf 7852499033) (lf 7852499033)) (node (lf 16040943791) (lf 1044949474571255888) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429642887) (lf 109962102112272) (lf 14429642887) (lf 14429642887)) (node (lf 499739) (lf 9371729710346070769708) (lf 499739) (lf 499739)) (node (lf 778323) (lf 138004682637422) (lf 778323) (lf 778323)) (node (lf 1117027414004498612) (lf 135255768875116) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 127005338443943) (lf 1135002774548742190) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736542807803314182) (lf 1135002771931267118) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241445) (lf 82472499068936) (lf 15638241445) (lf 15638241445)) (lf 1024123))) (node (node (node (lf 1105927) (lf 3522861) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907596) (lf 1144046255204073539) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306960629957) (lf 1080976068271931468) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722466349) (lf 1107982275423682582) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171471) (lf 3211625) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 1144031961552699408) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 1130494775464869902) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107217) (lf 1044942878038360132) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1810573) (lf 138546787147792) (lf 1810573) (lf 1810573)) (node (lf 499765) (lf 900814489917128748) (lf 499765) (lf 499765)) (node (lf 761933) (lf 972885277557686299) (lf 761933) (lf 761933)) (lf 113038991888536552793096246)) (node (node (lf 57727112241161) (lf 107214598307894) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852103) (lf 9150485879449511854132) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798663) (lf 972878683709308936) (lf 7986798663) (lf 7986798663)) (lf 1139548161054703836))) (node (node (node (lf 11208351879) (lf 3440961) (lf 11208351879) (lf 11208351879)) (node (lf 97318524477583) (lf 819749693805658128) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040681615) (lf 9372026971011221946454) (lf 16040681615) (lf 16040681615)) (node (lf 139104396091597) (lf 12349374500) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1224988445433233416) (lf 3228023) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11437512784544503480342) (lf 7379508369780556333096) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108004270019068054) (lf 1130534358286712852) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7852679219) (lf 15839199340) (lf 7852679219) (lf 7852679219))) (node (node (lf 29140078370853) (lf 1080971124227833896) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564847) (lf 1144008871808598060) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 1130537660848177232) (lf 876647) (lf 876647)) (lf 135805189939383)) (node (node (lf 128104984289445) (lf 1144024269602144328) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135164195684672269221896) (lf 9372026952319524274228) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642341) (lf 114358336749576) (lf 66528037642341) (lf 66528037642341)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 3408145) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 1117010368419266646) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443769540) (lf 1135007169977778230) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899593) (lf 108861046964236) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 900812293645844612) (lf 3178833) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1466419) (lf 1080962874132037648) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 138001058430984) (lf 16174948557) (lf 16174948557)) (node (lf 13503521126143666995246) (lf 129754721550444) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 98966046916740) (lf 3473791) (lf 98966046916740) (lf 98966046916740)) (node (lf 101717107974313) (lf 1080956277062631464) (lf 101717107974313) (lf 101717107974313)) (node (lf 8120967257) (lf 1130533259983028262) (lf 8120967257) (lf 8120967257)) (node (lf 7852564533) (lf 118760544075846) (lf 7852564533) (lf 7852564533))) (node (node (lf 1368103) (lf 819750793317302307) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 900815589428756526) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 1130538762775740532) (lf 7315726437) (lf 7315726437)) (lf 136905775325369))) (node (node (node (lf 4630814725) (lf 3326245) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 138551552344160) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 1080973869248675912) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 11812372500) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217707533) (lf 3440993) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987297813) (lf 1135017065582231568) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852302357) (lf 1130494775330652172) (lf 7852302357) (lf 7852302357)) (node (lf 17114718383) (lf 14496956504) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675913) (lf 117653515821072) (lf 1543675913) (lf 1543675913)) (node (lf 516123) (lf 810742497369554988) (lf 516123) (lf 516123)) (node (lf 104576584825608356753915930) (lf 1441915) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 69827109511283)) (node (node (lf 100617059360903) (lf 1144009971319988270) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512007) (lf 9372026949020989390894) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 792724803009429512) (lf 16443547845) (lf 16443547845)) (lf 2056435))) (node (node (node (lf 4764803079) (lf 3391797) (lf 4764803079) (lf 4764803079)) (node (lf 25841409253391) (lf 1144050655733727352) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707800064226900869260) (lf 9150666036628746534988) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016824881924623630630988) (lf 7969876227838769135638) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9961448974183116652550) (lf 3244397) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1098979476296319140) (lf 139646433230864) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441748167) (lf 1130537656418992142) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507191877809) (lf 1044943977549987910) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1564815) (lf 139651063988240) (lf 1564815) (lf 1564815)) (node (lf 8389107765) (lf 918828888426643500) (lf 8389107765) (lf 8389107765)) (node (lf 1810637) (lf 1130534361507938372) (lf 1810637) (lf 1810637)) (lf 136905775538359)) (node (node (lf 1333122667058069512) (lf 1135007172595253302) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 48933166964745) (lf 8855355988668131672116) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 7305793433487435923464) (lf 16577798375) (lf 16577798375)) (lf 14093884496544902529118))) (node (node (node (lf 13356032135) (lf 3547567) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971407) (lf 94564442800144) (lf 131403384971407) (lf 131403384971407)) (node (lf 130855844003982) (lf 1117024657037197408) (lf 130855844003982) (lf 130855844003982)) (node (lf 139104127590573) (lf 134151425392676) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225023080250834952) (lf 3375481) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 135802505339063) (lf 819747497601056808) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288983) (lf 138001058545686) (lf 6510288983) (lf 6510288983)) (node (lf 16577880275) (lf 16510287990) (lf 16577880275) (lf 16577880275))) (node (node (lf 88255274414891845003001860) (lf 1144006675268616232) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 21475344444) (lf 9372062976718496792620) (lf 21475344444) (lf 21475344444)) (node (lf 1925349) (lf 1130533263338471512) (lf 1925349) (lf 1925349)) (lf 9150697582724241866934)) (node (node (lf 101716705222793) (lf 112156629106755) (lf 101716705222793) (lf 101716705222793)) (node (lf 119311039013063) (lf 7527172402059630149686) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129453998121) (lf 129751499767816) (lf 62129453998121) (lf 62129453998121)) (lf 3416479)))) (node (node (node (node (lf 1597579) (lf 3391763) (lf 1597579) (lf 1597579)) (node (lf 15772016811) (lf 1144031966183538774) (lf 15772016811) (lf 15772016811)) (node (lf 8560262142083443769480) (lf 9372026953419035902006) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789159081) (lf 101166882078734) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2885787659) (lf 3424597) (lf 2885787659) (lf 2885787659)) (node (lf 3691405331) (lf 900819985864507408) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 1130512367248523272) (lf 1728595) (lf 1728595)) (node (lf 140203907735783) (lf 1507504) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3691175943) (lf 112161125400643) (lf 3691175943) (lf 3691175943)) (node (lf 101717040857256) (lf 9298239969427482083368) (lf 101717040857256) (lf 101717040857256)) (node (lf 16644776150) (lf 12349472891) (lf 16644776150) (lf 16644776150)) (node (lf 139104664576181) (lf 118761215164496) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30239724199943) (lf 963865988708352046) (lf 30239724199943) (lf 30239724199943)) (node (lf 1026932878649893058) (lf 9298077843139431333934) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852630117) (lf 828739306377019400) (lf 7852630117) (lf 7852630117)) (lf 136904835801273))) (node (node (node (lf 13221568645) (lf 3260711) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 139651063988320) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 9298239987019668127816) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 118757188632596) (lf 1941613) (lf 1941613))) (node (node (lf 9887797121270128132100) (lf 3539297) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11363716799950764670996) (lf 1080976068271767568) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 12544308436063285182484) (lf 138001058463756) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 62129856946257) (lf 1071986465498316908) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 153933104447496) (lf 6442999824) (lf 153933104447496) (lf 153933104447496)) (node (lf 94905178124558540946620442) (lf 9371756731943835041836) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 138004280049768) (lf 1728715) (lf 1728715)) (lf 69827109511255)) (node (node (lf 6715398561535624495238) (lf 98962489499700) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430036103) (lf 7379517383576880857140) (lf 14430036103) (lf 14430036103)) (node (lf 1892455) (lf 891809492369981448) (lf 1892455) (lf 1892455)) (lf 14020088513050675347516))) (node (node (node (lf 2617434119) (lf 3522869) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594852390) (lf 1144052856904466556) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14027415751) (lf 9372062994310682837068) (lf 14027415751) (lf 14027415751)) (node (lf 132507057873101) (lf 134150485868566) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11745222795) (lf 3285391) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 1135043453861691408) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1130494775867523092) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919587536) (lf 1044949475108126800) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 319523) (lf 900812289283219496) (lf 319523) (lf 319523)) (node (lf 516143) (lf 9371864818334892130348) (lf 516143) (lf 516143)) (node (lf 8523604055) (lf 972886377069330459) (lf 8523604055) (lf 8523604055)) (lf 136905775440087)) (node (node (lf 128104447402149) (lf 918844288233209928) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 8855401024664405458996) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 9076680864566774104072) (lf 16040911047) (lf 16040911047)) (lf 115457101795695841518534718))) (node (node (node (lf 1140924421) (lf 3293509) (lf 1140924421) (lf 1140924421)) (node (lf 8781442908838841073806) (lf 1144008871808172048) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750395977) (lf 1144050653250650208) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167084) (lf 972878685722574886) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 8855337967672552390696) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 1130533258909286422) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 108864805060676) (lf 2007157) (lf 2007157))) (node (node (lf 125905692598437) (lf 963864884029186092) (lf 125905692598437) (lf 125905692598437)) (node (lf 2621500) (lf 7527082325669036064814) (lf 2621500) (lf 2621500)) (node (lf 1925351) (lf 16846094424) (lf 1925351) (lf 1925351)) (lf 66528440393833)) (node (node (lf 6789194545579406164104) (lf 1117004870861127756) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502125705) (lf 9298059833138968330294) (lf 119310502125705) (lf 119310502125705)) (node (lf 108807751456828358694338600) (lf 828740406157099020) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p34795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x238634b884310d2238284ec03f012521964898865067d426e135834ca1331bc43b850978b5218c43668680a12b15ac1d7509382ce3dda848c03b0125423e3b18310a11b1d8c278508b83fa02621d2c3890749221601d809081af0ebc06b88151109419e2eb862490f721ec480806320cd422601c8090a10f00e40495069881a41a2410c8ff1041421629f84eaa107095434b508185860d3283fc42308ed40ee317865a85ef0bd417b823887fb17641c583fd207541f61378faaa0f70e0c172904320ba21064208888a0f3172c34b50778b960eba83ac2690476029c11050738ea6164a838c05720b10c1e37a834c86030c04183834ca0df240446185729fc33f84340506d82ce0712835c5d907e641a62d68628a0cf220c806505b8b5a416a832c6310d01418e17d81c4a0c3131416f8134a0b70e2482d5049a09219f282fc21f06994006800887aa0b7012482d505d82be174c0d34fb38bb63eca82dc409074941661c185cf098e0ec282bc1f7013108e611c834ca0ab106c292484191622102829c5870d7141462cb85fe89b7136c2a2504fa09617fa826c3af20973fb446650498b0e1ca21d6c38307593fe61c583f51ff1411e37885b70b25411629283b30a3d3cfe1c48f3ea0730b9481c50438b9e13341d8480591622012189c067012d0c4618883410625410601c8778a07f16ac3cd8628a073057c81c503d807a01ac04b481591e2205281dc4df078540e62e3805f034d208e46f8822a06f07f420a8098a06b0ecc2754f7780ee3dda819c6a50fc53e0e1b88f82a06310142d68622967b0d4c1a78351167940be01c809100260332816c75d1f591cce0b2804303191cb621184748d0f1ccc2bc872c8d071a1c2bb8682a0571ebc2a980b71fa6195411990299216212e474884a909f21dc42750278b8a17fa812c20d04c5408e2db872aa0430da4185501f9dbe3b8c35e8ee0a03b21a4469417582ba00bc11581749d6703f408b48378bfe0574115802f106d1de605180cc8eeb1dd42c087789d633ac475986bd1d5d406e0b381c78bca071a80cc2eb122a218e47d8862a02f0e242dd83a6a02b1dcc3b8830909d9404e7a886b8a02305a410c80249ffb015c7fe500f802e164a806c5d3075f0e0c1d7500b8706018c1d848eb91be23aa804c2a50699401e0b385e10b25401679d8800a0071c3c3848a9a905f022c41790019202200a7ffcf3b11993ff61c183af0116220447f88009ff712e4484889f91f6227a79cc7af1e713fe601f83a49fef164c3db86f70a893fd62ea86248fdb001c41688ff0fd924161af83768fef24143fb88b50ac523e648487870ff31fe447c4ff386a61efa3dec54d0f790e561c083949fe30e0c1d54fef905a3fb647f88809fd705740ba47bf8f5e1efa7f4c06701253f9e1008209035a024a3dec7af0f793f963d783570f7d3f7e3db8fde9fc70e042cd83dd07293f8611d834c9fbf1bcc2a24fdd8b360f842ff4fdb86e61fa27ecc52b0ac53f5e3da876d0fcd3f5630d849b0dd13e961af8fa49fa70d6432a87c29fa30d4c2a6855b1f9f1594295c37b088b22ec45e88728883110429584449f9b152428485609f97154c3258f388f9b15543e64fc988521ee435587e9068618f27e3c7b30f961f3437885b10b25026e0b2803d0b720b3c0f881928133026c00480989f8b019c04c4fc380920e827e0c4e70a893efe3da87530fcd3ef62b287dd1f773cd4459482791f6209a7dcc3710fc93ede2d6839e9f6b16bc0ef86269f67059c17c81e903893ec62ce81749f5f059c7d74f9587163e527d7c1e105f207127d6c36d0fc93eae0b385db03ca070a2b6c74f0ada17fa7d4c2ad06993e9e152830c9f4b0d4c1bd4fa38092045a7d0c8ff11993e7e07e81349f3b0e241d384950749236647f88d89f37117c27285449f333e5c4674f418dba3d027cbc901105d3e5626f83f707853e4e07f834c9f23011c1698116906f234c0ba87f58fea20da136c26d04ce0d323f5c7b5038e17842f287ea9f1f17940e24f8d82ce071a7c5c217050e0a027c4c0e505013e1e2c3872a9eff108c7bf4f859eea15927c1c7b50d6e1fa27c0c1670bce071a7bfc49508a93df631f822e901b23c440648d791e2235a42fc6f10e511ffe3ff885e9ef71ecc3e64f79920221ea7bbc5e70389229e48988a6908f241c4234f759e6e22d2454c8bd115121fe43f88b110691f963da87e49ee721ec48088ce8ad315cc2b488d49ee31c2c1ab87c09edf18c433f48e391c61b1a7b6c85911f62422316c5750ee518ae31585750c5924462ee877291c7244448988e291cf1b1c3fdc7fb11cd3dae19582ea9ed305a40b5834c9ecf085c1274f65819e0a127b1c7b30cf61f3a7b0c35d1e85206e7a583768ffb1ff440d4f5f82f6092a7aec35306a22d427adc2bd1eb321b442bc90710ad3d5e1c6838f0a8913ee27d84a109793d5625084d29ea70a947a8c21706993d3e08581409e9b1ebc38583770f7e3d2e79b886c9e9309447a3c24f1e8b05ec1494b8b86be0d745c54f4385320baa7a0c1f905253cfe2db83a49e7b20b479dc8ff107123061bb88758ffe21d23f7c7ef118215ca429c8e910a5214648988509e731b1c3e188e51e6f241c4824f35922624422b4c8ff11810dfe1bd837d9222244c435432986fe0ca41be45678ad2149c2b34f3386ba0df2798c42908e5) (ReplayFast.packedGroup 6 0xd3213cc06f04f1457e243915ea2c71b4c3134fcb80de3f2a8b0c0430321457e43d839483e7011c0f950618b4e41828aec6f5055d456e03982f920d9456640288f4a2af011c2dc82d30325455602283a0a2a70fc41d251518b6e0e9a8a7c2210699453631c8220a297161c2bb872e91eb00a402888f4a29303f41668116a28f137c1f88f70a28b16ec02583a4900f201c045514389ae151222ec25b08b942fe2e090be880b16b420288ca9e7f012479f48cb808a232a8a0c46d0a8944fe3cf852483e707cc2d7913d859a064a89dc5a7072940162e6802901ce401289cc3cd075d44de36e84050c4d44d6212863ca26717643135131854a0c3a400d0dd1001071603b81c4a25f173402a80eb200b096c0459005034944b63cf840f0c55444e0399112a257179c0e15129846e0d32893c4c50a4544961ca8f730bf9448e2dc8192a2433e64813511f8b5e064288ec59d0755446e86e882ca23300f48735117807a024a88ad04b076143863c290e0a227176c2d7906d0386064c7a98190a22316ec0c9510f88220262886c6dd0c4d442e2dd8190a213090c0c85107807a0632882c03d0121440e01b859d0bfa233c7bc8f97072a3fac21782232081418601b906102ed11762e381cf0349115e22b853b08b940762cd901d202d09e613c91018bc23e327e5c2791f9543fe1b5830ea153018485450fd8e36164a87dc241208f18d40524897806210dc44b47f18ac61fc445a48978926226444b8f791fda411a228c451074d43e60a582dca1ef140456550f5843e164a879c53f08ed43c631c80a5814a0882877c06b012143b621a8fe2a1d7108c22950e986da0d32873c067012143964378328a1c716cc33e50e18b3217e2409c5970d8617e206ac81301a9418e2cd9062a17f0ebc36090bea1bf233486ecfed2019405e0189016a1b71aa423c50d98bae1e5431450d580d6024a84cc2a70211180e2eb878d2131180621184548ad7180c2b58600a16723342fc50ad8b664322489c06b122542561b58158a0f7109c0555047a12a0e52821c59b0bf940ae80688419082417280bc4371fc53f867f0900ca02b14fc23a4fe19116210c0d24fd384e23f2e2f081c29f63237434b4f718bce0f0a489c5d90785241e29d8474920316c47f048fb9eae42ca479c5e5202907160f081c491e31ebc7e548e986b240aa46fc04b202d1fae0b387ea91970e2486a48c980ca432a463c3d5215923161c49046917b018c83d48bb8706410a458c15d1f6122be3d78fd28f8b1ebc3e2417382ba05ca0bcc15d02f105c60ae817082ef05740bb41a982be06a21d8c383076106960af81a48347057c0d147d98f621f623efc7b10fbd1f6e3d887da8faf1ec43eb48778f5e3dc23e0c7af0f811f0e3d787c28fbb1ec43ee482b90ee20aa40ec8771039207e45e881e914722f445d4893917a228a434c8bd112520a645e88288fe721a43f9481190d22042003c8b1000d22264588888901f22c4407489191d22242446c8e9111921164748844903323a440c485991f621623f8c9070fe10cfe483833e81f7241c07d488f920e223a29bc9130a6d21864898860915b237c479489b91e2226a151c9010545202e480880a8ae7232c2b948ab919215ca433c8c70ae5215646285728a6f22ac29b481f915e14da3f8c8ad0a6d0cfe433833e8547215415140fb903e03ea003c7f1000d1fce3f98006a0ef017483b50d780ce422282ec06320b941c61eb907082eb168c0ba50338f6a40ca806c06320191f363d987cc9f870e247e14fb787123eda7d7c0731f5d3e5603a8f949f6b176c7da46fd8f6e1bf2110c16904411f8e3da87e28fcf1ed43f347e98f6a1fa20e1c167038507060b381c0832b05940ca419382ca064a0c7c165031d06460b28190837f059c0df43a187120e821d3c389074d18f63dc863c8f971ecc3e547c98f661f221e1c38b07850abe0b582ae89530e3c254418d82ca06323e7c7b30f9d0e8e1c483a2873f0e241cf4f8f80e63e3a850c5e321413ece0398fb2a0eb05a483a507d80de41f27ebc36d1fad3f6e3da8fda9f0301dc7c04f638aaa3d8a86ac44b0745434e1a38343061943060b38131037d0eae2e28383209e0eaa7e2c1f71f893dde0f38f76834f171c0af90c1034d434635486e2a19b1af42fc50638b86430481c4fa180d2433241cc5c510723e848134f5386d23d4a830c2b1022d220603481e720c5210e43488429073057c1c188391102069c83083b0a19f00ec7f450cd83c60242865c1f70121432621184589fff3ffc2fe50c7807e102c18950c58c623cc2861c135001a0242860cfff0bfd3e3e0b383091f1d42fe82585fca17b14fc27950bb82ce0bec2f281c0a173108c23941c582ce07140e182f104d9418e0b39062a16f22d444ec907113942a61c190a8a16b10a433e50b39fbe151408284a8a1631e7429050af82be069a83ac63520e923d6073808a838f01cc0b38309038d234e2e283ae8adb171c0af81a7108621a446988f50ad942b62cc8785204d3dde0b38f76a157037c01250a989920ec27bbc2f91eed41362e2904ca0c7179483150a784820d3280ecf73204d201e403901d0bf9429635b8fb8a147210c2b9886911950ff603a83fca1430e2c03a84e90785230e2b988db1202230a7dec55d1f7923fe2118544902723fc40948dd91e2237284fc03b012d)) (q (ReplayFast.packedGroup 6 0x20c05680f708fa1ba436f927b051e03040629239250f0ecc278527b8d3a1a8c2c9518f86ce463a8afc48d22bd225e1e388969f7b1ec47de526187964a1a922c5c724c1474e1a99244a22715248e941c58bce071285fc3d1217d40761e8901c83bf077c889500580b6401290ec5b7243946de1b391b6a15b108c85650cd8b82433293cc59924f544e62d29278a26f015c89c44098b5a102222ec5ad226d052602a845c81f7052407d42a382c60a8a8bec36522f944ee01b913aa4bb079492e48a98aa222a28e7c359239d454e0249152a28f01d48a348bb80c222ea7a6c3531e994af640d8fe4a50b0b2c94252838b6e4a0a885c04b221545a62ac87ca83eb07d48b44f7180ee3dc295dc7b30f9e19d43318545094a164a95cc1511e7e485295bc54b09061592810c1ab204145f62af917ca56b157c1b0873f23f20ca2959c35106e948761cf855724394ac61b780e502b1392e756813b1c954abe23985450bc6138c1e152ad8aba158a856d0ad08a946461539190998b33142a252ab826242527a2c2a51ea63d1416a52a99e6a1f743ec853305c62192953c5010acd3dae7b58374a54b158c7dd87daa2d70da48b552a386e61f9a950c4450ac94a7e39187c8a53b1a947ed529b868e05ec126519184fa0a040519190a3070c740bd918323314a661a99180a52f1ac43ac87e2a52b121c0795293809246c2948c67b0f994a3e3558592a51b125c864528b86e21a9c3f250738eb241ca227c37302b1111e223844f0a894a262d89252a50f17142cd92870a22409a943c8cd1fda0bbe27e925485db0bbc19982ec8d2b18bc34a528581fe4572830cf9720c14a0e02483a6a19b165c86652818b5a3fe27cfc0671f3d49fe28c85170a0e30ba93ec36704c541262d89048a4f7170c3bf85fea4f30adc0bb5277919a17fa7ffcfff034949d624a872ca0cf07e4833487f8b4e21fa939c06508e93f860318fe090ff00dc43f5271806e169c7f5500f8032403a43fc39510fe3faa7f0c5d31fc111462d9804508a149be7cc88b0a4db166c1ca4f859f0a1f0a934c04324d10fe61fc8476a4d7012c8f4525d8db2176c92e40b9901602e2934c5b504920642834c5d720d1419e3ca9066a4cf1b642d48680a2671b642d49132a3d309148f452578b6e495a79ecf3d1fd544b636e81f9225920be2d38037105e3faa932c0cf08e9498e0e5808aa4c3165c0e785fca25701dc895525f909621c292ec5a90c4d496e2be8024a49b16cc01f8407249949663448472a4af100c1cf4f879f0e19fa91ac0472469035e02e80d6a4ab015c1d852538c62401a928c38907161072927c5c30f0617fa926c4490745492e20683a48c5315fc342440988121e7c31448e191c20692924c3cd1ff9491e284850b1569197e32f866b0b2549162a691aaa4871d8c09884eea48315643e58f7b0e3648c291fc61b0ebe0ee435181af0bd1436e24c83b301ca436a91ec35d05ce48ee1bc886310dd18de3dc86370a8948e6094812f004948de29284f0a46b0b4c9055233843a0a02918c6690cba164a917c71f0e4e164a916c55d22ee3eec2b1522b8e761c0c3c35229810603da913c5810aea1cba8bbc36522ed4896211921d08a5488e2b380f3103b207445f5221810e03da90fc6070772105a90ec5b71e7e0e9490dc0c702a108d629f84ee846308d41968230a43342f423d5217892e41fa90ac42308b53c4e7818ded079a3c4a832c6cf20c9484e8a18474a423128427e84bca41f15647bd520d86a24742905c5b9032948261df847aa40f1adc13f42838eb61f9a13fc283068609fa902c75b2065480e3ad90a4a40319bc22951ff83560c428fec6a706e21fa28fdc37723f30df43ed51f78502078414251f58bca07028f9c20d11d147c62538108a3df0efc39651ed80de06fa8e0d1c1121147ae21580aaa3d316d40c851e781fe045a829c58120a547962a987c2a3c71be48b2517f8f0e45fc3ed51e19cd23b040c7c5b5031d477e29387c2a3bb110c2988560a3b71a3c3ec51d98bba1ae28ebc5b90b6a1f3a8bbc55d22ed47561d4847aa3a7142c25e51d1841a08ca8e7c6550aa61f12457c553115d47361a891c710da0ddc19a833304660af442c8848a38f211c42b91c6a3970ccc15e51c98722042c25d51c784660cec15e51c58e461f2a8e1c6890fb9470644f84bca37f06dc81051bd800e22aa8ddc6871e5146e633686610b25467e2af919ea3130d843ed48e58b6219f2454c3570e2a1f02269c8a909a5238e47186c70a62462447251b78d1e1f728dac2a505b146ce7a587c0a36316cc1d251af90361f028d6c1b1061545d62a8878722ea1f028d5c37723533d2c3e15173a2e610f27b6c3571eda1f028d3c5e1038146968378882a3473cd43ee4e7b839639ea8d0c87511f9467e39f87daa33b17d4365519b8c7e1f0a8ccc17b05ad465e3878786a32b0ef42c9519383320ba28c8c06f0049463e34788e291e3121c478518d8ce23dea8c5c2d10d0d238e47187dca313223c22151879fbe1cba7b6cf6d0579461616d9183868e09328c0c5510e121f028bfc7f9122945f63a687daa2f7048c175517986ca45de3a087daa2eb1fe448448a9915224628b9c869121945c62dc818ea2df011c0c6516d82321cd4187516b835609ea8b4c5af007a0642489c4011225459e804872ea2cb03fc157514da29a) (q (ReplayFast.packedGroup 6 0x20644358851262a313c5838c031736020c1ae819903aa074c0b68253049a02b410580f70d82097a98ac32910e221144368f3706a6154c8cd87c1162e304c5d586ff010606640e9816d04a609341a3814b05b54c163598592a3cf126c8f39304a6271d9c2c9531182324c3e2838144a6133e0c14852f9892a3b9a8f3cbe723ce4be45c0863f06a64bdc7d252f98c7e2f9c1a990a50eba4be45e051e7a53a479a96cc65525b14c0e3ae92a2a3cf479c5c08fa510da3cdc9878be323ce4c0c5c05135843644d2981c35326063e928f3cbe306a6479c984930f97c62cdc985c64d06a64bd28f3d30b23ce2f52986c7ab0f4a185c83951e7842e0dc43da855701960d341288151008e479a985c35323364c26487887506f60d745e0875d21494c1e1ae881aa60b2f9c97f8be4a60721b479b919b17aa4ba62ab92c981964afe24a90c88f8b032c1274661966e15ae32692f4893732045f4835309364c0c63f449b9902126c2a383530ad618fc34e456b9902126c33087c50ad62dbc95f92c186a622bc474890f066a23022b5d2e90c36460c2b58b1c8f8b320463d87c516de19340a78557259238723e2c53d06a61f141bd886d1e6e466c95fc55718a919862a38353065221b479b87c30aae31543258c7b2532198463f522986d60d32868c84b24191f161af835d17623d4c60c466186a60c7418c8b1d1832020c1ae837510da21c443788471e6e206441387c50c7e14ec1a9855718aa19845b780b7241a03dc0778bb108fa033c35484768cc3186c8688145024631a428d8660a1a313d427e866118d11f161a9831918320d741ba8871108a20644368f3710d6214418e87c5163a020c30d855718aa43445b792c1016e0a3c07b847d0d521b7a868c08321a22ec40cc81d302da48a40a682daa4530d1c0a782508f8b0c7458e83191832186c392871d059e1f1495f8bb10332155c62a865516de053c128820b2451126e640849b26014bee1a992faa6074bf4194510980864422980cc7f25ff4b8c94c52fd90da4bee79b9180a3cb14fc229519b8c96479224dcc8106a6466c24d92eb8c7e154434ed2e30f85126e34e849aa3070a348c1456b865221bc4138871108a20644358861010615ac60c835d258606648688bb0a587074c0b682dd05ae042c14b814705d213d439a87a68ad70a9416c82d7021605b40a3813f03a613f408c8197211e31a224dd2e90c361aec3be8353147a28e41e287a30f561cd428d8c6925862dbc975849b18323ccc091886b1dda3bd477788610b2e15ac382864505da233c2e3906e8937186c97487a30eae0a943d592eb163a0d4c28d8c6925862dbc51f8a3b05ae060c96d92fb1762083434d88e90dbe126c62a52fb851649ec37052eb89ea020c1948dd51dea21bc20588271da212dc0a352c389ea4b0c1af8bb105123a7a974c61b06a61c9438e92dd121e21d47d292bf17614b16344825ea1a30a247b380ad01ee11f4868469d863230641ae92c50d39466e640835323364bac31f92f325d24bec31f8c8106a60a9416b85b50aa219fc3e187b90c6a243c1a6887506b60dea974c63f06a64ba497dcc1925f33ccc97bc86d1e6e4bd62a887c2a5e70d4c51f8a3b0e4a1c7496e890f10ea3e941bd8bb106b60d7460c82a525e21ee431a834ca5e3164c96d81b906194bae63d92e725d62dbc977c64d1ddd4bae63d8d491dde3a7c3258c55019605449758293233205ec976c34704a14bae1b782171ea20b1c12852e9854a46646a48e9f1ea60a4a973c35325cb4b74971c90f10ea0ca2970c64d1d81466e1a9831d065221b479b8551233631ec1a9855125c21f0c3268b6ea5c331ec1a985510f86192c62a80cb02a20b3496fc25304a2085c14952dd8dfe15443e052db8eae1d842c952d9816e08ca96bc07b01ed4b0e9618b1d01060dd44378827028e0514085812305b20a9460c52d584c6214443552d382960b52967c69b0d42164a965d2d302a143fe15290fea5870a340bd86e90822082295fca3f147649ec961469d8c360d4c51f8a3b063a0c6458e8c1901060d741ba886d10e221bc4238f371032209c0a2812318d2146c34e863f0cc22dbc3e287a10eaa1d7c32f8c55259e02dc965920d17611f1637f87be8cc318fc51f8a3b0cc219b43398c550aa61f1437f87a10eaa1d7c2c9469d8a360d4c18c8c1906ba0dd4438881910d62184428831d0c364afc3d087350eaa1d7c34e52bf8a360d4c18c8c1906ba0dd44388819257d4b4e05680eea5a3126437352c589ea186c1a98a3f14764b143d587a1063a0c641ba8735163a3064435886d10e2020c4288861108e206427e8c690eaa1d7c34e863f0cbe31549678593259619845d88b6f016e4742967c5b30cda2dbc05b80f708fa4b361d98416a59728fc51d865f18aa49ec2c986610c662dbc05b80ef01ee033c23e84768d3b2c7430d869d17620664174833b2453097c34492c28d3b186c51f8a3b0d3a164c91492c716dd48a658e861b0d521b7c23e849b24524b2605b8c54a583186c7ea86e918aa11f496052c78512061c10b824ca58b13d430d8353147e28ec37f87250e3a13f42a88c6906ea21b44388f3710321f1431f92bf0f521d7c2c9869b2587126436f469d8d3a087c37086df226a0a2c144847d18aa2c745b792c1816e48a295fc71d0e4a186c51f8a3b063a0b443c88b1d02a2) (ReplayFast.packedGroup 6 0x3cd4a088083284e273c04c8dd4a6af2fec1f38481028e506c60149cf939e4b0e5c7917d28462e8a4e7c61b01064b7496189cf13961264a118c0d0abe1f6c39a87a709ea051c085935105ba0b640c288df06820a9c9b59356a58706649615427a66e0d4c1ba886d1e6e37549758e83284e50a694c8baca84f0664a12d2991829504699b835306ea21ac79a81c510da3cdc57b917d16224e34a1180992821508e30d851b09320ecc20f8417007e024403380e328434054276541fa3ea3e040df807309e1505e0e08575073d071615887e101324cdc1a9837510e221140e2941701064a745d88c19187a06640ea8db7234e3e040e081bf23da485c6df857500120e8c1e58dbca82b020c0428afc838b0ac43f08099266e0d4c1ba8871108a5054a0b80830389506e0859350838b506c5d88c19187a06640ea8cb31b7207148d381c1037e47b46f485750012485c1e583a31bc150767c091ed08f1506e3da837327963f6c1608db90daa50666da81cd1be9505e94e8b1ca82b0ac43f080992822504e0418dd4a8232bf4a07c0851ba950361ae8374a8170dcc13c5409854e03f416a53bda77a305aa03c49b010a30f2a02c3530f81500e3b687e4a8031a943f253ff8e4645a27c4c23d069921a63548f88909b21342408868a7fb19c494f53fb893a3b9a9fcce0f01ce388a9fbc74123b54fd6243868f0d8d0ba617487d8a7e7126421053f181823d7a9c7d38f04594fbe0738dd4a7db305c9de92eb1d054fae30d841ea7d3193c62953e7815a02dc0a8855718a54f96392818305b94f8e3398252a7c3108c22d92bf228948862409220a7bf17cc3c553dd890e314a9edd2b324be48329ecc3b308314f5e062936aa7ab0d3422793d38c724c829e8cf571f8d4f3e0c082d4a79b05b416b47eb86e23d5c2c990ab0d660a1213cc7eb04f21f8a9e5c373234e1fac3f153c9842a1a2c13153c7868609429e2c7b50f6632029e1c6a50fd14f067c18c80a77f19bc3e653bd963606645d753bb8c421eaa9dcc3b308f14ede2ab8c550caa02dc220c481072611028c8c341068e46429dac47921260a129d7c6a9275d4ece29c853f08b54d0e072934325614ec6436837aa75f039490b53ad82d64d629d5cb1723362c1a9d4c43b1d954d8635b9360a74f11f407a53a58f72086c1a653a3830e1c9416b4869872621a422053a18aae4e1a954d2a904bd4e7e3fe80f4a73b019404a529b851a05ec94d535181964d429cdc17b04a14e6630e828ea72f0a5c15382eb272b0464227936b81c64daa94dc2d505ba4a6c37f863f0f7d4e4e30e828d02f60802957d2170846038c95742e9867609641745391854e3d42855c0e1215545d6384851122e9486e08a921aa71f05b416a538da5322c623f0c49b253a1f829c5c08f04094e262ab9340a5a70b5c11b8e9e847b08f496953858cda061c128538180e6070a9bbc72905b14b9608981150049479e012811503160b527dfc86d06511f8685d91e709364ddc7df8fdb25464b949bd8353266e0dec4368f371d3e0a4c3f092e9a5ba46623f0c7e10bba4e1415487b51ed20d4c99b837b10da3cdc8cd87b5270e4ba42ab86310cf24e029c3d29918a14e161a9933727070dec4368f3726394b969bd82a506a63a7c14992e523314e067ab8592a6ff31dc5d592fba5f63e927dfc49b1f7e3f6a9bec4a90a894dae06e80248fd7071c3f5806f089d4d5628d92869f7f4ddc85d91e71f7e126a13cc2790fd601cc0ac530d824605027dfcfbf0af615f42bb86170e4a4d54986875b0eba13d49b5937b85223a7a9b5d33706a60f140c3937305ba042c9b5837b10da3cdc8cd8e9f052607241118e6f029621fc12885b31da14dae5d58c6318263e94091936aa6f3066473c4fbf8f6a0dcc9518f691f7e17743ad875d0d56403c2c98023139e283c09a81231ca94dde7c1849aa6eb0d1c87a41ad835a02341025373868e0b5a9b8c2a90df94dbe16b82d9008e06429b6c981130a164a9b5c14126d320a443953679446289c2c953658c9a2d5a9b1cc4f25822da29b0c3710fc64d7e10b80e525623e2c7c78284a6bb318c8cd8c46a6b710a431e5359854e00929abc15921ce04d403a841aa6ab1c943d153538a221e1a9a8c55702a14d3e0568150a69b1bfc16d53138ed64c4a9a5c21d00491ff63fe8872a177126c8f3929d21754d26212842704414d1e10e8284a68b0dc43da876b0ece43d67b490f50699447e021911ea66f0d7c99b534384fe04640cb82eca6834cfc960832918a24bee97d886ca67f0d4c5b58b43267b0d7499dc81b25314ce657392c1160d20ae41588fca66f0d745c7533585520d32999d2ed05b54cc61a68f690436164a997c083163144a67ab901085830b04894532d803604d2995c67f0b621c2476246f78dee164a994c0cf264f04640ac532580ca113a975c069037d42ee1a992eb21754c8e0748e0ea5eb18fc97a531f82a20b0c7a850bb86a642ec98f832910da3cdc7c182911d824c74326918116d54c860538220a63f0ca44368f37263a4ba41a9919b2302314298ec353230231da98bc2c1069942ee18e8319262e0a547c1931d052a2c5c6098bab033242ea98ecec10c9a4a8c3ad879716c213f475b531ba33615ac5ab53198246318a98bc31d06323e0c14993150aae032c0a882cd04a542ee73e90bb25454c561948871108a)))) (q (q (ReplayFast.packedGroup 6 0x42c93e87aa9187304c5fd919b1806230c9a8529b85ca04fa93fc10b24fb13d40a351938e6a1d6c175812326b908f699b835306ea21b479b82b10fc208f483cc085038908f6001933706a60dd44368f371e8205ec7378d491a8e21c440c886b03920ac43f082231baa07ec0f18eed1d0616742e38173105a20c479d880d20f245b47ed92a306e6047c2ee8f69068e086c969823d04764dfc16a88c52336053490a9386a2db31ec63f85f31879047e43087af25460dcc39a834d052e047c432507998262fec2f98c14823f0bac08c811f089e0694067821301de03d40179427017d3d560e280851b8d3d06001832910de209c4368f3705621f8404c829306a63a6474dc0831b8d3a669d58afd26a20214461c10b118537e60018293065221b479b835311d64bd498a48eba6a2032c166824a90d30dbc7a848338cda4b1a38cc7c30a4e154c3ed8c030e82314232cc353065221b479b856e8007000c2b8c289042e0a822b7d2f504990a861b7886884af031412540038d76088c1588003146e095c15081c902f60a3418e861d27260824034877d1cca3a542ce8173106220cc7cb88d711d6233c2fd856f0ae216fc2e185c10cb21c647c68e9d1d323a5c74d8757251128a61b5830b023204c40a284fd18cd0b0627e8f548543000c58d808304ae2ebc1af832910d621c44378f3510a221844228827253a320415082a506d60c641608c67139f1d8c4e6c131061d0b062af84fd0fb645b40a242a196362ebc9de8c17232630ec04c941683a705b40e94257800631f45d7835f0d76088c158832910d621c479a881904ae07240bd828d05823a7c18b8c170e821f642d18085054207a44e645a38d12371c0f381fd1cfa1b9c12d93a685834a7464042a180f60214101861f1875095e0018baf18fa0ca4437882710e2206443588511636020c12b92b518ce0a8415292ab06d6033c07780f5015a11f4288814702164d440a88c530a7614f4240834d1876082c1d9925924f90a8619293ed1ba9095e0018b1b010631f4194886f0ff2209c9e28c8105420a941b6834d04360b04283825718cd0b061b682a5146e28cc0a3810b0d4a1f9439a93130f0e061c9a642a199024ef419293cb1d05000e1a9800302f60a34160836105420c7430e9393041201a440d8167051a168c94d8f8d022a044c2c1802520224fc2150c2c106c20d4c40d82c106c2000c146817b03920d4c35d82230562168c1508379078a187c4358f35139b39a475e859d02e63e5c46785fd0b8617043ec42c180060a340bd82b10fc20b0418e861d272608240348093018a00ec7af89a7868e0b52160c2b10fc2000c160831702f60a9416a810b06a6168c484890f104e21d47d28b9713470214461c50f028d168e18b8491854a4ba2160c2b10fc20a86001933706a60de44368f37051a066a0ced27f0289066e29281c50a1e3ada001c0030336067418c8083054106761a9819d06c20dec4368f370336000c1608099010614946f9850f03890b061a9836106f621b479b9429078a0d4c1b0837b10da3cdc15286bb04460ac404182a106d617c46598dc7069a0b0411c823b1b6a36846fb802f0b4605e4418889b093237bca1384908be30d4c1b0837b10da3cdc04183c510e220642f8880b86a64aac06780e3110a03bc07a9351284e4e1a2f8c36b01060d4c1b0837b10d621c4422881910da3cdc79a82a50a0a28a45168c650abe1f6c3ee87350b921d14348941b032e096c18a80ef01ea439ca13803b26a23142282c35306c24cea151c06502b10a861528dd51a923a7c1b5834d046e0b5408a8fa121ce0c2a0cec19b00060ac43f08099033a0c64a09419d865221b479b82b10fc202640cd8003010607140ce8257253231fa12bc36d0eda50020cec52304ae067463f42578a3237ca0e2d299187106761b693c28337000c152835312d625a4576835f06f621b479b836b271a0c642a887c10dfe0b5c16c818502264dac0ac812d0296009480891ea80070d4c35d933706ea21ac436887110de3cd442888611e6e2064422888d104e07144e783251bf2020c96180990006268c4d38b8f172e505c0ce850f028e051408582e526a21f645cd8551072612043e187c107de167c3178705118641e2001c0830efa3cdc3d7822305620a844e489cd17f61414a0b819b1e824d5c2f880f501ee096c06882570fba1f6429385330f861f0419f86ed0e9e23b440582a320de000c32180be9e83371c6fa8f410db237bca0884811805505ea1581d48a0b157c28287db028e051408584cd26a2300c2a984810f8603dc21d83ee85431df435d819903aa074ca0b815d0b3a50ac4f182a0a85736e47c081c1037e37a42ba800907960e946f0541da34e5072961c08325860f143be86bb232627244e69423181a157c3ed87dd0e921d14348941b04b603bc07a80ad284e300c2ab8673257d509e2a984390f85506e0ea81d30b3a42ca8c9c3c50efa1aec8be819903aa074c0ae859d282e0a84a118a0c8543506c3ec91930d260a84859541b8e8e1d2c859c7ef2165505e10a869104bd37ee03992189bf34cdc1ba886f104e21ac79a8af722fa2c44a11809915fa0214a0d84f50f3a1e5c0a381451bf237ec08584b705ca4d446f094171b71506e2878df2a823032c2ab90c8939f071499b835306ea21bc4138871108a21b479b886b10c2) (ReplayFast.packedGroup 6 0x28dc74f8d4903620a947a2836b069a045408990110adf04b48d641b1800606c40438c7918fa0ca443787f910d63cd42b78baf06be047c0bd8c1727ee3204951940b0e6a23ac03d82050bd614443c448eb810e000c63c856f175e0d7c194886b1e6a06c463e93f719023a7c437882710c2047c6ea88eb03f6023c77685f3187523ae043856f175e0d7c08f817b146e28cc38c92a305aa1cd49cb41b18006021c63c832910d621442b78baf06be047c0bd8a37146637e4152919927460b5438e8115022623ac03d8085187618841028197036206cc80880250b26030421687b901560d34067836d04ca1a3c6404df98efa021c194886b1e6a15bc08f817b0392305c475807b010a30ec31082051f02502c640917d1cde3bb488e8eda91d71df4001808718f20ca44388819023e05ec0e4822305623a7c6ea8e6f03f6078c7768e830b3a171c0b988311f2e203446785ff078a123407b80f51dce0274017849d085e02fa38cca371466042c08a8113272a04fa2b7c11f09230a1c74f411f8006021c248811f05262c6c0418c79065221c4422856f18fa371c2fa80991d7a07540eb840d0802104c7538eab1d6a18ae2d3803722bd15be1498b1b01060c64282d3bd0a09047e24880871636020c0018c79065221c4422811f18fa0c942fa83691ea636240ea81d71a7232cc315840d080237e42098d5d1ad233346b980310b4e457a08fc0871636000c63c832910de209c438881910d63cd424880830632305c1ae811f22fa319c07292b1023204fc0a2810b09ea4d4462984870a1e03dc61d80ad0766054429c853b206a11ec39a86890fb112460438b1b00060ca443788270106066c6ea92b121ce00fc08c8ed1027e12cc0a2411fa782021e08f821706a6021c1b0856f06f221ac4368f351e6e12440bd8287063a0c5c12688eb0c7e1c62248c08706c20d4c2b7837910de209c4368f3710d63cd4001811f042e124418c8f5f010625ac4b493ab15ee4d44065917d01ca4ac421181151d322c427afd2b1023204fc0a28551096a1f02248c003010e0d841a9856f06f221b479b811f064a3d4c9c6808319664c748cd84909bf3031486b88c902b115be0438361023e0d4c6fc881b050e05ec10b856e9bf30d4c043836100060dec437882710da3cdc08f8df901064eac06580e51c2a039c7144e99815648e26fcd2dd1dea4ac408c813f118712d40a2465989623b42248d38726a2045487392b085870d849c14087823e085c043817b050e1962043c49105621f8408f835300060264194886d10de3cdc41380870586466c74c80831f06315465980cb0aae0dbc98f42c386320ca44368f3710d621841a98c7b18261ed41b8835d1ea20a5c161935123264292043c49100060ca4437882710da3cdc15887e10132047c1a983251ea6071474c80871965124615887e1023e085c001849102f60a1c1268f5f019603147f385a90cfa1ee42c4858b0afe18c431191911ea246641b892f289234b8c00182b10fc202641a9832910de209ca098e98847b020c9d5411f86a6000c08f836106f621ac436887110de3cd444e8f371032209c11e8491063a0c5c98e919b274250a434791b70fb2149c29787c30c7e37e40e28085091a230c07b8741015a31440a892150a1e47226fcd1b70a4e1f0c31f919b1bf24b246014df9a3361a3c8db87d90a4e1d043e18c510c7e4b22248c23d06a6047c001836106f621b479b886b10a21ebc149849106323d0483c80831bf22bb457b820b0d1e4aa283ccf412336371c9758e7d20f24d444758115110a0d0c87382a2a0f34eac5cd819918053d0658b8bab18263a6e04181990a0b371c9758e7c8923047c0018293047a0d4c1b0837b10de209c4368f37064a124474c80991d3512461a9836106f621b479b84910a0a202e041938c8a0b0d4c1b0837b10e220644368f3710d63cd46e3880b0a0a2eb463285f18abe46da248cb171756020c2f88dc6847b0d4c08f800306c20dec4368f3703361244001811f033605ec0e4835306c20dec438881910da3cdc4358f3504460ac47378f410efa08f483c807d00fe02140b88b97186e2fec416868f236e466c8be8fed075a3bcc2938c2508463b6c23287c30196155c31f8458a0f33a7c0e48dd503f6078c7768e830b3a171c0b988311f2e203446785ff0bf6466c24680f701ea00bc04e80be847b1df473781c9078a188411e82051dda3e042ce8edb224205ca7a0c35306c20dec4368f371e820714292850f1dd13d060bd8e6f04460ac411e8dd506a60d841bd886d1e6e4c748cd9387092a032c77380ed1c2908f61e28e9f03920d4c1b0837b10da3cdc0fd81e31dda3a0c2ce85c702e63e5c46792990bfd066e1498e9e823f3d0408f82a5062e4b9c8cc411fa66e0d4c1ba886d1e6e3d0415887e1023e3a7c18e819a823f4cdc1a9837510da3cdc7a0817b03920ac43f0823d063a07e40fb81e120f2000c1a9837510da3cdc437882710e2206443582b10fc21ebc11188c31bea32cc6588db51b7216748b685c702e620b44188f3b101a047c105886505c207147a4c50f028908f699b800306a60dd4437882710da3cdc7a0817b05621f8411e92c324fa01eca0380850f6a30dc4f089e523360dcc6128279069a032c10282a91e92186430692c78cce164a93ec17b24f94b0e96e9372a4fb4b746ea82dd03f6)) (q (ReplayFast.packedGroup 6 0x3ba424b842326d6484a29ad429146e28cc2b58003223a14d42ab91b30a6a28dc51980032187031c0a5855728364894a21815702a6411c8614535946e28cc1b386ff0006314c05b91cf0a6a1b9431f93da8a6b153c23e849918760214287839301ee205c447889d087e14d425c538f815a052c9c75429800615ac88e86ff28ad46ce0a881150226510a88ec6ff16da0d4c8d98fa48ad72ebc5d8945b0ad515be1b5856e8ad7000c5948351237a21b479b9429223a15ac5d5511d80062ca49608b9b0aae0d448de8871103221b479b886b1e6a447405685510f864eee31f928ca23b38540a5945d05b2033c0a982a501de2e3c03d8083010a45f488e8b971746146c9dd5229854a48a2a2ec9a9134a052c06380c305b20d041528b8f22fa2e8c91c8158a8b7000c37f9458a79b211c9e6833ea05332048148c54a8b32ebc5948bb128af0d448de91b38aa246caa2ac2d7069a05b4105822ea8a72ebc9708baaa8a30b5c2da936ea89f020c58d544d8a1e0e4c25c8535087948968e784970dbe186c912544b8aaa19bc3e753f38c3e4fcaa1bd4370f854aa61b38851255146f61b0837a834306840cf91bc85d30d8c79a886105d22192a24c20d04594f3614b93cd0459511e0328090a88b020c09f5399884623ea372c6e527321b7aa21d36b2835273615289cca8830d9c3478262a87f020c576543d8fda05daa1bc5270fb9506e90b91cf8e4a1c74967502986b2473c81492d8a7d704c40ac50a7a59e485a6d2c5e30ee5239e1b18367183102a62a180a90852453a307c49927d501660768da48007000c02c9168892304640a0427982e22eb20d8cc7702e314440a34059800601640b8836f214d05c60d8849100b3000c94880030e4e1c7c3918559036205ec3d9943702e20c5c16882c502a202b402c837304f23da49d282391eae164c194887110de20643fc860f0a22239a975c3b909e1239e00187b30ab23d5c1b98f690dfe50fc3c3460f98ee314424380f700f60214101860f18710166a1b80030e4e15640b882d102a203141d381b1062e1c8c37f817b0392088c90790a70c7e091c0aa815711ce39a47538e371ca2388ca20815d070249c401b805901f24baa0b8c003287a50dc0d8817b0392088c1588e9f1cde091ca0d8e1502ae00bc714817101d2039c4168ee71baa3fb424e81e307f60f14741900d1db551065c7832923420922473cc77175a314463f84870d1e239c194543f8e6a44a43f1543da41e000aa1bc003282f19c49074f519ea22eb29c1c217050e0932471c48706ce1a3c47151298d56505a73dd09308f5399e5768b17160e4fd458e4db19b62399c73d8dc49cc3033c0794db19b62073c0e88e609f1304b40939128836306c400193ff064a0dac8534f5184922e3a0d8c1b100063e24a1e828928350b4e0dd8284837b48bc01281bd025a4d72124cbb10a2250da0d8d43d00061ecc7c48f511ed2156412482cb059205447ab87b30ab20b4c332821728564e4485581b1245e06ec13d4f8986de50f2169c2d31f120d1c164824c85a7094c1698150849315643d987cf287e0d1c124938305b909261638248a87f0d3411f82d6a87b000c0cdd20f0ce2066aa1dc7b325463f6c2ee93d091cf239c438543981ce36eaa1bc7410f0d09261248150a86b1774279543386c64fda853c7b30ab245a490782d1058a429c0a8543185a20542151d0e705460242a17cdc71cfa072c7344db19b6207346db542d82324ac2a15c18504ad506e94887b32835509e0a9847aa83715648b4920f0cca091c48082cb02a150662f086b8a82f1ac491754018bb618921fcc3f908f54fc606080aa9de71a3c77953ed876a11e29e5c4a50eaa1c749b8535ba3724d6c2c953c99872125c21192c2a7831adc14253aba1ce32ca9d3c2a90ee54e5e0728284a72b305439f8c0ca707052c1254de38796378a9bfc47109e14d76152830aa64b019c99252f59b8e01947114e9981063a6497a5357826e33d29a6cdc7263f38dc09b8e50a62b04e472852f5833236da975c0d10fd938869fc8dc69bfb4dac0ac4da39b4637f40768e20a5d314ec23d4d9d9b4636740748dc0a5cf108c23d52d38a8611ea85ac4750e5a42d2964c74122e94b0e1d98472a51f1ca416d527da83236e2915c34d0a8602aa037c5e500de070a8e4d3ef1c2946b62eb8772a3274a5c94787e8a3230d9c8cf515f858e0d32890c20b04c544766ea8e55010a048c09d8afd1622146c7745101892a2c1a861c2a7021215041a65079830a045416a41b1818a06c27f3c06702693d7e2ee90530ee5141658d80830a093d160398fd29d33019c1514df980ce430a475c00d026920ae0dc827c8363052c060935905a9047e3c3882b028d046e104820100d2406a043c0692201000e0d88003010e31e408f831d065221ac79a8317182e0d7463e811b19021d049fb87d9175e1a2410b836f01ca47da08dcf83010e23ac03f807d0006047c0d8831d1fb61a24951873506e631e4194886f0ff2209c435886110a20c5c60b835d18fa05ec51a8a3102362eba386c5eb0d91046e288922b0f0e1e2437f870d0bda046c1758141052e1fce08582da8237046408d8159019e4f24131857304261fca475c1b10006021c63c811f063a0ca4437882710e2206463e871926a2314c24380f5019e113c08c8511028906c608f8003010e) (q (ReplayFast.packedGroup 6 0x483ca1d86311fb503460018b2906a202a42ac87b303422ec41b0837510e2206406882a5062e0c641b58aed175a0d3404192b517464fac06780a701de03d411080ad016e11f431d863508b22e6a068c1a100062ca41a88bb106c20dd443787f901522e3c068831d175a09248b440d1834202a49ff83248153068400180a9062e0c641b580d116da2ebc58d8c7d06be0d44041837510e221bc40c882702e203bc06793eb18ce4c440ac40d1800606840548317051e0c64194886d1e6e0c04068880b1b8d0346194886d1e6e0c6496093a106d60c5c6db82a2815302a40e284af0342000c5b68351266e0dd460b886b064a502c0688cb116da0d445d7820d033d03460018cb101a1067e42883730f6a3f6c69a8d370d1221941318297019e0d3487893f881a3000c5b6835106ea21ac437882701a105c60018b6d27ce042c0b840d190a22ebc0018b6d041a28d451881c903420ac47ed8dc71a6a39f469b868903e207f4432819f04c61c647348ebd053e034471b859d006650f2257c1a1038a02a43e88003056242ec25790f906b24cdc1ba938910da3cdc588800319612c467aa8b111b6f045401c815099634a741484b11a64a024a2d1c557243514163f187b5255d12be5948bad06b24cdc99d41c58152502c1b9800303420c7414781c516da2ebc58d93bd182e020c74c8db7110a42249f38e02838b000c0d0831d051e02a43e882b121764bea054c003034212bc192850511ce07145b68c8118fa305c10687b106a20dd495a874110d621c46338f3525522064a1987db0d1231e42998865052e168c0f081f71962021461d8499076602a22d1c6890b46021461d861f25a107162579301095e071497f8c14838b12bc2828b11041a000c47483590f5e239c0d08325038a0a440f081f703d60ca49c4886b10da3cd49548f3722fa1a2465880851faa45e429385330f821f0c43286ff0c7e0a5c16d814b251a4d02658cdb91962096c4328da705c2054c6d741c58f5e0684192832910d621b44388f3525523cdc40c86890d1e3d04042931d22fa3f548bc85270f8618fc370861f03893f5662893c918c93d0634781a10b464c72588c003267d14160018baf16522ec45d68b8f06b24b22257c00303420c741478505095e000c0d0831d1faa0834473828f0f5e0d649128b1d15ee0dd44358f35255245f43478b111e82508c97dd41525e702646e35225895e000c0d0831d1faa08341479225010623a46e38c030aae4a5407192c5910a42240a852958132125475a8e230e5a03a41db90891c1d489600181a1063a12bc1478e9a9fab0a3c5a18e9b15cd12be5d88b8f065221ac79a917d174606845d78003065221b479b8b2925822e6c18e8aed01060d641478dc70132146c75b9459095e1f0c31f8fd528a518b6378862d0e5145ee3a1917aa427129c2a251cf822a4f3a8d9c6ff26a5092637f8248a32b0df49595161832e4b1288ec621012543e600192fb16d5429e05b92949efb11dc23c84292329273e1b589ce9ea327d44fc80249353157c3a6917d09fa128409184d28ddf125c396456b9eae155c4fc453583b2458416a42598ab2483c1b98fdb1ed218c4a1d41a1800606849bd41d985aa16e416c41a1a53a000c0d0920f0c7e07645d88b6f06be4acc4368847241a02dc62a93bf26f50766001937b03424efc8b4871f0e461bfc907800304b2076400e800f130227d406680b71c2907663d985591eae000c907863f06c24efc8b4871f0e461bfc2d892cf1d3e1b6c29a92b310da211c90680ad016e054462882cb0a220764054453596d60ca495a851110de2d840ec87f908f211cc3c381530a7e1cd4279425986c226944d48b29175a48c495992b50a2221bc74f8ee917461fe414786d10db214941dc87871ea206cc39a85e883b3411477440a988f211cc0ab80a88343000c158856b0a6a0684640849b26f6000c5b7820d06be30f41a987af00062dbc1ba886d108e223c0ec92d9276e02b462a8151092e4a3494986008343000c9bd856b06ce1ec429a800304b208341a881a10dde0d4410683670f6246f4960886b10da211c79b8f7d052e351c4324f7d86a23df49c341a1800609641a8820d06ce1ec40d086ef946628dc1ba886d108e076405680b727ce314c08a8113029a125c7be936b215a0aa485341d9908e4f341168cbb02da43e20d0c351041a0d9c3d88003237a4b04435886d1e6a211c77a8e9f1a8e0a3c19f93cd0392187414b81630dde02bc05987a31dda0b5c7be87350b3207644fb911d0fb23a0c14f869103413df62ab82d7271e05b47be928ca23b2c1c601861d0f461cd43b187db0abe311a814c075026909665b68353237a21ac4368f3704b20c0694c8b6a84b30d9c79a8981130a1ec412c8e9f1a8e0a3c19f861d052e1e8c16b82d90e6a011c0ec81130fb23a0c9b5825b1c5109661b38f350f62082c19d833d1a923a7c147861d0f461cd43ec82e904b22d0c1808e828a6b15ac001911d056214d4640849b236640a41488c7b25e64b828d9cc3d18fe1464861c5251dd140a637f80030ad6447410685352052155c51f8a3b236614d42b58003223a1bfc1069029147e28ec861453580064dec001856b223a50a41a88a3714660d9c3d8820d0a6a31f419492b51a92351c435886d18ce21944238297271e385405b93e70a22314c08a8113029a) (ReplayFast.packedGroup 6 0xc641528f411b56062c008896b0122504a6d5c00f1ed225a40488083192d369e1378158831702a415283191e820da4001880b11ce4dbc0c582d90226052c7aa4da1910a32ca4f2c7b521363f6a359c2a506d2202c0dc82670602164a0b9cb6b0a223ba20b8c369144e288c97840b38caa313a033c0010152000c0598b6d182e0d741a8837510d63cd40338085187605cc0b886b3190203946d54171816602a40008067289e0a2c63c800316da0d4460b835d06ea21c43fd881910da211c1b78c5302e2193c24390a7016e08cc36380cf13c3082c34491f682e702cc0008067010a02a4a27828b00062db41a88c17063a05c42d1922b06ba0dd44358f35190245f46d3417198f22db462986830c9e3bba033c00316da0d4460b835d06ea21bc4138871103221ac79a80a900ce31f40b880f701de033c0b98c79118612346298c3b0d6636ac640417381ee31f40b993af18a505ce2408c3b2562436c08c930f18cd019e0018b6d06a2305c1ae837510e220640548173052a31e418e88c318a628cc6ea8d4903da019a461c487016e03da0b9c0a905164ebc58d800316da02a462980b7244203bc61d80cf25621aa482f40b3800202a415888c3016605cc194886b10da3cd479b8da10d66501c4f08c15010a4ad45fd8c0d092a0ecc072872c8d67168c217836f0f6a4a8c7ed8f690ad63a5c13586b3089e3d2418092390eed278600088c301660d740548173065221ac79a886d1e6e36842d182b1280e45f404280e525623d246d58c2f13ca278491c4dab884645f424a84770e5a1a241d987d90e8231926d3c36f252936861a9800305621a0c9b1919b16ae300c628864d010a1f0c7778c250a4e45e485d41738152000c14591b28167230c194886d1e6e509400080a9244a0a2c194886d1e6e072412a80030562486c919906d03c207e40fb81eb1b4e36e46fa8db500b6171c2ce81a510763e5c0b98177016600cc6d0814b1b5548ce001800101524894145832910da3cdc90d836f1baa35240f68f6900cf168c21780e525623d2403394090ad6009290dc3530d06486c9b181f723364d946fb5225800202a44618003052a4ebc00193409187000405480030562230c145922524fe02145fd92330fc149fe00088c3063a02a4145922506a60d741bd886d1e6e4b7493f842f06de0ac495794070fc21ed414192a31fb63da42b586ad20e6147430c87aaa55f0d4c1ae837b10da3cdc93f85a310d63cd4054836f22fa021494acd491ed2352421780e525623d24714856b247203ac97c8c2ea4ff0d4c001931b26c5489600088c3244a000c054828b24663e0c60c523398262d0c326835325ee46f2912c001244a230a74bc36f04d23a5a915c0e52562108c35b90a508ee4b9c24a90a0a44b0d4c1ae837b10da21bc79b882725ba0c746ea81fb03da1eac93f82dca4371a0c1a9936306ba0dec4368f3723364bbc5ab4e979d2e0d32461c0a90006000414a88c323674ebc04193389187000c00088c3052941b62d1836f04d23a5c4648cb306993d2610e80c320f5230e054800301ca4ac49d786a90232417c4618329258221bc61288271e91230e0018ae716ae0d4c194855310da21bc79b88270f82230ca22505fa846126423b84790a7610ac814800d022603340a841e781062c5a068c3b32841000674f8001062e0c64068944f25fe4cba068ce9f0002000c18b80a906d2371c07292b120be0a8c94a90d7007a00fc3418e0f1cd23a9c760822b08762d5a000c0a901a200040f38c171f06000c5b6835d256621ac4308f3518fa02a415894070e821f643449342854318fc344943683cf034474f800100060ca44368f3706a602a41b78d391ed20c9407292b11c464fe4075814f02963ad47ab8e3703ce0a84960906d0b46125406192390a4604f475b506d8d064b8462742a196d202148cd8b4f092a2d5a0f3d3af05421aa47ea8347043e07a40ed86e105b616c434240019d3e034419281c901520ac46e381e703e207f473e8e691d7a171c2ce825501ca388c02d81a5107620f47cb881502ee000406c4fd581ca3f5231dc0cf215603bc089934e81a3000c74f831d015241b4a2780d106de039431d820b11d2388c07591019d6a43e6a0a8083220141b674f80a91b8e4ac418e809906de054c03390e721ae388c12c8885001a00f470780e9068e054409a82db1d6a14e428d879107f613aa82fd3af0542039495886a9043e09fc7d9915b0dc215d43424fd58d5209fa7aac025215608749154f41825a46fa74cc5b10cfd3a5e153834902d610bc2d1856b2155062e08a818b05b938361bf87dc837736dc08a8113215648cc13f81bb0049380e10e91ea9b6f05a40b3827c9b473a5c732822b1c1536762da867e9963202c16b818326cd2c460d7827e91cf0a94392871d25e1202e3dc905e8d5f1abc35a85928e3304b409380248c770394958825900e609ea257c70916310c063db933484b30a0413d85e120d90716a2790bb282903460418ae6815302a43d9825901a106867b4819e81a302a400187b303420344152836b038a0d3214fcd9d1b46039c0758e0c8493033c9f541c58ab2483c8b490472861034606881c511ce02a42ac81a1241e45a431f82d102a202b49ed41c5838a02a40018b6f16d62d0c194874110de1fe48d99168838b4ffc05440d1815203444d2819f8ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x211c19f82b3045d034e34785f10fb2097c13186c70d8a034c246856c9edf3dbc3189220a6870c6c96d8da0a68311a49f5533f9fbe1cc2059c0b30c964d92059c0b316d14cee38d87caa6730c6c186533582fe0802997c5b50cf91a3634685ed0d914c6e7d28b8ea623147c2709224a61f0a6497b530d8a0e4c32982c59326261ac43f25301a81a32c443552ff8df6129c1574e0d86c2383291ec2992479447688e81fea5f734e47b452f98b1a008c15752f78e2a15440888f6ca5e30a6465852ef893a11d2970cc031826466c60b52dd9152305a968c287042e03948b552c9869e46f2174c29905d14abe37484690dc14a5671b927f8296383a474c29911d148ee39a87630fb6157c5d1523382ca059c100522588d20562064c17d0192094a7afcbe917022f8c3478bc117ca3b0c3a08f5ea44315d435c4a2f824628ba3efc36710a23cd463c921b0d1e4fac09880cf0fbe065c130521b98f217c4633520b86ce1f6c3ec855f0d1e318a8fbcbad18ee1a3c76142e98f621d041744f5f9ebe3b1a8f3cc81175e305ca198c78a3671d0c7b0516786ba0d8460c50bb8aaa42ea6d3c2011b4e081a888d2b518c543f60dc8284a17719d439087cea137125c36f506d86da500a82fc5550f9a1f2c331867521f93efe0d983109f0f17642c94f558a4e46da7a0c5550cde4a3274bc6f1244e1dca124c68f1e6a21442f8826304922f7273dc1b304093896712916a844f089c15d4e25868e408270fc35d256536d613b93d29b5738540a58e3a9b4f00f49054da18356434c8ff815322d532c6430886504164ac4072811904f60b9e0cb82e6945f0d943a6901922f928ae2d88f8694530aac1a64a0f849a282e02189f98b5e064a133c26721a5279670787331cd1261632691e092d700ec15147df8622423c39a8c670abe1f7a132cdd5110a38ea130c265066a098247dd23b1ec123ae025911091d30dd47ac82ba907f003400a80909047010c89147618d5a4e5460c46ad8d5a31fc3a18c688d5b1d043a68c648c1338446e680e71c4909b61a8822e837b382ca1c8e1e83031ab498240a9838a23ac0664003802209b2000c003015200040de81810f660dbc7b49169241e156438f872704ff03949588f570d5e05cc340863308ee23ec0ddc47b076612720c0d1690e4e1c7c907828b277e060400f8011130a27e406680b71c1d060614587b306de3da42ac923124f606bc30481bb04fe054482087790302080a359c2590d011a9e1a8823284b3039495892ab273106f6000920f22d21c7c3d980a906de3da400187270e4609648b38559037a0b440a880ad041618fc0cf80e52556060c1a88233108e3efa0dec0a900021ecc8b4872706de1c7c391825922ce0874152880b00063da40cf855904d2054408a811304da06f49f58a3f145e4ad45074259800245a43918003064a096414a8e9e84b300048b48723064a000c05493bf22d21c7c90787b306de3da42ac80e525621aa47ab923104b205441658115022606ec7aa86db00ea11e212cc6a904d2071412c463b8c6611ea12cc34706824ed436d82588a6b51443e744af88461a0224dc2d9008e0b5a136cf57215505c67b480e51eae05c487a4269829614d20e2c013001203320cec7751ded062e9f78e2882e74ac4211847b0a8a139447d41718d5e2c42093c4990c0e0ed420d40f98a1e144461c40679cf60a12000c0a90006000403382a506d203e40938317052a05c49e2819d190105c607c8067024e0c6463e80a906d24ad463380e527d5049e0548067054a0da407c880b146e28cc0008f4102e21ed4136834d26ba0c3410e812723ce4c4a0b8c0a900ce0a947a0836901f2202c51b8a3319020d840b881ab2042473c18681530262049c7aa818b0296239c16c41718152019c1528f4101f2000c5b68351146e28cc000944f06ea21bc4138a2904da1acc64b888503b103e6054806706d20a94000800302e60c5c14a817101f21ed40cec6a7069a1f8c13482fd02b105c61b482f91b4d03e60b8806702e60c5c054800100061d840ce832910da21c479b881901f2054c098812703064b040e293a1271a4e1c04185a31e9202440128cb31ead03e60548369054a000c18a80f903064b049d0815904d20d341808d990ee212bc2c193870106168c2c2863a81f30da415282df04aa13149f5826904ea0d346cc8d051b2a346c257805f0b9a06a441f8823024a03e40418da119e906760b8806711d204c40ce81c5947628ac95a8a0a833b000c0b8806702e623a4098818306b21bfc0548369062e0ca44368f370f82149c96093a110de209c4358f35024e054c08c8761056225ac0e28c7f093606724b5c3610fba1a24142834b043a3d5c01285a318a24ad462348e9a56202a23b0c067015204b495841738152019c1528f4102e20da40008173035640848e7830d02a604c409389e50317062c2c785850ee1062e0c587710b1a4d2c180418b8b0617749a3802483072dac5b792b516c105ce000806702e2000c05482a506d23d046d58d4904da0d349ae820b043a04c4093851f02e623a42b58329004a21b42d18f37270d05c603380a90002000c0c5828b06320da415281ab061a1d5c3b0880b02e20b5c16c8cb102ca060c6ce814d0b264db47ab864d1b1d05c618c8369054a0c343ab876110163a64392817125de4db20c5c0a906d2) (ReplayFast.packedGroup 6 0xa5c3018be717820d4c6584603842e0dbc1a7860319624b82108c21106c20ca44358f351d3e0dbc4368f371a6a1ec40008b3d0cc24bc46a38c16842300045f18c13069e0844a06460381964d44125810b02da0ae2133c001013e0a1c59e8267065221b479b86030cc319845f340b381664fa45b646038002027c1438b3d00060ca4437882710da3cdc42b886b10c20d8430181f925ba0a64958811102320af40a082eb0dfe13d49ca48159e6e22a206cc83d102a03626a3c36f1e6e0d843d88b4313c3193407287c30f7e149c296822f13c21f72301c001050e2cf4194886d1e6e215c43583610f62351c96e829910ca22a45b681111b56089415c4267865208464368f37000239ea001c09f00020da410887b30ab245a49078f690c06085c143916b069a0aac3d9800304cd260e1a78351166d1c4e15590208c07483c8b4871b0e420da43d98f690ab209fa13ec36903560c6c12f8da726ea425c13e42678e4206ac18d8da126861d8c30186651b4d084604f831b014300041088e9f06520a1c435886d167a3cd479b80a117ce2cdc32691df04cd0286194886d1e6e21ac79a8e9f050e06ac74182df06c2099c293855f01421c1e633829d82624ac2050c0a10f85099e1b481ab06c246243ee87350d1247fc13381530509028612a8f350b9a068c41e88151a8e1ec432386410c9a260c07282271c520a7402d80d901422192108c1ab1d060b7c1b087b100022f8c63c834f06f221ac4368f350b9a09540d1883b1e6e215c512815f1a8e3a7c1438b690be23f943898707045e084411345f18ca61914064906e8b9b17342e887d8844f057c85181a281930a74383822710c9027e06491690dfe027c000832910da215c2f88b81171e0d3c828c29926c5238e12382908be3027c06491690dfe20dc19488710ff621ac79a8361241e18fc38d87210ab21ecc3be868f0be21b1c36287d908fa12342f58f5711c63b0c31892530d7239f42ef8eab075622f42ce859b1ca239a475388df02a61cb2471c48d090e11f490791690ab20a44123929102a24a0c6238c250a364b3241bc36100022f8c60986c9869e192614c82bb86ea4e34436421586a623c2064c001065221b479b86c90002027c15d832910d621b479b8e7b10de209c43887fb1e6a0d8434791b71d861f6429390530e1a08545f38353233603245ea4215865221ac79a91b70a4e0d8434787d910de209c43887fb10da3cdc3d8834f01924b84954874b0e8e058410582150c9218fc3e193dd0d8d19263be8ec1049e02b4454864881933b0c69c8001085e155c9a880cb084615ac0858e0f0a8a032431f867924a61f0c3638e7d182e03b494d40c98202032408b470d8d1e3b0c59e8f6f1d821c3432688a9166d1c363d88c1716da083495442bb80020ca44368f371cf60ca44368f3700020aec364cb8111522eba15dc32910d63cd44368f370522027c3d880010d1e46dc29382bb17ce2f041a9919b0f864aa45ea863f0416155c06593e104a10aee1b0832910d63cd434787d90e6a46dc29388710ff621b479b829100020d3c15d863f0f861b1c362921b090e12342f58c53187619e428d83b30f424e1c39842bb869e0d84194886b1e6a1a3c3ec91b70a4e21c43fd886d1e6e215c148809f0f621df415d81eb0e1a4b84954874b0e8e0584105821504a202b44548c5311c619263fd8819146a314c243864901ee1b243f7808524ed1c364368f3710d61ec4065825104164aa496e42bb84463bbc38692e105320aec2f586210d92121c2468c248e1b4d440659411021611f438688369cf72f8c41ac8a918f114ce09783bf00f1027e299809e901f0d3c1bd40d3841a034a3efc411093914ce000831b1d3e0c368b4871b0e42483c2ac87b306360a44122823b048e19940a8836b1ed20d341558117002200ec2c9860d1cf5027e18d800106523a7c435886d10ae3cdc04f418b86a61f0a04fc36106363cd429987350522351c0c58297061a18fc12282471cde38543ef809f06a61f0c5c08f5517c5027e79a83610f620d3c432809f101e1f0c29385530fba2e6c3478c4e8fbf0dac3ef8bae901f00bc111842f26a202fc085880f057a20d42d28fea861b0c6c6a4829106d63da41b085331dde0c344e08b8117ce2f8c2f88ef30c962f745ea8131244a47ba186c31b1dde1cd40c5829704460d3c86982bb03ca18840fd8311093a37540a98ee701d638a215dc7350efa3bb43d185970b861bfc15e82bb006622c47cb88cf0bf6414436183c527f5062e1b58d4904720c341878e1503c6054c0c550d38e6a0c6c9a880cb021620dc0f281ef21a6094241bce150aae3bbc39a877d1dda1e8c2cb85c30dfe4ae415f83c5106d14ce77b8763241648ea174cf3505d214cc8bc53958e6a1e829c3c755094a13aa8f7c5570846432406380c324724e1c1a28545094e4dac8f78024a71f1d543af91b8a71b215c9b15389838a421a9c3cdfd02964dee2538109069215127fbc5e31fed3f560d5828b1fa93cae39f8f2aa6df0dac823536d890203da9b2c11124214d8e08882bca6bb08341aa833ea6a71c2c3df4f65802a045a10fc631043e3d92810c31b20414d2e08582bca08f16c43978587055a411a0ddc1bb08ed411e1a69047044205449a3c00b0036045a2b6c51b09390ace062815084bf0c6c30681b3040e080401e8194845f)) (q (ReplayFast.packedGroup 6 0x315437f863f0cca121c34686cb0d8e17ac8b685ef0d121a2c0d181b3076a17a439a876f0f0e141c63441a38b621bfc62a82df147628fc51c8a3d0b263f1c37582ad20de2404088854f11da3b1c27d875083070d7c5f4834f18fe466c3858f4d18aa4e8431f80cb26a2042c15f816d04a20d2c11341738e5e161c2578fde824b0724001800100fa2fa463d8c7f069e0ca44368f3716de05cc64091690dfe483c0928857107a00045f48c7b069e0ca44368f3716de05cc640836f0b6215649e28871103206ac12c8b6f18f63154340821f214d05ce3269352824b01f45b781c9000600045f48c7b065221b41a78c7f17620a44106835f1a7234d469b833f053230641b5825f190215648b49047241d02be12d8e7c80fb07240018001015e01f406cc28725a202861908e9e80fb02840579291241e45a437f85590f66000c00080d91d3e0c8437f80d9000218fc19488710ff603244358f3504460d8416f836b25f63d5c0b98183233e068c09893eb1ca2033c03e8151018a0904514936a80fb0d3c194886f104e21b442b886b10a2088c37f810b250602cc15f8ea706760a6c938882d1042049403e805f04ba09e20d1cba327ea311a0c1cbad27ea31420b9c36b065221c440c8c77222204c49f580cf02e64c7c9654173989e2894510834f065221bc413886d10ae1bfc085928301660afc94a8ea703620a6c05a80b124e201f43f640d9800218fc19488710ff603244368857048e08ec0a8810b01660a5c14c834d01b20dac5c793f5180503661b58c1281932e045f193f517a902ce1a782bc815f000c0598e9f06c20284907832910da211c4358f3522d215643d98001064203240d580d9166e0d4405740d9800602cc74f8001064202843d9855922d2483c06481ab06c20ca4436884710d63cd41a780ae81933a7c000936f064102ce148836100060284907832910d63cd48b485590f6600040598be5233e4ac45ee813101b102ce148836100060284907832910d63cd48b485590f6600040598321019203661b785b125620394094915d10160d34340826b02e503263ba8ef70d5a30548cf8c0c81670d3c1488003065221b4423886b1e6a028490791690ab21ecc1b081ab052202be16f836f04aa18fc2d892b101ca04c40c180af01660bcc40586b281673a0c71485cd0346016c06c40af841e02bc11940a18006000405080b3065234e474f886b10da3cd44288f370192085c1b7834d06420bcc95840c984fa34e4000832105be0dac0648baf0d1e486c76193eb08d211c40678eb51d560984124c48d20550326064835323364e842f882490c7e089a13ec00117c631e41a782c281670d840008287065221ac79a827f04fa0c3405991e718f902ce194886d1e6e21ac79a8287016618fc2f8430d97022f949fb8bc084fb0ca44368f37000209f41b0832910d63cd413f88710ff621b479b885710a20a1c000834f061a18fc2f88baf18fa1a3c90d86c50d8e1f6495584870efe033c629826326a20cec9a545f1869e0d843e18f4d0a4e46dc5d6430d86c20ca44358f3510a20a1c1b580b3146628dc5d7868f24361f6409892ab0e6a033c13182610416065c188831503d60aac9eb825081670d3c194886b1e6a21b479b828723364e8412480cb26a20c340f58251069602ca186cd49016509266288b9b1eaa21da113c0cb26a202ce211854508b604047d140a180060004194886b10da3cd479b80a11d3e09fc059832106c22cf41138be5233e4ac40988bdc81670d8400080b317023d7c59b820d06d60922059cf35061a3b04059870d175e1934594430d94563dbc76291f71d861c2c3478bae816718fc05988a906d628cc51b8baf0d1e486c8f793411d8509fe194886d1e6e4c7463c40a180060ca44368f370002028413ecbe701934a645f240a180060a44050832910d621b479b88611152305c63e8741256204647b040a180060a44064832910d63cd44368001167a089c050425f8c9a3d32113c36906c23cdc3d8822713c20a740c1422798fa467c38340c985220954194886d1e6e215c4358f3500022cf41b087b117c628845128c7918ee2da47a688770ca61914293852d22f246240648c130e7a02840d585f1044e07dc0fc88cf1d1236e404285fc8007000c63d800117d20d3c51d8a3f0cc245a490786ff0e421c6c13f88151762097c94882170cca31542c984870c1a06bc3ef916718320dd4474887102da20641258203015a4b5a12fd20f22d21bfc0008be9069e28ec51f830d0e361c843d9827d04be417a40ac27f241e45a438d87210dfe31ec0008be9069e28ec51f835f06ea21b44238857102a4a443328c550b26121c3ef883da0a230623efc60d06364b6c0d982071d221f7c3d44815a41e18fc8b487210dfe156451d8a3f17d22dbc8e880ad016e054462a810b20be0af412f829918310c368b38649183109fe000830d050e483c8b4871b0e4215643d98a3b04fd0c368b486ff241e15645f4834f17620a441af824706ea0544436810b10ae0af414c830d18311986001821180022fa464081718652027e40a886c8007000404f800304221ecc2ac91690e421c6c330828706de4ac40b8810322b9198690791690e361c842ac87b30c070dbc7b4827e84cf011c12542118006027c1b087b10002099c1948d391a6a21ac43688571e6e0dbc1088217069a) (q (ReplayFast.packedGroup 6 0xb7c0e481e31d0611a42388ee71db640ac1e283cf0a463ba20f1c1e31baa11a40768ee684fb000c3da83731ed203140a782391eae0aac9b5427785be054c184822905fa0d3411c81831d0608ec23282271db612741e2902a8483000400187b506e60a847b4819f050e088c0e492a31fb61774344877d26060a0c3a9940b04ee07ac0fc81f70f2e1e4413e844f019e0ad42e685ef048211a4238841f0be212340918c2e8be337bc09d8f1e84832e3c60b931b061a4cdc435824110a244822f7d3191825173672f8e5b1b5e39747238e450b3200ac1f684fb8b8e49bc2ff427d80060dcc98180010f6a3da40cf92a31fb61a2439a811902a608a41a68239047609ac113830d05e609f43258b9b17aa0d7c1a988fa895f2e6c06c8bd4861b305c10a8c02844f155c113426b84d6304a179cbe7175e0d7c161c34f11f509ae63c835304d509de00182a1050e4c0ca05800104ee0b0c17982050c32000c22792a30ea61ed41b98f691fb61774355846923264d9c2b584871dcd0bce951875326061ed41b98f6902fe08dc1a692f923250ad623782b48587000c13b844f05420a1c981940b0efa07247ed81ed03f611a42388e831dda39bc76d8ee70b8e16741e890df0bfd00be01783d1223622c215ac14f04721514083821e84ef000c15082872606502c951875306e60a0c00087b51ed23f6c2ee8229069a4e9411b8277040a1864839900f004604d213bc00325460a841b9800104521ed411c815326060a0c9928f9f1fce00340498183080e104413b42a385fa0c82114c30304510a86984800284ff1d4c839900f004204d213ecdf71c3a039c7174279a39238a20c1c1831c5109de7688e3b09663ba2135cbe304cb0d7447d42619bea37bc3618df684bf3d5c37b854484b311c4234841684833da41a6825125f219e4963423d8cee1c843e442298206087a0f3c21103cd087e37c82ae84231ed417a82fd069a09dc22741e78f6a0bd417e93d4836314e481a41a38b621cc2092c37f22f903661a988a901a73d2c48240c98c161072001c0c918f6000c58e80d301b21ecc948916918aa1bfc243800117d20d3c0418111024a2ec410b836f069a0a5c15e885b10ba206441480f5265204fa092c00117d204442a7834f06be0dd4436887110ae227440c80b3242203d414c8c69019e4aac60c40d981920842069c0c900062c740008be916de05bc14a80d301b239a2069cbe9163a2dbc0b78c7b130a3202064c001024a2f8c0018af1137a034c0d187b325222f542438559241e18fc3328677065221c43fd919d01922f9410b836f267608a41a641a3800204945f1800315e2034c5f3836106a60dec041886d1e6e466c5ea81e70526087c0d8412581a600040d187b30ab245a490785b10cca049410b836f069a3da437a822986de4ac40728f570206164c35790fd055d04960d1920f0c7e000c06991690ab24a443d9800105263d5c092820f06d608a46e3943f06c20d3c1bd868f10e23b0c3fd90532512399c36281cf1cf908a6151896b056504961498001024a08961938e9e8347000c069800103460894114944f06c20d3c1bd886d1e6e08f2114c36f042e4ac4120831f1a9237541a682a312d6040c01e8e3b22ba08a2120d2b106de085c1208cb3069a0bcc6ea4241a56204b4072836f042e0a8c4b590d70022003c01e815104a214f41a682ad05e60bfc14286af0b620994114ce6f056e3bd2112c1a30006034c2178225289e0d841a7837b10d621b479a8f3701ca108c87c9411054211da112c0d30346000c00081e78aae4d44217836f042e4ac4072842312d603f4659834d1ed2089c2b585450df619e415786af05fe0a120d1c1a30006034c000829303ce087e1b5820f863e3a7a0f3c2930362079c6e3944f287e0d3c34788f101062c1a0f3c2a312d6031401e8e3704a639a412582b70c6a239476241b1885e032c9a88e0f12d6371c0769100834705c463c41839c2a03a47734125944645a4390920f0cca156499d85930dfe0d841a7837510de209c436889d2522313c41b92db0a9e079c0889211028e04fc63184f502320ef427840d3800600041b0829501a62f8c5788b37256621c440c818317ce15648b4920f01b239a409285b10002270438d8e9f0f363af40e681d10bee39f44618bcb24a62f5424a8ec30d823ad20c1c36100022cdc959886d1e6e4c2a069c0030002034c0c1855922d204949074183869e0d841bd886d1e6e0a543d88001106a060c5b5918116d9034e1a7800306c20dec43887fb10d60a5400081a30ab245a490780d90e421c6c73480d315ce3a7c3cd8ebd039a074473e8dc700d24b12069c1b10c7e1df414a8d3902de034c3018aec81a7214479a87b10d1e083495480d283632c5c0b78b6883470d3c1b0837b10da3cdc14a87b1000220d40c188a916d9060e69a8183163605bc73491e113ca45c48b782291d8a38dc15a833e83073cdc69a864d23c21efc15b822f1c6e089493f41739eca2212092c5b102e503668b8818f0f9101f6442803b1ec9000e00081c90006049406c81c9024a000c03e8c7b1762068c0008be918320a64194886d1e6e215c1a78183190215648b4920f0dfe0c8415e8e9f0216091c0a841a383920494001800100fa2fa463d832910de1fe443887fb10da3cdc44e885718fe0dac0c193c5190215649489169241e) (ReplayFast.packedGroup 6 0xa672387950bae1e4c7748659005207946ea92811db60f3c77381fb1d3d07961e283d71db6428472a40298cb21e5472380291baa00fc92540298f261e547748e550cb21e540148edb07e64282014c79503ca00a474141e58f2a3e3c0f28e9e805319643ca85d7100200a4445900c8053015c40881531c523a7c22e8ee701d600a470a88f51cde07bc73d48f58056498a05dc243221500a6075802911ea02740e481cb1cde442c93582231dde10e405d445d880a117470a81c911e9395609d8e549cf7090c88f41fb882607ea733c5d3201507ee0fd910c9c7f3c2c79484b71c7d397601b81788cb31e543c686589c9b0d842af91f911c9391e3c687950b5a19663c98ee90cb23bd25b5c55d16d64622722ce45156611fc55f4e45891612146134e3b8a2a2d3271ac489091e2ab2717c34f0c9a4af2713c17b266528be14c8a2e944f15741a98a268a570d4c29592ac9c3b23e4a024e1786a619348d492b29c271c8c3e74e098d8e1fec45c4e0386f209fe13f88729bef156c27f856295db22a438a91c080df01bc5764df1863a4e4a6f2c36f26bd376e01991389b8f037c701483980c620e26e2c559257536fe1aa91c69b7b15347c24db9a5ca4eb416d4dafa08a41526d5c35d23a52ca62ae8b290ac5351e26f8d46972b0d841af835d1729369e6ed83dd1be11bae92886eb084136862a184769a8f01d41e14d378bce164a658c51516a531ee28a8501155d2eb65d68c7b07b20f947504c7f9b920f2c6e54c7b9d4a0f347544c799d9e0f3476b4c77a19a412c89b4c4f8e4a313a631c6390741313e0c385bc981b164c10d935a97c715747e74bad9b8a36f41e58dbe975715d41e14b6b8b9a24625b4c15524312ca68d188b2962f15748c44aed9f1e42548fa4ab586820b5a51fd1a703860dac0968158947315741b083511f9d28a62ae8a2786c23f3a511c567144311141944a158036003406648f182ca23c24f2c3611f7927862a18472930b4c84914496b810a051242ec3b50bd11cf64b5873d10ba224a4b5cab5157248b454f493187ca3c0247dc93508fe24c2289cb230a262c12478c169049923a64748ddb07963792474c3d907ca3bea472c3532379230e2da868491272b1423f8ab885ef4b949d682f690bb11fc9168aa090b71214245883d8a2e30a241bc549245920d6194855d25411cf639e8ab490530d842464821865212e440ac89310e518e602586388fdb142c27b8a148fc348bc3e747df8aba4a923dfc55508a50aa6153834905524df216cd3ad05b20b5c0b292e48ea3155c22946c582ca1b1239ec47f15810e8e1d1800f0b2518a62ba86288e1b15342a58ac28e0f4ea477046f78a1614244f446f5864a0b72375d25b074d1b160b381fe8d6716cc1cf46ad88762d32346c03d27391a2e3da82a521d119860a981088ca7145c28a8b008c73011402493328c3317042fe44e389c64502301c35106a626322fbc54d280917c62458c2a8bdf3da49ac834c8b9b228c2b2456b8ce6125ca0844af8a7611ca246c353235d115e94c835310350c3679b88ae85ef0544012853902110bd629f847a85e7145c87b42b585b21bc40ec42a19c9a370c09b8e3484ff228c2b3427d86a20d4c53e42778a2a021424583ee84d74e7c19441d983b24dda130ce271b9e039c709401380264cb212cc36104af0dfc8cf4249a52e417a120c36f2601079e0f38158847316c4340418fa216063c3998456846f1bfc3e542298ab24f42113c63f282108462dc872a841f1c243878be683e316e439841e784520d320c1c0e71c31041e00d82ab229900be18e93e48007000c0178001020e0894981820e820f00040178107014207240c141e382fa095a0c1c2df000606840178fdb0d120dcc95187b51d3e084417d82fd05ea39f4227834d019e082c234847104fa3ad41248eaa820f00bc0018fdb03ce113c7288e9f06e61ed434481a103c6041c95187971d6e1e5406787530f6a3da40c1813b1c6e4bd46e3814b007607c4129809304b216cc8c941e780060dcc1419303020e00040d0802f25463f6c2ee86890e6a1ed43e8811904524e941a68217038e078c135827f02fe186410082030f224c947cf8fe726a200340498e691d8a38dc18682b70fc20bca083c001000600bc7ed83732546041c74f81e70641087e28f8eb6830704e474f87971d6d041e00193031fb6060c2278db525460dcc14187b5005e0684000834d043e041c72885ef1f0611a42378eb50a8a121c2ab84af18a506861b987b5034107b675b84b31d4d060e001818306e6000495182291fb61ed41a686391f0608820c1c0130036060a017c00306e63f6c95187b5005e0a4c14a821704ea0d340ac80010451078e2b58a37042a289a0c1c37326060a0c09a402f80061ed41b982a1050e088c0e48fdb2546000412081e30642502c7418183089e0ad470a81c908d211c47738edb01da37540f681fb1cde00bc776418382a608a41a68239047608dc0c18e151dde39bc232822702ea3b6c24e882d078a43720f1c0030f6a0dcc1508f69033e000414381c91fb61a2495182df04ee113c06781e303c207e40fb82f705ea0d34105907508d211c413e82610b9a03b42468e092056385a2e6ce851e423c541ec902a84fb31e45d58fa506be4b520f1c0030f6a4a8c7ed837303920a84000824104ee113c7eb827d1c2a)))) (q (q (ReplayFast.packedGroup 6 0x34e44908d8f035207ac3dc87b512a215d435c825504e2346c7f081cf221e32ca4a8c59b035207ac4a89109199a10ec93688791ef23fb446788bb204e34144f389f31e8a346a4f9c1cf2755279e3dc87b7002200f480389759966073c68d495183d6009c0188191048633323c6c78d0d1924866ce8d388287050c69c4005800a15d46bf878d03d6352423488d39b32357425b8cf488d3011c89e40d781023622002c469000a035c3c6c2111a911a566ce8d4081af07ac0b287b70f72164c0088193010236243da81a90706173c040868d1d0a035c34a82cd1b1e36747f240d78d7a035c523851b13cd1a5669081439b3a363a002c0810b6a00146c786bd1b11001604085b90d1a16d42ca85cf035200146c085f9119a3fb445d907719fe054c66a4005810216e434685950b9e0e0c0d481eb0c5e00146a98d590bf21bb446788cd20de3fb40af88bb20ee343c67c8cd122b64e041378d20800b18bc04084690b721a342ca85cf0e6a11f41d48383035207ac2a0800509e6046439a87b30f6a1a5428d87a3188230fc57f8c3722b61f4c2a885611a3636246cc88b7039e12dc41381428d2b1ecc5208c831b12366438290b28d1b3624312c77f1b3100162dc859508d202040d481eb1b1218bc2e783830f6a17e44668fed11b222ec83b80050fde1bb46808cd700da18943a28c410d2a2c842088255195a070c323c1cf1a3118966189255082232b2002c5cf0bf223347f6800511a511a62e7873501020ea41c181a903d615046ba8d5109d6166c23485b50b7235dc6bd86bd0c5e1bb43bf85f9119e23348378fed02be290445d8d130f4e456c67d44698b3606a43dc87b70f6a05942c980d71aee367469440d78d7a18bc4908a5114261cfc3a290b281032acc207808103d6348c69484b3096233848ab8d3081032acc20785af1b3a02041d780d71b1a35542588d7681af2acc20785af075e1a340f586dd1fea18942eb80d70b7e50041c1862f1e4235646a88d0f1ab6167c0af90710dda46921d7c7b70f661ca206bc1eb1aae35e425884b31b22455c67740819cf61b746ce8ab3081e1a342d781a903d61ee43db87b302ca182c2c9900f0022064412183af0c8e020406b84690f1a020c4b3478d8f66192c041897488d32544325893481af1ee43da8d8b19923f4c23486b91a2e335412a85d3013a039c06b464783d61ecc3da8a0914be192c6aa8d77096612c467691571b190ebe4a2808312dd02062e58689081e015c34783af11063de4040878d07f33c846ae4081881e0ea42a084eb081e150c3d983f920fa020450d8a3709ee35fa040c0230022007c6978d8f0c8e192c4f989351ea213dc04083951aa134be76d896695671a340d481eb0f661ed46978d391b3a1b7473d8fb515662c145818aff15f21a3c76dc64b1fc2345a559c7b301062adc5598aad0c96363a575cb0515fe1a3c5754d2f83d616bc76d8d2f0dba39ec24e468d83d632cc209868d075207ac2d78edb25a53d2e30585929db717548b14e7b9eca07ac2a1853d1b3a39ec22d41a99db606a41e28f4a9ecb07ac2a1853d08aa49a42294edb878a07ac04c40bb83d6150c29e926b017611620d4c1a9078a3b6a477c74f0c5e3ec44774ed78efa1edc3da8d5119423d946ad4ca18efa1dfc69d8f5f1ab12ba631786bd0cb506a60b287b70f720e2c0d485930bbe16fc29e85431fee34dc57483dd07c20f942cd8381078a402c6528ca1192632bc6558467191a096c64a815f1dae3674654862f0d2e236c83786ed195a084464b500b83d640f20d4cae907ba0f841f283c503d6013c81e8ca0809f16e42da859b07020d141a484672016013c03a807700d632446498ca5195232b464685c708ca32ac317825b035232bc7b7830b1d9d06a60af86ed05ca15cc42181a8a01716e4805803d008e32b425b8c8ea01732cc780c1eb012d2ba60f58cd315d2329c1e2903c99a705942d78f0095d30f8c1ef83c503d635ac6ba8d3f1ffe402c67e8f6f1b0e424c68a82e506960d1423284671b060a14669825b01122ba2805cf6f03d60d141a48315256244aa7ffc4df0a393b3e3db87b50bc63b3a7f8c46719ad3f966918d31096e33827efc02d21d934de3dc87b7071634da7cfc4c71fe1289e2a68a269f0f1edc3da85e50ee13e1602391489edf1edc3da87971ec936963db87b51b493d7e3db87b31ebd3d962f184dd0ee1359e6ac87851aa10b3e6b2877f1acd08463db87b3059e1e741084f618f6e1ecc0f8c2cf03e107ae6a481eb1a713d7e16782109eab1edc3da87710ee6131416f88409e9b1cfc6cd4f4ba28a3aa46b44f219afe3c562588d98908321047334f018f721edc1c58f869df7010c12187789def0f6402b904c9b3b1b6c6ce4ee188760e5276dd1451ab936763dc87b31b393b5e3dc87b30d761af46548d9d848a3672767c4dd0ef53b162cb86bd0bf53aa66ae83cd19653a9628d84ea9d43177c6974e858b3616646ac4dbd8906192c6de4abf9d0a2b6c32a8abe9d0b193c3268ac29cab166c1e590269c53131c2e7874e858f0b1c8b248f58b8e17fa411c2cd0e6520462e38ffe90034ab432cc445281914ae1b0854d0a551696285845d8a924ab21f9c35f065b0dec196826283f71a3c7de4179806616940bc41ef859e208a0f2c1e51bd23bfc1f18f1683cb07946f983cd1e1507961e483d71bc1) (ReplayFast.packedGroup 6 0x16fc040926903e6331c320809b196906461d4854308ea026e0f58fcb1a1600d40f581cf032102062df8469006a00147b283a903d6150c37480810b9e190404d8efb196e073c6458173197d026e0f58ccf196a073c04d8c8c8c830ea42a192648b9f0ea42a18cc70086090c3bc84748b7f1aec2348d5d000a0ea40d481eb0a86173c37480810b7e360468a85a10c0f21ec01845bf8a8607ac1d4800508d202046ae85bf202e3de44678d491aba166c2e281a919b605cc3c645cf800a3d940f98d388323064464a45bf80ba03a444b44b58f721ecc99742758baa1ae413a847488d30ea400289e0875f0014177c3a90a8611d2122c43901d2124a0f9c7b90f6616d41228684832301948824173807a2322040cfcb08e900d66ae80051eca0e0c0d481eb0f721edc3d987b502ca020401a81730b4206442d781f1086a2be4586896712c62c3c1ca859310f216fc30585d50bae181c5858b090d7e19046c987370fdd07c60028d72832305cc0408035000a06a40c885b903e607c425b8d6e83e343b47b981f083e712dc6c2419182e616840408035000a3d941c181a903d61ee43db87b30f6a05940c881f31ad610d4586896712c62c3c1ca8b090c82164c43c86bf0b7e3cec6c187ef200e177468a8d870e8e41720f9c19102e600147b281eb03e610d43618b0883e717140b985a1010200d40028f65070606a40f587b90f6e1ecc3da816505de44240f98cc30d7a10ec0188d6d161a259c4b18b0f10f23de43208593119e1fbc2ee8e550e6e35c2177c0051a4d06460b9863f010200d400281a903d61aec0c881f322121ba20c8c6bb02e616840408035000a3d941d481a903d61edc0b28d6b086a2be44b38395083621f401e88d70322088c81d92cf1b0507ce2d085c50bfa233c7bc90ed0062330a0b9c0051ae602040028f65035207ac0b281f302e616e4108877d05de12cc3dc87b70f6635dc6ba867d0c0a186c4b0859285df07ac2a1853d0a8212cc80e8d7724d233120b9c173010107ce04081f302e705cc085853d269d05ce25b817283e71edc3d985b90e521df43cc8d89203a363c0f59269199907c62e286c3208505ce0f58d8d24d2332a040c005010235ca04dc243205d00c60188ee0810333d40408435086e026c02381eb0b5e05cc93491091a5905ce0f58cc923d232e204dc435013610dc0a58cbe81af4224664409b83d6455c00283a903521ecc23482cd0b6a363404d85ce810333d40028f65075206a40f58af9010207cc04dc1730835020667a80051eca07ac4b387b3161a06a457c804707521ee43db816501021c24585809b083616bc7a5409b8a8649cc048408199ea07ac8ab8d44800b06a40f580050102035c2e2809b22ae08443be81f11fba12cc4668fed215233741778cf31f1e403466f42ef8b8a3e7a0f8c09b000a07ac8ab8ce503e204e467c41f1813600140f5915719ca446409e8c9a8137035c2e28081000a13d40d48e850136359c2ff88cd1fda42a467c888705de326a04dc00501ae0204930809b096212cc656869519e1026e45d8004810302046c4809b000a13d41d487b70f6a15040f8877d0f0a1e0c1088cad1b2e073c4798d18842316e41d741f18b8a026c00281a903d607c464d81cf1a1e348c1088d9d1aae355486688cd1fda41c48548d5b1f1e33e20f8c0050f6e1ecc25a81f1000a026c25a81eb0c8e18fc2da8d9d08d2254409e8ce08c8f34e40028647124312c46c64647800a026c49084b10c8e32b2490c005042232cc2e281a9096231dc6c844b5896a22ee2588d44896b07ac8ab84b319c5026e25a809b1a9112d60028081096a34fc34a8ceb110e04e467e44b5800a12d46ac84b319e2351434ac1eb02e512d645d84b512421a540f5817311a51a5600281a90b8a42a444488d10a820ea427a811909da1e143db83450f6a0d24185877b0bba350c69090cd0d29248601e81eb1242439c67b4921807a00140f58921110e05cc2598cdc910f00f40f590e6896b22ec0028887096212d467c8ce51f0a34ea490d0e719f1221e00287850b8a06a48548887115a12c46ad8d0f0dda0b9471448bb80d200f40f58090800b00146a442118dae09c2002c0050422366a191c7b70f6a179417d8772842335fc1918d7f0422234a191c797010206a40f587b70f6a11a4166916f0b2a15d42da83230ee20bec262910f1176354c6538d811a2a00b473388831a563de412183950876331a45dccb31a36073c7aa478d92ea17f22e7cb030e2a2bba0b9c03d059a05ca002c0810752001435d8d491242173c6ba89e70839173e4908d49000a1aec2e78081035208442088d5d0f1a329c656859b0efe17e44668fed096e22ec6478f8519211e360028d5d0102362402b85cf0352166c826878c9243352400286bb0b9e02040d481eb1afe08444f98d5319423a142fc88cd1fda22ec67c89211482326a4f9c2110b9e02040d481eb13e6248450d859b1f0a2acc656878d119a3fb457f478d8d7606a43c685f895ff173c5204ab38b361aec2e7877f096e17e44668fed191e290692a84c50a39286e04089f30422361425b8f8519d527ce39a8541075213cc28e49e7807a35442cd85cf0352026c6bd877f0bf223347f684b7117633a48a48cfa84e31ee43da8271283125466548d9d1929248601e84110625001600280811b1235fc6ca8d5d0f1a)) (q (ReplayFast.packedGroup 6 0x27f432a898884eb192c326897c84e300441e2801901260e241c581e484df19642b3426987ca378a0b1c0190022024a0b0c16102c60cfa0f5c41903d6105a122c51712950846448843c83e707cc2b141f5928200044e041f38aba156c23e838b071a287c23986a51426123c49d41f18a2e140450b41ef8a1a158a0f5c61f012106a63da8f5680a30fac2cd802d072a400402841918aea15fc340405180a203ac1f5808a831b16742fe415f88a24a0c0a840bb86b219342a687c280631684018404f8c62488433e404b8a92158a002c04f0096001446f80bb1a4d05263af84ea81af1324682404b800a012c2dd8f9c809f11f4002804f1a7101de2428c56809f02ec46f400583d6013c23e814902be44ac03b81f10292334c69581650292057c69b85b90b2a07ac84980d7000a013c0d486c31a463f7c7bc88cf1a62348417d8d330b861dfc2fc41738a2e14aa0afc14919a636246ae81a9000a035c02786c31fbe3de446792451a35035e0a4838b009e07ac3dc87b702ca057c06b8d55086e332402181731b16177c2c985b91b1a34b4121818d096e33b41668d4082e7035c69680d7009e05240b98d1703d644ac344847d03dd05ce06b804f02be355421b8cc90292334c6c08005005a11f47b281a9039e44bc66a8efb1a59035e0af804f08fa3d940f5926903e6035c21b8cb881af013c23e8f6501ad057e027847d1eca08440a48cd3009e11f47b28173000a00b403d814919a6013c23e819108423d940d481eb0f6a166c7f188791ef23cec467815f161e07d425a82710d7618620fac59b02be052400281a903ea345c2e3805511ea42bc16f87411d9e3cba0fac59b02be05240d481651a6e16e46c692791e5e3dbc6a0415f82920014027847d1eca06a40f5815f039e07cc6a08d171ec23dbc03b8fd31b1a3cbc6c585c30efe1b042fc41918292334c002804f08fa3d940d481eb0a862be40af81f31b02073c68b912b00ee3f4c137847682bf0524669800502ca34ac69681cf0b6a34dc68540818d7e40ea002c0050102334c6928081000a334c64f81f5044635342d7804f08fa3d940d481eb0f72150c3da816503e644246b08cc10b4210d4018887d11ae057c35d86bf04ea358a0afc7b90f6e40ec6b185d50daa27f42c94081800a07ac0408c9f007a0244027847d0a8649ca040c04f08fa3d940af8245010232a40f98c9481030204134819104e235dc0b287b70f720e2c6c585df0b2616e449042718716013c23e8f650f721edc0b285b503e63a842c9426987161ee43db81651aaa355c2da85df0b250206027847d1eca0204108cd5501af07cc69140818352170402786c10b36064404085f9119e3de480b806b08fa3d940f580d724d207cc65c40818716013c23e8f650f6e05943be821104d21e143c18d8d1b2e12d404085e3237109a61c587b90a8614f40b28d771af616d43bf8ff71af90646035803d03d60642122c15f009e11f47b281739b0207cc695415f83d605cc0af41f19fa607be1378da083230ffc04b415f82be0e2c02781a903d61ee43db8165194e32ac64d85df0b2616e4656819103de322c25b8c8f192a090c39982cd192d07be3618597202e3de446785f90b8e324c03b8fd3192906463bf8785195e32947b78c9682bf013c0d481eb0c5e1afc0c88ca71936165c2e08435192a07bc645901710f221f47bc88d71136233c32b881303e232340af8c9304de44aa0afcc9b0702057c3f78c970e023d8465641f18d7e09120f7c04f0d1211f47b28efb1b4106460f58173807a43ba027c149009e334c6c4404f809e05260028d68809f013c6b9814388ca3652027cd73009e34846b9814303de013c0c88cb302923de40a18597035207ac1a48d3b006207c465f41498b821af431781a903d6233c46d924502e63432027c1ef032217040a186bd0c5e165c0d481eb009e233c4668f791e76236469c8f6104e2052464d8cad006212dc6458269191d09c60f58173a10644aa0a4cf611ef2050c2cb81a903d605cc0a48d0f1a3200c425b8cb719be09a6121882282e7050c7b085c10c5e06a40f58ff102e6057c0e78055215e0b7c13485c10c5e1bfc1388f6f07f109c637f85970bd609c4376906f12be25c41fb87a084e3119c66c42698286165c3be82691ebe36946ad8d9707021c0c837404f8286165c0d485f90efa3d7c1c5814303521ee42a1853d02ca09a413887851b363fdc7b783231a2649140278ed684e332b46cb924506463462134c77d1ebe18920f7c1910b82050c35e8597000a06a46a68d25193e34f40f78f79119e49142fc8d110efa0c8c7af82ce83df06a40f580311982090c0f787331aca0b3425b8ce683e3090c1348732832300146b4803d00d60fec780404f994a0fdc027417388ce333a040c7b90f66230a01ac069012100160f8800507521ee42a187b508d200d42ea80810d72026e072847481031b5469c40359aba07ac01a8435086e02046c09269198d020604d8d5d006a10d421b80051eca07ac0f98cc90486442439985b91a820b34469403588d235740028f65010200d469584b51b0216840d482711a2a0bbc77d8607198d00d604080051eca0ea40d481eb006a309c20d803d288e0eba01ac4690102026c13880051eca12d401a83a90a861b0c68b81cf195235040b98474813700140c88468810311a40028f6503d6) (q (ReplayFast.packedGroup 6 0xf9c6598d7300d611949268467078636546c78cdb09de3b147bb88cd1a363cec12d805b0349160e0088d490f721edc2d68593074614541678968874735244ae82cf83f234e202fcd491ede4284682805f1b1200a416783af1afe35241d181fd027632ca1d1c51116010b3e6a4805f1b123dbc6bf85e3059e1ee43db806b201e32cc2d683e31ab90b3e0088d4900be36240148f6f1afe178c3dc87b7059e32cc1f183e91aba35cc2d69031092e0e8a167cd4900be36240148f6f1afe178c0fe906b207e427c1678d5c80bf42846828d491ede35fc0028d090b9a32cc4408d1b039a171c02f858307ce0f846b98d5d08ca49342338d951b1e336c31786bd04b623822c1d0a11a0a35242e68cb31102346c02f80051a120734035859d0c0e23d40d388cf05be3e5c6d287911b32376c2c146079a9242846828f6f1afe1ecc3be87851b3204e48c58cf48b9b42846828d491ede04ec6bf45919e7e33d22c6c6d708e916263db87b52359160e8488cf4880b00440b387b90f6e0f541e48d891aba176c2d68592879f001468483cf07aa0f246b98d891aba10149268ccd02ea363a2bdc5dd0f6e1ed4488877b098a0ec41ea80291b110ebe6a480110392001468487b90f6e34e404c8cb303a2072c6c48d1b20fa059c2ed925d19b6164c81f85ad1b3235742bd912d075d15ee6ae8d8f0a8614f46b9845301d60f7c21a8aac8a0b35746c780051a120d2c2a1853d199a094422d822b0d5913263528504896b123c7e7440f877a48621e8cdcb1ba20f446e643fb98aa2f54623825718a10fde43088751ed50f2e1b092b2803f11f42e64011803e1434008438f891e288a008ca2100210e36242827e87170d441c4c5491fb10d9e43a8468867f2884956432d8a9a1902008c01107160e342b3847d08e50b36247856685930de42a592a084eb15748db40af9c4602bc76142738aba0cfa138c2ef22ed08c62868566842b143491141f5a4fa072c0e88e888047008c73241f3908e08c20f5c7f70f85015e02b882e833f0d2c10a416387a20fac6eb409b8aa212840888aec8023004400f40239cf2073474a40118022067c00cc6890a922792008c689033e07d4011809b126a1aa449483670a96058c59481f307160064008838909ea07aa0fac19f0aba058c04d80230d120e2c1c684850d5226741b387dd122e246c429887508ea033c19641f391f6121424589de83e315642da419f80464a7404d8a09033e12144ab419f833e008c94e809b1412152c0d4ca210ac9067e011929d013628240b1838b071a0e241c7855b143e11d40678957090a3c1475a81530da213b479184f50876488a0b1c023253a0e2c1c486d30dae067c24c816313dd067e04d80230d9e067c23e868913c9067e90781f48137026c011838d0712067c3a886d11d69058e0b18bac833f125c01141939bc2067c6f4409b871a0e2423e875108fa0e241c68023059a18fc339855708aa02b494e809b0326297c4c786a913660d849ed41938a9a062a04dc47d07120e34011863f0ce6155c22a80ad253a240c4858f351096026c4ca920d275e26e204dc6890aba0d843ee40238326026c3da80228327007c1fd8192833f0f2c6fa4193833e026c00f81f303264a8c1b99310833f026c00f81f307123c142c8857b0b1a06a40cf87291e4a053425b8e3c813716242c186b903e2026a122ce090acd0856002824c83e307c410a80230939085624a801f08fa064c27a86890ace22e445f87fb10ea132400f854908fa195c4728a511412192c36341f1803e11f42c185890d7209540c986890af60e2c00c87b3069600146b48d0907ee181c24e85490cfa104420786571b1e32cc6c4827503a209349c1896f1fa634ba0c9c1f1042a19647ab801f09921a2413885890c0e07d42bd867d08fa0e2432b819304ea3c9c25a84b31e1d064e344801f03e2085426482710b12160c35c86070cb23d5c0a7814d0af619f4008821704a2093c1398287069a064c16482450a1a007a167c4b1059d196600f81f1042a132434482710b12181c0fa857b0cfa11f41c4834b000a363c6bf8d5d0cae09d4128814b096633d232bc9e514bd181e264847d092a27ac4f7854d13c909161c48e3e842b007c0f987b50d1215ec2c683891eae008c264814d0e5238fc1228517148e27fc10a8a5483e3007c32b838b071e0e3423a815309da07c42c1858901361ae43da80230c0e3c7a32bc01f0b12160c0f986b901370e2c1c6809a8c0f007c1fdc3fb0c0d07ce0d482830a8e143451081f287f7120c1fd464786a6466a320c3531fb118962ad86198a023f62303c9fd090a25120f9c1f30acd17f672284831c6916be1ec8dd885070dcc14145a18c3e024a0fac54d0a96280a011c5571ead007e0fa82b10b5e16840118011003e156490793bf0ce203342da45cf8ce21f222e0c16f1cc90b362aa82cc8b7f143c04481468b5f16bc0fa45bb828e209c43783788ac3158463c8dd08b6b045c0a845af82e228da2d0c0031281166e48381508b2f46843c5425786c2095a2b0cc7f07b20f947644257869e095a1abc357103622a2264c7b30ab23d5a25ac14d1c8111a61a9940c88330c740bd82dc87f7123c49a43f986c21f7a1fbc3c5071635a41c480190022024c75443af896235fa19fc4850ac90bbe7dd8560859f12cc72142cd871a0e24900427584ea) (ReplayFast.packedGroup 6 0xb3c4ae8b03207e164c6cc85950b5a357401b88831cce346c7d984f31c8e0c8a01bc0371f2e1c540bb407580be36246a482cf15f5017e0288d69000a34242ce80751afe0f540458d9b098e1e0c02f83aa811735240028d09011607340e88d1b110232ca045c0971b2a01446b480751afe0f546a487b502860c8c68d8f550aea022c3ba82df05fa035c420408b80a235a404b8d9500ea35fc1ea80051a1234e42e28d490a8213142768e671f8a022c0158cb282870f542e280051a1216743be87910bfe366446788cd1f2e3fb46ed90a920ee33d46828cdb01fa0bf40368839026a346c262888124aa32ca04bc0511ad201d46bf83d50b8a35240028d090f6e1ed42a080971a3617840a188f305f622043c8877b1966366426281d124aa412c463414380221edc3dc80511ad201d46bf80971a36401c1ea85eb1a921ecc2a08d9b09d6131c3c18c3518661e8439286ff0b6e2f246ae84ad09663db414c83af17f20c6c57d409787aa0014684859d039a018c04b8d9b249e412c82c409780c6001468481cd07aa17142ce85dd1eaa1df447a81a7119a0b7c7f6857a80eb01d42588cb280eb352403a87970646346c02f80511ad217140028d0900560f647aa85750bba3654045912724a9022e0028d090f721ecc44188891f2e2344458818d04461aec35e867f1b1d01d602f80511ad235242a08d9b096232cc1ec80751a0a13cc26688bd15f6022c68d407580a235a42588cb307b20014684802b1b36017c2e2859d0bd60e0c0ae87b30f6a01d468d8ef7204e1df4346814305be025c82e88411b1e20ec421873f0e723e5c2b98c450c8a22c20a1c0511ad20f640028d09005617142ce87b5028608ac3a1817524aa3fbc7f5422b90821cfc6004175844617ac346877d07b20014684802b0b8a16741c1815d0f661d0c39d9255110622247cb906f11a205dc322818d0562363c35d8a2a82871ecc3da8c450e822ffa04bc7b70f6616c43944075800a34242ce80511ad235243da82f900ea022e0f08d3880eb0f642e28b0515e61d343a0904f24a9017e6a480051a1207442654051875e352403a8d7f00a2017c6c485d907fa416c2048d0519ea07f409b8cb280bf01446a4808b00be35cc1f58cb300d600fc04b81f71a71017e6a480751afe01440028d090b3a050c67a83a31f2e233c41888d700be366c2328d950456112c0ba8ccc8457170c0028d090b3a17ac3dc87b324ae1a342fd8ec50d76438c6c74175800a34242ce842f0892363c1158ae882870014684859d00a201d46bf85430a7a454c2d98fc31b1e10bc1ca8ccd08b208ac0ba883111ae2ba40a1439580a23f0c045844b1ae60fac659806b210d022e0028d090b3a014403a8d7f00be366c6a485430a7a022c1ca8d0508660e8c67a91530b663f0c0a58458886720b47cb8f3b119e40e493c8d1b1b32059c2db8d368747001468480330f6e1ecc0bb8ddb056236643ce9022872b01d46bf805100be366c6a480051a12351c26f85752162454c6cc8cf524f23e646ed408b896232cc0458d0526ae014402f8d9b1e7e36647e1927908ce112c4688cdb22b23332045c05100ea35fc6a3914708ca15d468d84671b2a232c66d90051999014603a8d7f00be366c6a48d5d074612c46598051086236240458fff1a09022e21985c3000a34242d3803700a6022c09b8cf50a4a1df42ff88cf1ef23e5c1ca9271016e052c66644338b86001468485a7006e1ecc40188051f2e23440bb92790bfe0ac46cc877d0d0d10c68968d3880a334e46b984b119660e8c6ae805f1b3632243dc87ad0f661ed42828ccd00a22c0c582845315f210cc21a84311b1e091c342868315ca16c436888af1b32365448687d30956207a229cd73074612c46598505199a01440028d091aba169c01b805f1b361ee42a1853d0f6610bc229913b048e44cc7bc8d89119e170c89292790d763a646cc4051896232cc1d180051a1235742d3803700be366c6a481e103f2346c6c485d10b0610bc028912519b61b042388d948b07017c6cd8d4903c2346c2e881f91b120e8c6ae80751afe1ee43d98583086a363c12386290d0a351c2d88d050d1a418a2c1c0051a12169c01b87b310fe30ac89282230d7619343418d8e8a0b35cc6ae85430a7a02b4076843708aa2ab2258c4b11a910e8e6ae8d49074636241f284cb996612c682b8d38874701d46bf913f1a9101d602f8d9b068a0d242a084f500ea35741d18d0509de132c7b88d1b062a0b945fc83e107c636244898cb2874701d46ae805f1b3635242588d8907460f8c8458cb28747004402f8d9b00ea12c46c485d90f721edc28283a30b2514166ae85ab1e2912c60028d091aba35243db87b30b861e0c1f084b109663f746cc8cf5119e0b4407e90610082068c282407580be160c2f385d91b12164403a83ed196600fc7f4407580be160c2f385d90b22346c2f18075196516466cd8d890f06346c27a83450692150468284ef062a132c1728c11027216443d0458389ea017c6cd80051a1215042c18d890b3a173492788cd1e76181c68284ef20723dc468d460780be160c2e68d4900ea32cc2f18d1b1f5e34e22f1c0051a12366c6c4859d249e233c7cb802b02ee0ac44668f3b0b8613d46a48055027a42bc67a82df1e7e1e84190407580ea42722e6c05f1b36160c6c487830b8613d46a4854107da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21bc43988271146042c28b81470ace01ec23e80ed053e32e40ab90808ef7262c4ea8e1f10e6228c3628a5700021d462ae86f78a1a012a22ec62b08261bdc3a8898b13aa387c43988a30d8a000422e8a568ea31d443d9862b1ed20d6c209877b12f24acc43988a30d8a00042d289da8ef71d443d9862b1ed20d6c0b5816505b61bfc37b855902a202b43b887410d8a0dbc4c889b50ef34f6c31f920e8ee31e1c8d083288ea318ac2be858f02d6059494746f78c56104c27a85850afa163c0b5816500021b143f686f705b61dcc39486af02aa4a1a362c7b506e63da2315c41306421002209c36b25f5100638186c52466059c007801702ca024c3a8861f081a100420989470c56290a3a8c6c52466003c00b8093082a1444749462b9d1a3a3c7328e790c563a423a3c55902a11cee1bc91a10f111ce6007802103e11cde74e8e4905ca39e2399c7dd0d7e159233ec67d11e11c664c388af13f51c0e0b3800f002e059488e92328e031d347a146e986c20d5a35ec36f135d1abe3d98f68888b111419446ad8eda429231ec65d0fd20d0c7bd853b0c791a561d18fac8d1b1da43f1468595a62b5c3a08aa28cff2afc5398a790c9629f232fce531c7204dc6e6465980022ac232bc2811b6e0eba2ecc3b324e9174615291be8b2719ec3e24105954a304c2e88c1d020a30149608485168a164c1b085d88b27304c1a9837b10e6228c2c98566820b304c2e88c1d0a9a0d4c08285570cae0dec2f188730c7e228c86492bf08fa2ff428485668caf0d841af8c1f24562e422e8c32910e6228c6098231090a174460244c78916159a082cc130a1a04145118c12820b131c0a98aa50296053c60989d10a9212142458c0517fa4d4406380c3084649d45a282f920520d4460781050ab614042a28fd90f6a0d8460f44c7954a052c0568c1313a24ac45c8835f0cae15242428c0526a2031c0618b4506a24acc106886d10e6211c79b88a3045a05b42e8850d183a4ab424688a9183e1bfc5e1844f01c6131a32bcc13144208c2320c54f289918a640e80f48c0f14042b145ff8ab6012a2fdc70f097917be253812909dd179e3b4876502ed111622285628bc70d4c8d545d986be307c9b08b908ba315643d989d108464a445a283290ba221cc451804b0ace156c23e848b0a8a303c5fe84a70766132c1d892748ba3108c4e884f70a1614246078c1b17fa092424a92c3183e1a242ae8361232a1f722e6c55d0a921fdc45445ad876613b22cac75b0e3601543f140df842e030406f91ea8b27143460945918ffa03da2c4c559241e45a4290823880ab1ac43558176805700ac0e580551e7a42ba11fc23f0699160e001893c8af7405481a4521a67608f47bd866502ed144e2ee8f7b0c620692282c6310bbe05da265c399018e115216cc353267901160228451074e16dc3e7401180220b62263c0111b7112ce00893308963004460644ad80221f8217bc01105ed12ae00885ee88a70044972424980220922225c0110e3111260089304886700449c744318022417a204c01111cd101600886ae830300440c043fd802244a21ebc0111ef90f5600892ce879f00448c943c9802237f21d8c01126d50ebe00890aa8757004487a43a380224c4a1cac01126890d260089072864700449294313802246e2186c0111b890bf6008927a85f7004496d42f9802248e2167c011248108ae008923083fb004432f41eb802248ba0f4c011202106960088fc682ef00442c94025802200920bac75b0fc505764d6899f256a26d20a1c54d0aba07aa06bc55115d9025e2a88828811700146838d45056e338a03ac03b02a1018e12d805b1021017e9ae886c80a30c344364037875e017c6c480511ad235242a0803700c61e543cf808b09d635fc0ae83d7079232cc6ae81fd007e0c4a031c03700be36240288d691a921ed42a0806300ea025c6bf83d7196607f48348b230a2613ac2818c68812f352402f8d89059e017c6c48d4900a235a401b80750b5a1ed42a090d91b36035c68284f3099a2c5203acd5d078e0f246b984311afd018e01b805f1b1201446b48d490a82025c2eb858900c60bf427680750812050a04bc03700be36240288d691a92150404b84eb09e601d406b8143a06e3aa206bd0c719660f4c2188d72812f366c06b803700be36240288d691a92050c04b815d9a0a366c1a2834907ae10146598d1b062a07f41728af48287035c01b805f1b1201446b48d491f66346c0a18b130e82417441d8f970a4235fc1eb83cf1965050e02f8d8900a235a46a481fd19660f5c04b40d780be36240288d69098a018c6cd84c7012f14846bf40638f6e1ed42eb8770806f017c6c480511ad235243da8063098a022c01b8d1b03d23e1c5828f4d160100de6a4805f1b120b3c01b408b8f2a1e7c6cd84c71afd00de008805f1b12022c6ca85d500c613140288d691a92001468487b90f6e1ecc3da895d16062c1481f85931b3216542d68d5d006e20ec82e82df0e9a1dec6cd408b80be36240288d690d1201d469c81431fc101d602f8d89059e3522031c05f1b1201446b48d4900ea022c6ca85cb012e222c42180d71a36018c0d28d3903f2050e12a85430f6a2bac36e847281af15047d984f309da1e5c19140979cce0ec468d80611f663412045c01100ea017c6c480511ad235240028d090f721edc3d985410baa) (ReplayFast.packedGroup 6 0x296c4088fa510da3cdc0ad8a050aa612342f186ff0c7e22240a587d310c90076443808b102200740108a3302b6280432dc54b144209ca010c08b102200840adc0cb0ce62222010c8e510da3cdc4358f3506a6007404586bb0446056c010899b13ea247c2a68b170bee20dc2f185c90dda167c3488569207500864728873114621b479b816b02ca154c41485e30dfe18fc444814b05b609cc45489bc803b022c35d8223110e003c0ad8017004200744a6891d124e3e94435886d10e63cd479b88a3127a15742a6852b162e17dc3ee85e30aca13d43c087350b921bfc2cf86ed0d2211f44a387ef11aa196c217847f125e186c3d390cb0dd5225e66d8f6885c714340a142638a1a2ca204fccb321963522045c08b013e0a4414788870c0626bc94e8811136a0dec2ae889b10d61a248d1408b813e0a4414788870c060d7c1bd886b1e6a022c4c6929d132215748e1889a8117221c301835f06f621b479b809f05220a3c0b581650116098c171854d0bee22bc2f186ff0c7e4a7450284970aae43240a582db10cb22a44e142e3a53a296a131c35f06f621ac79a855d0fba1a2444d894d242e225a045c20d110e180c1af837b10d6214479a809f05220a3c0b3816b019e055c0a9825d04c61a2404587b1162e1cd418a889b13ae0b8c1728d0310c9226e1bd886b1e6a2c5c4368f370a9a17dc29585e314521e0431f847d0dbe187430f8947091627a2045c29127860d7c147888712a6296c045854d23e607e42f18a050c7e426a04fc887146624f44d280011f4a027c4de48979402152c2428a2881174b0494e800f002e00744088a051476155c2a6848d0bc61bfc31f801113864a340a5808b1ed1222e41390e4911305a40b282508f330dac1b987991259221e04a86af127a0dcc4a988818aba1e14194487d8c3600da43dcaa30f362a5243cc5550f9d036e07080db004a112c38948778c3a0a2c103803d04010c1618282ff0699214e15591f08eaf1d5c156830e909714e41d9890702a613b2421c2891ecd20ee2a6870b11f221da41cc00d001204d234ec3590d3920de2ae8e0c9047112c95844098632102211fc005047d132e2ab84ca84d30f7413447cd9f961f320efc00503bd0ade2d38e5c82f30adc0bc481f8cce44d2402c0051a1109061ae8240845f0d5411742298f6608a2401c7b1255102a600980a888130da420444c9892e13223fec35f27b51fa63598c628f9b178451f44b187aa12c2132c34f04c91e6e1a7923c88930db4224478d86b24b6239cc005262d14ce071853289d73d8c33d80cb26a2455c96f444d8f660d32209c37106990f0e1e1847885c30a6405942d18ce223c204ac7b31ed21b1404a858b0b0a05a40b2836f06d6055c16882e10d721fa420982510c7e19ec362844d0e7215748c784eb0a9627ea39cc9db04623cca275c55d231e1ff2226c6c5136a266c4cc89ab0aba152c401441386de0dac0aa815705c21b14209858b0b0a1ae4907916911c602bc3c88e9e8827162c2c286b90b1e1dcc90788e3015f059c73e8e511d8e02bc172899885c3505c04a42d1812a505c00141ed8a7e11ac2754095812a003c00e80cd277e1abc1b7800f003a025406684230d5e053c3d9858b0b0a1b140ab86b90a8a43cc22687cc812b1ecc168855508463d041708455092a162c2c2800f02d2005c0b586c5069a0dbc0ab82910d7207b404a881e85c30b442aa87b3084615142be800f02d200842c7816b069a12a41d281570bb10b463c682e10826162c0b381650e8e1e6c102916905a21ce23cdd267241d1e36209828f06de1aba170c41302ce003c00b807b21961e343cd8001130226f405b86af06b60dac0aa836f1c02381465e8cbb2566272c4d282e100bd1e6e242879b01ee206443886af06b60dac9598f3312f11e6e242854b016e1abc1b9883513211e363a3810b00f627d44bd86af06b60d4428685ba8827003c00b81ed012215640a881ed02ce05943c686af06b60dcc0ab829f08fa20146d88413037a1e6c8b4480592d225644b2897706a2152c5f14413802e104c44288048af70ecc2bd481f82ce0594057942f12b5206e05b920c90270244a17481186c20d7c4da4805864a06f23fec6af06d61ff44e8423190e6228c1184803891e1ff62b287f7917e1fb643a8f328fd311f483f8485091e27ea3f0d37f0fc51f4e0b5816505b51f1616d879d05a90b763cb878f05b91ee6326835d0bc51eb624782308e570d4c98387c08c5715f42c7831706361caa200c1ed080218ac18b892d06ba0c744a3892506a20dd44358f35127a1b143ccd17712a518ae0f6862b080215f42c7872f12560c6c3c8892d127a0d7495189530aba1e56407878590e61e0e45186f68c5707b449e878303da100431583170d8a24b44a98517106d18ae315840106421e143c6c36b0d5d0ea61d4811909a11e163c181ed129a145c29586c512a51e0e31581ed128d18ae200831d063607b4495892d053245a497b894c88bb1ec4106868f255107b62008413063a1174315879d0f061564907815108a207b23c1c57d0b1e1cc20f6c1ed1c6d18ae362840108260c7418d91690c561e0c4e189db261e296a3c1d1690802104c18e8b3d06c21dfe1bc877b90e6228c3a8462b937a28cc8b3835688bb1004209831d001e008408b44138802104c315845d0ef6052c00081690652)) (q (ReplayFast.packedGroup 6 0xcdc37f84b91142224421e8733141a0ce451e473388fa11fc399929714391cce19c89ed0a6f146c90f43398d3e05d219bc5490a9e27da198c5510e650cbe1c383850ac60cdc4598331065e14da19bc387070a3f6419b83390fe11ffe0d0895480d7050408c83068097012c03584d189a228d440986e9137d13461c08813137e0d841a7811106f221b4267c89d097e0fd637f9168808b1564022874700924a0c1d385b30f9104de3ce87ca80d7012c2af84c507020e0c2a484cf00d6353c6a5851d07fe04dc64c406b8096133c2a4855f098a0e0c1fa851d1abe01ac09b8ca287eb012c26785490abe0e0c1fa81378ac60e041c38383116622d4453889d09a204dc25d43f587ea357c2058c9c87eb0fc41fa8ca280d701ac5d58ff8899f15242af87b1070e0e143f8404b8ffe133c2a887330f5e0e1c1c28811137e0d4c2ad804b0fe222fc19b88c09023204c2ad88110095204e000893e90230e1c1c288b3117e14dc43a8337065e0de2267c387070628d452e855b009622cc45384cf100b1cd495142ed83320bb23ffc7ef0ab6288402547ef834228f23ccc1110f311fae84390910e8d1f4e40a84be8f331c3c25f478382221c0a3b9c88b12d51cce1c0838711521c547fd4719929218ac4a74703810a16ea375ca450c56292a362c63f0dfe1f2234ac73504cb048c132442186a6154c34a41f983f207dc21046bd90ea1ffc8e583748d5f0a944e7469587020e14243864b22e6466a33ec42b082e107c01f81a48cb34214961463b894a0152315c381070e1c242a88ffb2531130e0418146897f12fc29484c284cf052c13381168c070a340bf86150411179e37f8f370bed171e17d81588b33000456a45958a2e288a2c7c2a5062e473c2b7801c87b3085c155824d1086010c00e43cd87b23c341e68f1887b30f941ec8efe8b1717c462945898456093a06bc50d1152035c486852f0f05083e1078be50e2a31f22c2c28722d509ce2a582728b0730fc8e98c368a4319645e542e59d0e0b9472d45139b9e072c7354505808e27e227dc873114621ac79a83610aba153439991d28057192c01544b18c6218ea06dc5b10c660092007c00f01b512b6007882288a7003c34a444b801e141202ac00f00a9112600785e68867003c2894431801e1482204c00f0b11101600785948803003c25843fd801e12b217bc00f05ed097e007825e87af003c2294229801e08a2124c00f04910f56007844a879f003c22443c9801e10ca1d8c00f08610ebe00784088747003c2024181801e06021a4c00f07f90c4e00783d6861b003c1ea430b801e0f3a183c00f07910bf600783b085f7003c1d742f9801e0e8a168c00f0fd50b3e00783488457003c18941fd801e0c320f5c00f05f9073e00782fa834b003c17c4177801e0b3a0b4c00f0455059e00781fc82cb003c0f540af801e2312019c00f034900960078176803b003c0124017860e1f2a007c033039200740b3800f002e05944094095827204f46d64033803a073c200816902ca092c06580af0e060c743628033012a0b4449e89331286254c495854b090615f2019c01d039e10040b48165015e1df4125814b0446059c0078017061618741018093078a38dc7348e7d1d7a00cc2ce84fa8afb0d3c51440af803a073c200816502d2092c2be830b019623c42c281670b1e1b1469c8e7d1ed20dac0aa815706de1dcc72880af1d8e1b3c1728eb5139624b424289c68afb00740b28169039e100412580cb012a0b44357893d128e24cc4a184830a2e159c4598f350f310c2e00e858b0afa032c33e41cf839e1b144bb41cf839e25a44b981f58a1a14aa0e7c0951245069e28b8fd882d71b64907415d841a51020adce831cde072c6ea409f9dda3a0c0e68e6e8057154c2f1402183ea49f473181cf1ce9007600e80210d52059c0b4836f272d008600e8255110e160c015809f050e25cc01086bd1ed100860b3800f002e008204fc2550c061af40ad8a5b01ca027a0adc16702d215741b0837b10d6039479a91c30509027e0b3816906e24f02010c8050042346a015c3530b06153400e8167001e005c1b7802b013e0a1c7b48091100a346c65981cb124625dc0ad896c813f0ca41a9854d10da3cdc0c5809f0c9a24944c8815b891e28a204fc86d1e6e21ac79a83530a9a1c64526855d06c228a43ee847d0d12039483f408b86a61534247864d1e7100ae7c1801c8043072c04f401d8d8a008400e88870056276c4eb899913a23e9443589cb1e6a09d2015c887003a1b14149858b0b0a1ae404585830056056c4d78a5b1de629220adc81102d615341a991d3091a0dec37f886b23323cd40ad855d0a562c5c8bb8a290fba13d439a86bf0f4a290a0adc9b501b2270a015c6c5003a221c2c188110526022c0fc832910d621b479a8f3702b60d4c8e985f70c7e1bfc0ae8a4d233600ac502415d86a615342ae852b162e45dc51487dd09ea1cd435f87a11485056e4d78a5b04ea2922015c0cb11110086045836b1ed2162c2c2801d00421ae416f8223110e15f40b3800f002e05ac1498d1b1b2a056c0ae8153062a0c2c83390cb0c5600aa0aed2ab112e096c0ae415b806e0f1440281671a36072416f816b0efa0c6c310830b02a6362444b859d00b6069a015ccb31a3620146c48d990b32171c01540218f6a0db47b4401da53a022c443801d136a) (q (ReplayFast.packedGroup 6 0xd7c7d2855d1052474c435859f1e6a1f743ed86930d2202043768568855307542a6834b258228e41548427a75e1aa47ed8c4c8553153451c929d05510d2e1a583530a9a15c451491fd16cd0d2e94e83530a9a28a4154c2c71751050e1b581590e320f542a1834b27e1022e293835303aa022c23e848f090a31240a18b6305522e94072922b20fe31bc34488368553108c2ab83530a9a0d7c7d2820d091a474c43688730dfe18fc423889d1e6e228c86490eb015a0e44116850d11521bdc0b68bdf054f14bc15487f30975050e1a9854d28224d4431f810b0316143406b890f02862f7c43a8c6f054e3e945d2408b8a4e195c0ea854d14720b4463792c1189248ac04542d18a9a1342045c1d50b2a153451c82d10a9a385c045835f06ba1a242138ba88caf0754293875d0f021eb41a9854d0cb6195a3d6d36124562d523c0c3530a9a3e0c32b835325c6466a3aec2d10cc3196c0ea4657945231ba255c35f1751109e3f18ba70eba2e32168cba5058f08c47d242a786de1ed49c8821706021a2c1a680cb26a2155c2d182c705520bec1288427084a113c33c84ab00e60b42140c289042e0dbc4198301285607ac140865702264e4415385410cc11d4e28a896a8e67032c9f1452783aa149c636865b8cb60ca238cc3d51f121bae21593f08cb721cc45187ac8c8b152441a45278a4e4a7463a45278a4e13ec5b245278ad6196c62544fb86c215741134493a7223d4c09a4439891e1214624430b84560f62171c23d0fce1d4c18541d585c606840ea437f822217ea0eacac7159a0dfc0ea8a8886ff3e0c17141d583aa0b8c94e8ac90a4e0d7c7d28e1723a621cc53a863f0c96228c55d85570196504495f847d18f6159a171c1d5159e157456341d583aa2b1a0fdc36106fe46da0eac1d505c610e453a849315920d849488abb0a96120c4f281fb0d122a2417fc36f042e4ac4072844d050a0bfc08186ea887310e4249cacf0342075221cc361044d0b8e0ea81a1159e505c1b08a75044f0d443c2837a83ab07545678acd0a9a0d4c94e8ac91b7a2aec9158a8906be1c6470b91d308fa089c53a41d5959a0b8c0ea863d15910d6627d8fa483ab012c0b98acb06c2153449b86bb0ad615c455d8a89144e11f423f8aaf0c3620a47d291d30a56167c43588710c7e10e43218f35108a46243ee85c90dda1a2483786e3119e23b414690e10e9e298c16f8199283a0754703813d029638ca171cacd0a9a29d41ac83611c2e2b242498a89275e2aec32a82e28927012c2a683611c2e0d6449b882914523e948e9852b0b3e21ac32286551e6a46243ee85c90dda41bc44c851509251c661af8fce8dd701cc09a46c5a52e10c2346c86b06f1164e37f87a689d7085c27582870b2518f627d88e489831d7c3aa8024887f08741ea443d894a4dc21c3c6990c7909de3c087c08097012c21f82770a2228b21c2c3b308461254239438190d60cde79a832e84ef10fc49f804b09fa28343468a35034228f41b085590f66143c4f18813137e0d3c0888381070e0e1413b8379144a21b4447889d099627dc19b848709821b1421e44cb892a108c2ec854509961a7625382fc8d1b10fc0008171137d19662af8e0c8c5706940ac44a9834a0c1a202cf5905c10e0e3f0844e865f0ecc3ee87db0d121cd432c427787020e0c9df8177008a0ee477f4249a77e186c24c8045082d031e197921d04ee1d1a061c0c3018e0072066c5ab0b521f22051c5590f6609248b4920f252e10c438d872101b610142a284a90036003408080cd0e8d01b62ab8423092a176426592c300da007402a80a321591346326869c887f14340254397a70e105c1cb830c865f012479f91b10f91012e025843f0aba1524197443f89a2012a198c3bf243109de22887c884234504279404b8096084413b83310fde28d2210c34f0e1e1f4c1bc43318096084413b833114a6068452c43318a920cc219cc69f0d190cc6025821104ee0cc452e894f071e4a74525433183420e041c38331149e255419c86ff10410ce6a258a07090a1652198c38f0ffd0b3637f877084ef09dc49c8a1d0672283213bc2770c56296213bc7bb0e3209dc166837306610fce1b9876d13990cc61c793c314890b3613b854d0f760e3c166886d10de21cc79b87f91146062c2b3863f08fa1bac81986a50e6a1b7c2f58788859b0d4ca06837906b61f9c3b693c313a509de198893e8423012c1088277084228d450c875b240a292c4a782cd116622fc42888750fc61a2485289b107e6033c9558f3313b11086210828312711086198828306730ce494e8a1086730b3445a88bf1e6e21d405d8fa512fe4d844d0433180020cc44df4277809608441c0838514ba28f42a68277140e255424284210ace4b0452788b5117e264c4478875087a10fc7d2863f015a210c4db40d381a622ba13bc04b143a084452e83390e2a27142d184b904ee255225cc4a70252044c84c4277947a0e041c184b910e221cc44688a304ee159c4f6847d07660bf439644b99f4a11a44db89dd05f64aaa19cca3d0a9a0e041c384b9113e24242fb427f84fe203a108c21107020e1c90791690dfe068451e8a070a9219bc25c8a4f113a22d451e82cd12a9084619c920f22d218fc37f81a1085e0cdc1c08387070a28f452784b9090608444504339885e0e041c38385241e45a40bb863f008a) (ReplayFast.packedGroup 6 0x1ae42b680248477505c02285590af64aac41b8129025e055441080c502fa20cc3a388550f9219dc33284c10d5221942c083bd0c1a0abc427844d026e08ec10448658f9219dc33294170aba009435c856d076617f40d4456da70e15b423c46a9850e1aa242ad4170ab21ecc38d872122ba4e942608025077a1834427920f026e2404104484fa10a1074977483786c2505c2ac8431102b1d7c1de90bd102920ce062882380761d1a410c117003a03043a3457b86c2505c2ac87b302a615ec29f8431102b1d7c1de84f109ea146c409cb29093a49622bdd1411021146610d82508337157426283610af6066c1988131065221ac4398f3511462c5c3ee92ad0aca1cd434484f508fa216c11a92c286631fc428c8517245a14ac5e2419b8af60cc4193819a866345a42ac87b30662129c09485451022411423685ef25563a5a408c4ed09e613d4311c73507f10cc68b4914b244e15ec1b0862308fa00cc9558e97066220442fe86b927710cc608b83310e8e1a240608b29003a069427a83bf284100ce8b4914b244e156401988128c4745a48a592270f6615744f285650d1222cc79a8b170e6a204c955832122ba0cc400480c502fa20447c687470076483c10281ff0cee188c48083b316d10cc608b8747018200740d28330902745a42ac87b302a6483c33b872f094a0842408c671051a1ffa0f8c00b03e11ffe062817d04a515ee2ae832910d621cc79a88a3162e4ab42b2873509ea216c23e80e50af5060606081808f831cd434492188e234f2c2e485f78ebe1a8420745c9845610043088c4e896b17241a985f7031612d437688ee871b2fcc62f880f0a1a0e32137c34f04dd1c164078873114614341ab8567090a318228cc54906c2157428686f707f22ca445a88bf0b923cdc43a8705170e14645bf47059f4a3ccc5e2451986a61f043e184690e221c1432189970a311fce3af80328fe315241a787ef86c2157424941ef8aba07ba3a0c51b0e811ede23f8fcc8f5b2b042418ad88ef32aac9878a9c8e83126419746eb85fa04bc285c1a503d21baa06cc50b151e2a6406c8ade8a171d048bb9003122a1fe4285878685df15742a48aa715062a94550850b04ea120c17747598e8240648bb46fb85f24a2a00ac0150012045a354c21704ce03fc22641358ab204d200dc01b01fe453a330c50d0a2231922b7c0b7076b04446df40658e3e0594186812727da0ed4820806508e61d1c21583d68a631c3c3c544fb869e04441b8c37526d2268a182c7350ee1037e18280df277e0202182c37101be311c0ea800117ba02040d08c6906c213ec2b892b101ca1aa45b08119016e4acc438886f1032209c1548c2f09324fb40bb8c650a220c1227dc081034231a41b08c4703aa2e8c27d8b61016e1de2210c5110222108227dd41701010b3e11e82ce86e3020406f93bf11020dc2275c351092714347ec437186e202040ea81a1189a2d9c24280b70b2a31cc907916927fe18fc37f8be1088704448e643b18e360c321b8c081282e037a0c0c0c5003904d622183710f664ffc09a9169241e1c6c390819103020eac8169285055e28543a34135a2d242ec1d8871b0269110e11e8431267604d60c087591f71037e06f813486ff14441bf40df8f5a075406f8443091e2d8c27d8c6e8887037c3d6866116c631bc21cc549147108fe1a8848f0a9602dc3278439256e14c4221889510ea213c11f443986a222d445f884710ea08fe11f833525650c16088814085a71c3c0889112847f02dc327823281bf037c09ac00303a9037e040823f09d6075421c80df0cb61eda081c54b1451037e2ac82d302060dbc10b87190f66037c07292b1095a0c140628285008a1d1c1d18047019a1c8433b85bc820710e410b836f089a15643d980e52562040c09a8fe722ba0abc03987c90df609ec1428545050e091c230831f0c110b4e1b782170f66384c18086770cca00941b7821701ca4ac41d182d3092512ae33b8665004908fe0ea80030ade08fc10fc50d043d08fe3d681d50102156433087ef09560dac18c82a50e46384c11f82d68adf075400187ad052602043d981d50fe215bc32d84ab895610e46378bdf0aba0d3c7e7854b252231222b7c31702f60a942b792288fe31eb40ea80810cc21fbe6378c0f1e6621cc94888a304e631223e9c31702f60a94345856f934e15bc83c8219022600723dbc59518d510e694884388f5b0684040478d84561b82255c36109551e0600385688ebb15342b28f75115d1d3e14693348d2f18743d1404b8d2e237402547198f6e3ea228cc74f115a146232bce270526093a2b9c0ed1965012e02588548ad3012c455452d809641ba293c04b0ae514660258866800f012c00344bb84320f52213c5190be61e221c8c20d0f190d2e38e872506190aa6042936c854f0c74149408181020a9c0ea408b9e6e1ebc0c5808b1fe50a9e633800102e22f72117c35306be0dd443687af1c2e19341068e2f011714b411740818a4e075404582a9090a02049d7834b0fa2109a040c1d5010211f494e84bb0ad221b44398847113a3cdc45182a70ea22ea2153c5570a9a062c31f90eb07224a3405685f70dfe108c1a9820d045a05b43a885570a9a143445486f7054e2f822b4cfa511ca2ea225dc1d5090a0d2e0fa8c4c81034a74040856b03ea2d9a040c04b090a15345cc8c4d13e2)))) (q (q (ReplayFast.packedGroup 6 0x146c01b8545094e3e8c300809188fa288a019c00d26a2032c2ab825f0066143409885da806700349a880cb0aae097c00693510196155c04881310252054c0cd81ef1f4600ec13c831f01922e5421186170c02116c01b8f9b0c7e07948e98c44801b0244006817d02b600cc958850d065221b44398f37114617942b3835f090a1c145ed4033a08a45a41c684f300663a5a1c6d169244e0f320adc00d012214340be92b10a16056c95583ad0c4e159c45a8f37071a17921d6cd7f1cb6088c26283c5076616b478b8539094e01841d6845f110603147cb81511f4600ec0238f0b1be639cc04192708a1700340be850b006700cc955450ba2d2489c74b84ef079b1294255920e82fb04c40a98321012603140ad84df0a4a09e401d84110b35056e28685da812704bc094850a801b024400684f50a36189c511403d8db61272014c4a7055608440a691f0801b02440ad817d2562024c0628029001a189c01e81510a7213b423381399e3e38f409c8e58807b3f0c01d803d211a119c1e6403d972a0f3423386528053024c062817d2562056c0ac8343001a00a401d8099007a05442b682510a7604f602781ba80534aac2da85d7063d003600683b30b5a13c429c80290c1a0542049c17d02b6024c0a7814b018204f401b845f255605641a0834323e200741df84f109da4e1ca10802905ea127436b86cf061a09340bf9123063e1eaa22fc2fd094e4504276413da5620ecc2d684f1211a4e1c253875f05fa0074a1082f50052126435c8577074e1cc420e87ab011a0c7a049c17d0122056c2c092430b5a13b41df809308be05343138637063e175c2338f1f1bde04f471e45d782b2060c1a185d7051a093a31bc5b508ce197a313c48b090a30b222fc0370a8a450422f829f0b6a0c7c14681828b6b143413045818a72129c2da417d8122056c098812902aa054c11d80c50c2e18dc0a8817d013203245ca8581051a1ffc31f91d30e0a2fd22c0c53b093a06ec48385df20a6160435c417d82a608ec062863702a214e430b8131030605f49c3833f120e052411584010dae0624129417d818a42840be861d0c4d05f606287a10f52487418f817d009918de30b803702b6054c11d80c5026202440a68fc3219e060c2b88b950c6e194e0f28c4506ae2f4a31bcf9b053e0a34313c31f04f1060e24e85fd0305185e0a9823b018a05540948131076601d49c382af274a182c3068151067e14e429e8149202518367d1803b0839182e3058617004901d61d98499109601d4307415b8ab2505c0ad851b026e1274218c5fd1dcd056e2ac815b086217ae1de875f09e1056e02294170ab204a40978153104220cc218815b077a1d7c24e860b109d0e361af8595071917965dd92991779176e1908ee88baf19b41e484ef094a08ac39886050f41171e1b785c68b57129427745898222035a2c1c567103a03da2c0c2af2749056e90786650cee45a42ac918d086213042f7815b09e20f041dc88210bfa20cc1e6cf1f1cb204ec6f7415b8cca1ecc098812f02aa054c8ae882112020314419829e812302442ab80cb26a24a44211856b00324ac412f815b094e0cc42a28037070a0ecca1a86b882b713d421181171f4600ec023860108b611f424a863f0cf2199c2b380370a4a22d445c854522863cdc3fd84a5004a0f342f5879f0c1a176c0ad854903161b2c58f43cd83260d842c04193879a064a2c0c38f0b05097e211825f094e15142d6803684bf15e421182fd1f4600ec023860108b6125423386790cce00dc27884c104be175c3b785e50642008410286531dd115e621185d9006e151425284a71f46116c33c8667004a0ef497385dd09e1006609481531f461764300803708fa3e6c00c92e6830737bc0c18e2a866318dc40f41ef825e054c0d281e920f5066e9a8867b0196155c0948fa3242902462a48090821314fc9614091898a066c0488109026205540a981ef066115b614681e2847704bc09481e904750cfe23d92e908560544133c0c5034907be09481310aba085c2b8823b01920c7c13387351bca1a240f78fbb0fad099e13384df07660ef43d287a90b56189a133c267069a0abc8ae85790b024e1c3d1851b0c4d099e2a08ea5006d042604884c52562042495583308213066c0488109018a038c0ab92b1098a0cc43b18267067e0a4c0be831b211e1d5c4e78fab068e1e8c0d18250867f1d8c062828d067e13d4277908d0a7212941de912b02a208ac18a804725d9099e26292b101220cc41b0819b0212055c133856d0766119c2fe8eb48adb1d8c84684f309ea146c29f881284cf1d8c06292b104ce0ef42b6912b062a0d1c15685888adb1ffc18d87570455099e2ae908d09ea1112084d2b105fa129c262881106620ecc23682ab006e15140a68108847704a40d281170182054429d80aa8193085c14381e28123066c3d98559008a505c11d8091026204a4097815502a6208406288330e8e011c96f86770cca099c149829f1f3612742b6851b0191099e2ac8217089a4cec8b24091a82e4ac4149826702b20d041ad857b0766024424e8099018a0a7a2bdc55d03de22cc79a87dd0f821f6a048c3bf07662084048849d094e0a7c0a5810884cf505c95882930ab215ec25284a705fa03143a38267008e086c96f8677004a0d8440a457b8f66151410884290fe508ee11d819a8adb) (ReplayFast.packedGroup 6 0x1e603c83b3006e054c2ab84dd09ae084203cc07926a21434065855708460244033407982a6007c2ab8157011a01e400284ca811b4d44065851b09e24234276938723c6129c2c093a50c16183203cc153003e4d442ab815700f20c9c04684a701fe0cc427980af0ad606d2057c2171a920d32046d3510196155c046811680f34d44065855700f202bc08b84a7066213cc07381b5a3b20e12073c217050e092a057c0cb0aae02361cc8f7e80f30a34399401fa6a2168c08982fc801b003425c801f01964d442d181ef015e05641a1907b07ae02341df8078811b19ec7b18f9104a101e600f9351001a032c05784b90b4607bc0ac834320f60f5c95580e70b8e02340bd81b50a4a0264a0f8078836b007c05785d882b74c8c75a408d82b20d0c128824b0ce619e4333829302b601e40469057246e217c55a415b836a07848078ab5094a1bc427940e7803e032c00684b90b4607bc2e393510aae4f2c0578159068600f483d83d701ce0eec1e083a5201e04f6333842508b5039e00f9351001a032c05784b90b4607bc0ac834320f60f5c2e3803d068a4aac03793cb0aae108c2b585d925ce1cb42a283a50d1211f49d9863f0cce0c8c260853309e2026427a817b063a159c55a88b5117e1bfc1228f3710ea1ef47998c1c815f003400f85a309720bf2037c7231ec5019e22a929308b1007e00684b9003e019c0a580c1018a171c00e82fd060e0efc955834106860d6c03780e722d21c7c09e80af02f649a4907413d8a4a48dc276891105e9039e95583bf027a0c940bd82db01ce18b491b413d83b20ad425284f281cf4aac1df82db05aa18b4192921909e6023425290150a661ca424c8577283101be1df85490af601bc23e86270a365082037c3bf00de13c407382431d6e4c5471b40e785b61e4416a406f8a3645540378711093902be16a8325011a01e40da81e109560932037c15906821f141218eb480cf007c00684b900ce01bc3a381510a9214e4073813d019e055c17e80dd030a04e427a8525208a056c27984af0bba099c34d81c1068e0b6c057804d00f60a042428811067e0d7c5d042818c52159a0e0c301270a100209cc18502a214e425c84ed09de16b41de82b7009a02642c793a7027104f625c80e702a214e43a392ab02b20d041a191eb02721494822890725d213cc24c804f0c5a195a09cc1510a721d1c27684ef077e18b417b818505b5039e0a8853d0e8e0a042e380c91ea6061409e92de80df019c00f800d097204542e381390a4a0bf4822830725560d041a1835b23d60f5c16e85490af60cfc24280e70822126429983ad02f601bc0e091a7081d0eb61258251052641240f0919881cf38ac70c80e71bde02341928ee6867f317c22b8c6085bb12e408a82fd23d60f5c8b48f910e3e092c128867109560a4c04681b50a6504e600684b9022a0bf409c4183822a01c41dc81e906020a9c11582508273007c0068067255605641a191eb07ae0efc27884ed05ea12944884067803e003425c93ff00ce054429c81390a36060c15b833f05fa03740c2804d05ba0264279831d0b1e3e042338df108610cfe2e380c9030a026402642b7a43a1fa20c1c51b0a7605641b7803d073e1c4424e81830376241c04c85df02f6099a09cc06702a214e4006801f097213b4277833f05fa0ecc2338185056e0d1c12883c90bfa04e21a5c31d0e720a4c125433f82a214e427784ed0a7605641a0834301560adc1df82f6856f061483c879105b5019e00684b9022a0bf4033851b1f86007c00684b9022a171c9ff8159068600f48f5871105ee12740c183bf216a4e6c04c4067801a12e408a82fd00cd0a9e002915e80cf007c00684b9022a171c9ff8159068600f41d3806705ee1c441df84f109da0bd43af804f1e8e099a033c0ab046a10b4260403d86860d040c393a3270a0a9c125401f801a12e40a98033003e137c0338525007a054429d819b030a241c0adc41108060132033c01f09be00cc0a9800d0972146c03381510a76066c0c2833f08ea12741a586d70d9e461205fcf1304d216bc77c401f8066054c0aa812f0262003425c815b003e019c0a8853b0336061405f821705020324128813da0921bd205fc00d0972054c019806702a214ec0cd8185004e04bc0aa815b0562088c2868e1b1c5a39cc04e80e901ce3c7c6f98eb7007e3c2c15b8831101a02fc21d8f270db604f21c6c50d1d6d019e006803d82a605f200fc00d097204bc0aa81530066056c2a48131279605f40a8853b0336061400f803d042e0a04064806704a21a241d1863f0e4a16a43d084e908ea11f4194886d10e23cdc3fd818b0d8e321201ec4b902a600cc0a8853b0336061429c93cb02aa00f419f814904ce0d2c2e480750fd1099e35c804f0a31007e0068033097204bc0aa815302b605f40a8853b033606149e585490262157413382170192019c128868907461c942d487a10e6a13a43eb8475003e2462133c00d0972054c01981510a76066c2a48155007a0d84133403d830a054429e853b27960ecc1de803d068e0b6c39284b2807b0614a158251007a08ac027847684cf00cc0a8853b067e11d4344847d1f79066e09781a503d202aa0bec1150125056e3a3811522d207a4165844c80670304133400d801a155c06593510066056c2928495099618046b98ccd081615ca0adc42309ea)) (q (ReplayFast.packedGroup 6 0x9e04e801f00ce143400690cf01fa0dcc9b0813100f2502c9518027022a011c02484e9064239fc7668ed51b9e174c289924881ab0c8424e85fd1db90276006809d01731384951409d801a035429c80e7206a1db41d983c5003e019c28682231f063c5c2ed81c7029e054c25c8e8706e601e470d8e2d201a009c04e80b91105039e06a853b26a2019c286800d0a4a035c27480d90d4a509a06cc49d0bfa3c7a06bd2a3001903560198150815f4054279401f803e019e141800c80bb108c0334029905a49c200fc01f015e02f400694170ab21ed402e84f526c200a422792ab006608ec190940b0e8e20cc0de80470526035410287e303da033431d854480534d842ac87b502a6117c06288330e8e00a4023832128161f8406ad4170eca1da422484ab019a081496f405d815e003400f941726c24a4406a848f090a01d45eb8b9d069e0d7c2a4805d12090356057801f0ab200343da80d5089e4aac019823b064220cc13084db09c21f8c230860881ab159c45c8819003e4a44022800d015e02f42ac87b5019e038c0a980d5015a03140a5818101e2117c253937b00f608442318daf019a112206ac00d015e007c06b80298e8e054c1b994170ab21ed4836876d00521ac41088079094a011c25580d481af00340a98567116e4a44022936106e602f42ac87b50642502c06b87e304221ac491284a50b02009476e8833019a36ba06bc7470216209ca0b87650ed2112425580cd0f9216e496f820500f6051a05ec66522961f22057c01f001a024e1b984b92522011403c80c5030a0454419804c80f31bac1834077a53a003200fc50d003d01d6247807680334a8c1b987b50aae032c9a8801904be108c7e0401f803e00341c7929d06e61f9c3b683210f6a3f6c77484d909c2113c912846f1dce1514242855717ae162462c40198972006200fc00d012612e41b9838f26c21f9c9e1940b0eca15240828fdb06ba015403c818700ea320c39591d30dfe18fc00f4075801a0dcc3f3876527863f6c02a8187097201e4049838f020a0d7439a9361281602bc31f867923a631642428074815f0b3400f409386e641b43b692ab0fa604c4048cfcb007902363438fd706423bd203cc0c1018a12a203ac00d0eca3f6c02a818726c21db4a05873506e64f0c2b388b7104e1fe43c386ff003e16cc03a8293064a4dcc1254075897201d408c84e1028212dc7854075860e489408a804d1e3e023c292401fa5be09441298e2704324dcc0fb853307ad00662d181ef060d0036286800d00322204562801f282e2b742418a2280bb3f64436852f113a0b4a027d42d0281007e006801f009e0d842ae801f00ba003400c81f515862adc3db88bf10ea01d200fc05d003e003400c807915c62b1455c850908fe159c45f887500e211a45554079801a0064386801f0a1a4ab445f887500e214ac7998aa880e30c64357405d8a1a007c28d800d00321c3402e92ab00f22b8c562809115564f2c038846906ba1d7c439872b23a6228c37f863f0c96159c56e847d0b92034431c809280f3017400f800d00321c342ae83f90ac61cd445f887500e20d844728075901e2a6a038c51b00e200cc0be81b102a101c62f7815909e208d403c8343077606040a880ab07ad0176006805d009e007c28d80190e1a0fe439a8153250d017600f851b001a006438684b900ba1cd43b183f915c62b14555835d23a6192c56e80e305fa060403a405d803e12e428d815702a613c403c84ef00e215040c08151022a060c17d81e906960d3416587a4803f007c006801900b901e629c84ee80bb1c34955850d00f215742b188bf10ea017456f8469154d017691688e51551007e006850d00ba1494046801900ba14940a9801f00e212e40c082fd0016045409c408d8d0e013c05e8f2880bb0ecc00fc01f001a0174057401f8a4a023400f800d015f1524286804f0bb604c431184f0811b007c02ec05d001a15242868033015e13c202ec153097213b429c805d02a1007e006801f018a00cc2a4808d0d3a13ca046c4f5015d007e0068549011a007c0a8853902a62044027ca9d0222013a05ed00315be173454c401f82a64ac400f404f95c6035c54e401f82ae054c046800d0032152427a801f0e6a13cc24f853f094a129c2c08fa30076011c0278499024e36bc3098400809f152400f8735017a035431f804f08e611f42b388b5113a3cdc0c58adf06fe2a6a06ac25104a64b7c1a3831503c20c3a05ec09101b20bba046c00d0a9213d404681510a72054c27980af8e6a007a046c11300bb045417e403d854a0c5200fc3f915c62b843848e1c80334a4401e8019003e4d440658557011a00dc02e84230af23e6c033405d811a00dc00c85570846450a01ec019003e4aac9a880cb0aae00342d1811303de171c0ac8f8106860d6c83d83d707820eec02e93cb007a0e9409e802480bb14342a480790a4a38b43ef8b291d0e0b9412d8a8280334d4402e801f2556032c2ab800d0a921434048801902b20d6c594868925cd02463bc8ae280bb017400f93510196155c00685a3022615240f785c702b20d141ad803d0846176497385450a1a0e9434493b3165218fc8e98ae280bb007c065842f001a088c04692470a4a386c7168f17013a02f402e80d51011023600f85d880f32b8c57082d91555007e00f807926a2054c065855704bd) (q (ReplayFast.packedGroup 6 0xbdc5494027804e0354549855d0495099e7eb8215001a009c06a828304cd0b1e09c8b9f15222cb411f8a39176a09fe94e8bbc842b0b1c10a425385de29fa10ac35f001a03f413f82c9004e0adc038854904a60852164cae30e1a09f4514427f9fae03f401382830b2a2b7a10acbf50a1a09fa0c8c2db0c7e4bb207ec0fd0322003410a83610aba092c03885490aca22fc43a880f14722c92125c00d004e29ac5438351059108560d080fd001a2a4c5d08b2f004e02dc95580cf0429064607e81a1001a06441b0855d04ce009c95580dd01c60c2c2a48565117e21d44078b8504962c92133ca6b151e092e1a882e4832316545dd40fd8f66003407e819106d604c4955876304ce1564108853f049605dc90786a1077a17ac23981370db63a7a125d355052212746e08e4b026e3a420c8c645004e00340d08a7f046209c207ec00d01fa15740c892ab01ba038c185824b10e6228c2a4856484970d7c138880f0b2a2cea0c8c027106a152c16e40fd801a06840c8827105a621c443988191146159c12580fd004d0c2e3d99229050e43ec90740fd816e03f217bc55d0eb90bbe32a91d285cb145c70142d58e4e1f22166d17706fa09c61a8890481a70d4c06941bb8a2e157413840318a2a0aa42a588171032223c45c91dc804f00340188027172a06ec165c191059609cc45f88750b2a3ccc5a342cb8b2a2d6a15bc2cb056e28e416992c10b2a321a15bc2b7144e06462ca8b76804f4a7401340e7a40a31845bc8351016e0dd4438881901ee0aa40734031804e48145ca800d006248140c8854b01b615741398a390afa22cc45a8f35111e22743a082b5a7fe483c8b48b330c7e1bfc32040db8376036a0c8d205032210e42ae8b411e6621ac4398f3511461d0471d8566832306ec5af4031804e481400680310a9606441398a27147222fc3f68b48832348145ca8191037708c49594191a40a003406dc231059900c6006803118c2302c11884688063289c21c8b5c804f003414880db004e00c43d982911d6a12749079169076616c434084b122960374071815302ae0f5c133934c80631a0c1658ec105de0b54169863d0569009e0d0800d05221a0c75a8ec1093a009c9518fdb28160f141d9815309ce118473e8eab033640340a788831c42383c7bc840700623a9a06dc00d05062e541488d391d6a12741d9851b270e0b9490791690ab20644391872101b6102483281bb0a8a18d40ab817c85cb1a0c76082e50a960bbe177823f258228e464242ef8a960bbc51489e506a62dc43478b2c85df2dcc3258b7885cb0b94959886d1e6e10e462d80bb18c10b965ac8b5f16ba0d6459342dd8b2a2b0216ac59518ad0b4e2ca8c5e859b3ccc5a542cb8a9a152c15a42b78b2a2dd215ac59518b90ab601c90d4850f0f5c3a342678ab200e482082fd0e8e484c214801a84bf065402380430e8d00e601c882284b71c6c3908312840f080488b820684a72cf451441b7842e06da127d2470e79092e28b8ae0848b14fc108424382a642f211dc03f074d080e0c0814b23e107be3af85e883db2b742418ac483d318c42ea86cd0d71056e0ad8e22836f06dc1a682ad03720c2a0cdc7b50a8904a60ac81290c5610ac0cd41e1890a123c62c870900e902ae10c80aa825704ac42941d982fe080a0e3c4850916216c3138bf7245a30a20e0ca0f049d06c60d887aa837f3ab475783e11d4506c620b81b1083d060e3d481830f5506d62478c58836300fc8a841899f0247b48d381bf23ea37ea0c1c5b9098105f62a092ff069904f62a192c3006d04e62a6854b173d047e25292ff274a009207fc6150e9d03f673092aa81e30fb41f08dd881cf311403d83b30a36183a06cc417007e107a06bc53923c903561ae835f150502f654f847f154102e624286270a56162a04ec4f5065d02362aa83fc80f31a941c24077a28a094a039c423092e11ca033c28d0c2a1b8a026c51b0099015e2b88671231a08f42e785390e361004186875f0c0a0ef42f486e109e601cc14690c0809b125c1d9861b072e0e12013cfdb06e6489200fd1452362094200cc7b5042e104a006c07700ce00343da80190a4a007c011c5570995007e006802700ce006495187690eca1db439a8525078a411422780e3003e1434011814b029e06049bd84b908de10a42318321009a112402284ab019a1f246d786ff0b7220fc0e480570ee21eb202bced31ce23b8c7658edf203e172c8814023803200340138067254613643b487650eda1cd429283c5089e0374071801f0a1a1ed4111802305ee0c840268559008a02f425587470a8a11243e4810b08c6033437f85b91b5e4b7c03d81c900ae047c3d640579ce23844383887f1d950136033800d004e4a8c3b68321003e0dcc0468fdb200648943d68ee680470034013806700324a8c3b6844f01c64d8480d84d90eca1cd400f87b5004605342a2846f1fb5008e29293610a1a1d1c7ed805503120e6c0268415011e0c9414992df0496008c824937314ce298441d8a688033009c006844f01c6019c286801900f2015c27684a70301015e00683830eda113c00f87b500f213b429c84a708be054402b8115078a035203cc3b301b1009e00680b9004e0ecc1e2809d01fa007c033850d001a035c3b6805784460dcc9b080792816045401d804700920c8473f8e6b1d9a3b546e7851300ad) (ReplayFast.packedGroup 6 0x36c1bc8873114614342a48567255a03620ddc03105ee06d400681e103761524249855d038d06ee018800d03c20bdc0da80170a924ac486d81190a1a3f642ae81ba836b0d841ae8c0a81fb12242b340e7802e3e0c07385590f660bdc00b836f001a03f48b4920f0b621a042c3880b0c66484c15782c50a1a3ba426d92b081fb00c417b800d002e03f428b92b121b604640dd81b506560d4416e8b40836b152413140fd8062005c56092b121b6046407e87731851040e173828481cf005c7c18031001a078400b92b10232039c08190db036a071e6308b5f05a2316a0dac51706c214ac17281b51585040e28b81e1020606ee56287731859040e28b83610a560b942f88ac281cf00c400681e105ee005c5608c5d180e2d6c62f854d05a20d742ae8fcf038e436c62b40db86a20d3c59a40bd89d2137c3d04031802e3e0c00b800d006211f42418485017a07b42fe8a7901ca15741a893b90d12383205ec031002e02f406cd0db05dd02f600b803101b20d44242854b053a093c04e80bd0a1a2002018c0170062036c14e80e706a2040c11f8231183d040e14e832f01cf003453f865b16e5036e2a5855d06c2159445f887525660bdc2a5855d0aca22fc43a800d002e036c1658f33001a15742b288bf10ea036c262825513ca2dac45a8f370efa039c2ac92c9238a2cc2073c3610aba3ccc18540db8aba159445f8875001a3ccc5374031801a005c08180e703760bdc12180b7241e036c31f835d00620b32121c2f70376039c0068b4b04864ffc286826f167d090e00681bb0206005c5bb85170ace22dc41392b121b604644b58b528377039c081800d0a96005c13988b5117e223c44e8875259228e417b81bb27fe05dc15a850d0a3648fc18f8ee883770bdc2a581031472003416540e78206003400b829d0376090c96082b718460d7407342438376005c006829d0a962de45a5835308d2090c43988a3013a32c42b341bb8a9628e40818273117e21d445b8827116a3cdc2a58b6b13ca0d842ae8017001a0a7412a84c503761df4958809d02320c2c234875316a10c2e25a8b488377090c1a98b4903762dd2081c00d0a96005c08182f7061629fc197caab06a208c61ae823106f10c2e2ae8565117e21d496483cb06164ffc536432386a20d3c5364103801a0a740818a7f15c62aac32a8daa820709f4081424f890a152c00b829d21b6093a06cc00d21b60362189c0e5077a11ea185ca6f037629ea17bc29d002d0b3686d8c0084c715741b081a68487090c5bb8b4b06ba0b92121c55d06c2159417288bf16ea0d9c5a3423b85161a8c58841b186d2402209cc35116f104265f888af1675036623f848514e102e66da8f312641027624c80d880eb04c4095830680af1c6c012402782a60bd200bc50d004e015c03a801705de15740d8800d0475005e00b802708fa036428d800d05220e3200bc05700ea005c013809d05de03f405c852b158502760138057002e01d40d8800d08fa0ecc04e81310a920cfc13188110d12042204ec057002e078403a81b1004e11f41bc809d0a9a04e462e8c6118120b345ae409d90e6228c4358f35067e157404e92ac83c30d441a98b5c81fb145441e4075850600341b98017004e4a743f380750d060a4439a85170ee23b040f0867e802f03f4013847d002e45a40bb871b0e421d7c1de86a10626090c23942ef8c4e224a03ac0750f590b761b2875880af10bc02b40678cda019a09ad1fd02690b4e27b85fe858f14443cc409b89fa026a11cc3650471094e00680de8497085c2c2423982461c0207ec02701fa17f2032c6710f9d005e00b8057004e0194614848b158101960138057002e019494e81b10a2e003411c855d047708ec245838b14e508ee1c58b4c8473189c5624065804e17f400bc0fd0ab2019400683b30f6645a49079227229619a40b48229230e1bcc21584f30442055400b40fd8766009c23e800d22d2483c862823880af092c11d8027090a11fc1298057001a2adc54280fd14e1015e94e854b090a11fc02b82c706c215742758a70858f12144494253849617f4013424b8476009c28d847d01b20a0c241848508fa00345468a79059207b4138855d070108ee01384850476092c94e854b001a0b2413e82530aba069c56f8a8f01fa29ea129c2c904a62b8a125c23b0a96009c242847f253a092c0068ab914e2491c164855d06a23f62125c23b253a152c013848508fa0034164824b151e2b8453d855d06a209c47ec82c710d50b261af83611525092e28b800d07661ecc2a58027090a11f4164855d049648b40d3868906a20d3c9dc8f3114de261453642c9801a4a742a58027090a29fc194835110da069c44e852f00ca0dfc54e4065804e11f4032423b804e120c242823b001a2b6c54680fd14f108ee2a58027090612140d0800d03da2b6453c83610aba08ea163c4f5066d099e0068a7282cb0e1c0b2423b86a2069a0b2c21502ca14e43e4866902d211249b841b186be0d845d040d98a360ecc30d860f04ce06c420b80d9119208ec2d992ae80cb483c32e86690ab246348b4804500c909261d9851b0491099e1d9851b0c3611d433e80d08497145c594421582ca1f2a07ec35f05dd009e07e84c5001a085409c82c706a6099c01382df04960b241b0855d13ca2dac17285651eea12d2164cba125822cba125ca6b150e))))) (q (q (q (ReplayFast.packedGroup 6 0x4d444138f4e82eb05ec0c38ae306be09f453e837b10d621cc42888a302ea0b4c040417582ea1a2428690250ace033c24485d9156d061e2ae91b703f6246413e88a305a6094a082c65b0095036e1298501071d01be35d835f091e0a4475a806f16f212549598c4510e6228c13d406f891e3ad42ae91b703f62464451849504f63d72025c04b020a0dac037818715b62a5c54687b306320a9439180db02f621e453c863f06a209c492f9454830f05ec9df9303059205ec1b58a9b15c60c6403880810a0215240c284a11166029e24b842304dd01be0258105030e05ec140930300de2e0c5f7835f0aba029c280929107162ce2053d30317de15741298227167101be2aa93030f660dac18c82a50e4601bc7bd922909360b5c29a82910cea198c87d82212692029c0e7830f1f4e50640ef81dd03661e9c14f8f9508f50a060258105030e0a145f6418782f64efc14281b702f6037c0c392ab0a2a021424580cf05010a1603881b7010109be2ad8f35114e1f7458b86890e6a11cc1d49130820b012c082826f15b6058454b426f83d62aa4137929d15c509be2ae80e704a609f43c2940c820b012c082826f17da0ca443988a30ea206845f7426f84de05860b0817a84df05ec60e835d1e6621ac4398f35114609ec61f826f190a0b4c13fc7b504ef008c06f426f8aba039c3ee80df0d120e12082c10502f609bc9df8b8684df05ec0b08b930fee05ec0b0875104fd07ae9df817a83c3125c17e8273242e1cb4335844a820b05ec08281e1117e21d47998271178a4a4459841e182f6041413d82d3030f037c9df804d17a104160db816101be094c1418105117e21d47998186820b09ec0b08751020905862aa91c4820b0134622404b809604140f08161170507861af854d0f763e94435887310a2228c0c287510102094c03892ab16722fbc067902d0d124092082c04b0f764c0c08281eb15262a0403881e1010107ae082804b260605845c481e106c215741a9854d0f7602041298b2514720dec7ec847d091621ac27a833716f905862a687bb00e207aa082c04b06be4c0c0bd854d0f763e948e988730c7e228c0c28751010201c42ab827680970a14082828504de1eec064808105060324129829108d221b41ae83530f5e3a7c69a831d02c20a840258bb685430324129829108d221cc451875115ba3a6c5904285a53a2e5413783530a9a18940bd87bb050a0202144c77b04e10a168e9863f05090a1e1a9854d0c31012e2ae835d06a615348e9940d0e5638342cf886b0c5e3cd458b86ed0e96012a142c5a30972125c139427b8a2a131a139c55708460bf49468475077e030a137c54d0f7609bc5bd8bc31f4a05ec43988a3030a020494e804d178e2efc28a852a84df09cc13d8bef04de039c12982911a7109ee1ae835323a6503443988a30a9a1eec0bd81850aae020431f875104ef2a74026928d17a602b428a80850916160a139c7b5253a09be1ae83530a9a1eec54b817b06ee21cc4518185010214342b3802309162f32045c08b10d909b66e68dd107ba372212fc0f104bd099e1ab8b6c81e3099c078821a84cf0f6c1f383e91bb9097e6d38dea8277083c77a409585420254718813b1b5108c63598230838f0a64127416989fa19820b2c55f038d002e0b48fdb02ca1a7c005423f86ea05bc088823e84ab14442984251976230640cc8b1c84871a24121408d8cea0232127cf5b101d08f62ac91d704bd059619c8164824b0d8409240558d560d2402a84490879015e11e929705c61b141a0824f1f92015c3e4424f8a72199425587c7059e1bf2125c655115e43444854243819e4092003c0070e921d142b4405f86be0a6402f8270847f3d6415f423191be094210dcf031e3a0f8c6f641f19da2385421b8ee6820f0c0c1ca40c5a41e19a4a0b8559070e1ed41b681f1018a041a005d2a300161dda064c54d030a0d9c45f401980320aac06442198ab608562a681ec83e30e1c10a857503e1085e1b687e522c20c520b4c3871fb64a8c34f876705f205a416a41f18d3e114a048c319054a0244345821b27461c741e741ed8a2e11120dbc549036d039e280855d06ca1d3407385290fbd07ae0db808082f715240bd40e7a2fa048c07341bba7fa06ea0f0c5010a55002e7ed869923fa4a8c1b987b50de21be42e7834d04424c84005410788a61a7c08381690e3243c40f88220838f048c3a682c083771c8c94f8319054a19a432e9451039e1a5a070c28906d6085c07041b586d60c6415291b509360b5c9d293a3054e073c0da418784e22d220c2c55b0c0d05ee00b81b701bd03161c386fb0cd23dea048c68b063202449b9401386be203a005c013089d00260058009018a0a1a048c17b0f6a48a410c836d054a4e940c3818505f20f543f18091089d06c610e81b0836f156c28084448193032417d824a81b70a941b5844d04324e9406d41b5897643fa0cfc34f02de09b419d82b8801f0c6c14581ab10ee003c8b5843f1c49038607087190cda08ac0f5882a81c30a2410b836b1086067c06081b7069a09ec07083d881cf1d3426940db86321c8c9d1849b039e0f5489840d98da2483a018c35306c214ac472868d10da3cd479b8277162d005e00b80e7240600c417b81b501b2036c1a8877f158a196c62d40db801a099c32d8b5881b300c4073800d05ee06ec0da801727fe) (ReplayFast.packedGroup 6 0x4f60058a9511522b52001c00b000504e63438d988193002c55e824b14ed030e00585988003002c00040bb851a1e32036c50327bd00c63b0800b82f6002c9d7850d110202ec036803101920e3c5f7408f8356188410281ad011e0f54389801c817700c4064806d11022a72018c17b00624ebc00540318fe201b401881430a1a01b41c78589190900c605d800b02f6032414e836f0f66155c2118023256204e49098545018e04bc0fe915d018612949d985b10755002e0bd813d277e002c2a4834f0fde00c4005806d02e904f609e855d00161e14964413d806201b45db806d0cb62a4a018c0310aba04f437b4079892e42e41df8078827b00c400588bf10ea4b2203cc073092e155c211813d24260ef42a280c3094a01e2018c00b0b1200c4005806d030e07ac0c2835f069e004c2a4850d022214bc2ad870310da037c622889d009a17ec6434187806201b40c3865b1909061e3d9806d02f6002c0c380df004614340d38c4106be0d3c3c141a78a1a002c2478567117e21d40094031834e01b40bd800b15c607543d9835f101e008c43993bf1572228c0188adc834f002c0c3c55b030b0d7c3ca41758b122ef20a1c58915c501b6036800b245605ea036d29d0b12050c0ba81a1036e037c0bd832910e6228c13d806d0cb630fa0bac14303422b6c1948873114605ec169803101be01b455b41438342050a0b9d0a505464ac20a1c58902f6050c0ba8143069e0d7c1bc8873114605cc0bd87b515be09ec0118c4282e705ec0b98175a4562ee20b9cc710a02156c1af838882870ac40bd851702861ed47eb80230642430a0a1c14301bd012e18d8131009505861aa816f057d050e2ad86f70a921c3c85b9364813b4554118404d809a027201ed3af007903c627a80f082731ad4189407586d601d207cc50d01f1044e0058b80821312741e1410587ca074440340fd880a5032048c1b910b901b62ab8091094a1ed421192130eb601b49aa400d84e2497c00640e78db6483a06dc1c50e8d02362ba8577011903260bd82b10016028405dc1b701bd029e1ff85e881430dbc25c85a305f63d2431540918f6a23fa03cc167251901be24b90ea80971d8c7df403da2561f3403940318a1203f200bc373255641b41f9876d026200f418b8fca801b0d44a24400b802e002c0188b8903420032018c00d002e012c0058b8506c200c49598b2504a613fc39f83f90a964a445bf4031802e012c0058b8510e6228c2d2400d802e002c5c3804b170a0034592821904a5003600b800b170e002c00b8a8100962e149608b7f0a9a00c45c487b503da16542ad848b01be008c5be400b802e01bc006804b00f2002c5468a8f02f61ecc2ca8329091221cc54288a300460b4c06f407980f205ec1a8929114d501e6549855d05922a3c2a481a6801b005c025806f151e2a4403c800d014101e6037801700962a3c5488173152629ac5488a8f253a2a341488fdb0c9a3b04355932a80df012c03780e7012101be00b804b00de01e405382530ab608543e880da814f01e494e82910192087a03cc07904a6156c05382151779029e27f83610e7e15243ef407980f203245de80a18432020203cc0c9256a0202037c01700962ee42a6835300de4a745d98fdb091e1a2479c864d1656094c2ad81a880df012c00b8bbb03ea2ee200bc07901ce012c03780790142005c05d80de802f1ecc00b8023277e143429282911d6d028654c87b306be05ec9df929117d62cec24792b310e6228c13d92a704ee2f3a03cc06f00f2012c54c8a9b0a9a00c454e83730fce1cd41a9917480f301bc1af804b00f2094c05d8bf123a63f4431f847d090a50445ec4079809601bc0538b3d120a21cc451810505a6037c7eb80790522028203cc01700f2155c2644105967a05ec2a4890510e6228c13d886b10a20d7c6fb826301be2cfc5e985d904860e12053cb3d120a21cc451886d1e6e2cec0848bf117b21534144827b030a2fcc13f8bce80df029c03780e7a52205ea053c04b00de02460bd93bf0522024410f406f809601bc05380e704a602ee2ad80ba81cf003417982530ab60d7c1968ade814f01bc13e804b06be029c073854d06f603244398081114637da073ca7d04e203244398081114615246fb40a786be2b7c53d854d1c2e2b6494e8ae1051229ea037c04b00de029c1af82530ab60a1c06dc2530ab602ec06d825280df029c1af80c90102156c286806f253a0a4410f406f80de0e2206dcc87253a14041c78c82814f029c129800d02f61f442ab93510b46044c28f850d05fa14ac0a187751e56036a053c17b019202041af85570846087c28f850d05220a3c6bf852b0a8a039c24f836b062e029c45982d281cf4ad406dc0e71841032600b80918972168c04840bb8a9207b2048c01705fa1764292850d1d6e0a4424b92170da209ca037c3530271012e0bd806f0aaa041402591c51501012e082806f009605ec0b0929106be0c8c1bd886b1e6a09d40d08a9c80df012c037854d020a024454080bb14d6094c0648185150622d42f381b48177153470b80bb01aa243403888a3030a0202048c54d06b20d7c7d28e1710e6228c0c280df04a60a0c53f406f809605ec0488a9b01b62a6c5c3848f167a01bc48287b510e6228c13d92a704ee2f42048c04b02f60414548818715c605d412980910a022aa4799812310de)) (q (ReplayFast.packedGroup 6 0x19a41148131030900ae00b80030012083c343813b06420c9c16f81311cbe00ac29280f9003d00ae0e486bb098a0f141d9861f1e363cb403088410b8a063474581db1ced008e004802b00461ecc10781388057108c00b80090a4a03e40018497003e19bc06387be803f083c8dd4017802e087c00481710509005e0048285069e005c0fa8361003e089c088802b25620b441bb886b10da3cd401782c100860714287802c808709249aa82cd0e6a476a017c009050a005c01592b103ea0d841a7837710d621441689291277e09ec166815d08ba033c95582d2805b0e4c267402b80120a1409882d30532007c11381190222005c0fa8361069e1ecc40782f310da21bc42b8827057204fc0a0807b039613d42878243038a18841d98023008a107200fc01703ea0d8400482850efa007c08c813105a60bbc161401f803e005c0fa836100120a141a792c902221444387842110da21bc2dd8857104e1fe401682bf028209548cb85a700a6170c082401fa5620b4400b81f50efa0d840048285069e15643d9868f120a21ac8b4920f1e6a0ba42d887d905a6461c39a82452555005e141822700120a1408885110e1e003408c813102820b4c412885705c10036387851102220d3c95882d106be2414435824f0ee203f4428833b052e1cd410b82d2801300343da83730056000400482c1084602342aa819b00aa484c3f184e70b460c1a004c00d00560a0c00f837300020b34113801705a60d74004827b06a20ddc437882710da211c43588610c9e12e42ac8511005e054405687fd0d4e0b4495880e50d6e0464081402f82160454035402b803e0024006801700020b4c166821f04f615443dc401fa53a0032004c00d253a0034049800901c603740069361002e00041eb80d5059a087c9a8802b0581002600082cd001a4d8400082d1002e0b4c1b1844f06e600cc09485a300120b04015821e801b00341b792b101ca0a740508119025e00040fa82d305820b943d8801f008602b4019827b06a201c416683790c9e21ac4368861108e08cc105833b067a040c180824105d60e8c14a802f05dd01c6006800101420b0414e82e5256204bc00f8043006609ec028821f008a0d4486d81c527124ffc11382ef01f214941c9873b1e1213a4474405186a201441bc404380020b040a887470a8e030c1a9837910da3cdc3e188af0c7e0bec421827a803f052c6e383d6801b000400693ff05a2007c00684b900e20b4c16481f52796030c23483530aa221ac436872b1e6e1bfc3e1804302a202b4044827b019211742d181e10599022625c807108324d440c0818905f614cc02680988087030c2a8835300e20b4c234886d1e6e1f0c39586ff10e221141688557029e0b0417d80d3009a09ec0e284190486058c0cc808903a5007e00681f505a24ffc25c811505fa042c03882d3018611a41a9855110d621b479b87c30c7e010c16682fb0d1e11742ab85d9100609ec10580cb003e4852021c55106a601c4169846910da3cdc3e1863f0e561bfc437882709724f2c02681e1038a0b042df80d30486460c13d400d801a000416482270972045417e92ab08ae0bbc10f855908ae087c28882370ee10036000800d0a22089a006c17325560a940958075019e0374000858f05a2089c164824308ae0ca410f886b10de1ecc3a3800910a21fe491480ad008609ec10582db001a097437f81cd0f1505ce00082ef044e0c5410f83f50ee1035e1ce80d68213100414681d8820f02dc32a884d07210336051823d0f660dac95886ad01ca48ac0b990a50d6e04b43b581070612079c08480cd240e087414a938b0959023e18d808e81170d7c106808b04e1058e24685e30dfe064205fc323017e09a40b14323817e0c8c1ef83c71bcd0c8e6ee83d31df904ce3b1860b07721ea4846841d063604cc962431d86c247ea18bc4a7022d01de3598076862b1c242a88e1c862741d41a6430b8bea165c194410384160cec0814303859e0adc987811285f70b3410f864b058108d6436886f1e6e209c0a0810b26a21d1c1608647043d06b60d6823526f20aba17cc3c90b5608aa128c5570c01063688a818c8017002c128420f8016083a17bc00b0a410bce005887a85df002c34242e780160fea172c00b22cd0b8e005933685bb002c4e442d5801628c2169c00b15450b460058a8a859f002c5d742cd80162b42165c00b18a50b160058c508583002c55e42b780162e3a15ac00b17810ac60058c02855f002c5fd42ab80163052153c00b182d0a8e0058c188543002c617429f8016319a148c00b13750a260058b36850f002c5ea428580162a52140c00b17c909fe0058be684fb002c5f4427b801629da13bc00b168509d60058b6c84e7002c5ab426f80162bc2133c00b15cd098e0058af684bf002c58d425380162c72125c00b160d090e0058a64846b002c57e423180162c62113c00b15a5087e0058ad48437002c5cd4219801630ea10ac00b18a907f60058c8083eb002c56b41ed80162ec20f5c00b16dd077e0058c3c83bb002c61241d1801630e20e2c00b156106de0058bca835b002c5cb41ab80162d3a0d4c46d2285069e0058be9115232020c3c00b04ce2cda078c25f01e2061c10d83df1e0d061e1f589308277002c343813a830b08d48c3417b9b763a440768e0a82eb002c4c1414380162d3c5e585c115f9) (q (ReplayFast.packedGroup 6 0x6c01d929d009a005c004801d25620a742b88119005605d4172837510de209c287896a803b006c01d929d009a008c00b8009004a00a401b853b00560154042802d077e11c423292ab006605640a78341068602ac8f8809d003a01042b68099063e09b2020c1e90c3a1b540e040338052006c01d804d006e002400b8025253a00ac02a802d08e2119435080331a8e01047db861d01320182020c6a11a8e1194238804101e20e7c2db80bc80830264146815a805b005c01280850a72006c01d804d00120104098803302aa054c09489070dae1b3c36980770ffe00b2020c69b009213b427987970ec6130402091f5010e180a020c0ff0132017c36b83d0806f00ec01486a1004a006c94e804d0046005c004802b00aa0acc0a88075074200cc06080370082019c9098545003a12941df830d045618442de817f0059019e34d853f08d6118402484ed09e602fc3cb84c10132421c03480fe8083008c0a880330036010429f846b09da1e3c2794041806e008c0a880c1056600ec004921300ce4cfc17e801d068619b42dc83bf0b1a093201bc02302a20d142a180668053006c01d804d008200dc014406780460acc019937b060d01060048017003600ec94e8025009a00ac042853b00ce09fc13e828706a60e4c287848111ca010443880f5111a033c8ea83ee80cf002400b801b00764a74026802b008e13ea02ac055008f0d841af81ec80530094014854500d6011a02ac05504fe044c1438107051101560888054808f009400b801b00764a74026800900e202b401580470552019a038c02302a101ae2158023056605440d2806b077e11b410183410c5501ae0118075003600ec94e804d00120124279802b07421d7c3aa80bb005b02640174029804614fc2538029005a0acc0a882fd24120602016c47d002e002400d803b253a01340158085008e03d4067802d05e9011e0ba8041903221c440b8f3706f60d840d3402d802e002400d803b253a0134015817508fa0214011846725560b8c0a880ad01ee2064438837a8053002400b8025003600ec94e804d0056129c252853f004643cc23982fd077a138c26b84e500520acc37240298c7e1acc17c81a3005a1e9c078809903ee0c6c0df82e3060600a4240818701160a1a016c61d0db2026404a40258076125c2ab84230036013401b80792426151434d86a1094a059c01280d703c100a610c84fb04fd008e00b800300520ef4013802306d60dbc1ad80090216006c00b8177005a0154011836b0012011c18f804106de00a47c083bd002a009c84883430682006c146810903c612943aa81170bde1e7437e405582ea0dc2023c02306de0dac0148f81077a005c0048015004e4244085801b008e017c149817700a9017e6dd808503590156a07802c808f0104011836f06d600a47c0801700120054013909100360814103804700060a340ca857703060104011836f06d600a47c08017001200540139091040a081c00d8003051a48d426e87a28083005c001801700120054013909100460dac1b7801b0c3a0c7c2828157029606f436c93c7051d00a600b80030052005c0048015004e4244011836b0036187418f8040809313b43c984f28083055c0a581bd0daa1b7423c4029802e002400a80272122008c1b5836f021600a400181570dde3f0c0c9802c8053008c0aa80230036005c001817702ae17da013c01b004e005a011c01b002e008c013c04d0005008e01180290036002401d929d005605dc1de81490bd61a84013403b8006005a011c017000600a401180490076079400b801b004600ec024802900aa4a740208009077a05dc02f80f10c3a018407280850a1e370c6f586d9051e1204a08806785960a1c374821480c34aac18f82610c120f6c1f48dc880bf119c0ac814d1f35015643e8085194a326c1f08ca68053006c28d803709ea042c01481590232222c0a0402f863e1582014c14d005100b60db82af171608641a78715038d00a60d480170006054c07280230082011c0048015003600a4302879f0c3a1e4c30881c309e6423c252817d023e009414786350e6e368c13b402980364a7428d8023008e012401d8009005214fc016802f282e483c09b86db0412010e5d68142805f064c015c1b70056077a016c049007611cc05f86a1036e077c0bb802b8dd20862014c153003600242a2821108de118c3b191e30dce0c4c36f402380124d1c00d80171d66045c18b862b2562053401180290a8a3e4c8a0821108de118c05c875f0f261d54001822b0dbd00a628d80368047002418b8eb30b5a00dc22f401b802e006c94e80028037008c00b8009000600ac3d98559008a00b41d984990052010c00d83270c3e106c01c81f705fa484c23786e6805300bc24c90db076615643d9815309b64ee421581a50072106c0f4920e8037005c001802d0932436c1d983c5004600ac0228009098a010c071801b024e106c0b5861f038634747468e8f1a3e05ec6dd8e791416020c7f090dd1cca09bc420805f0051006e0218017000600ac016849921b615643d9800900720bf4a2384a724260844214846f22d23a5c378836b00ea1cbc033801a8087005c001802d09320ecc0158559015e10cc9dc402f89320ecc2ac93d9082e00e430f92c5288e04bc068402d81f214940158559002e000c00491691dd2483c913914b0642) (ReplayFast.packedGroup 6 0xec0ea81230e8612840a282ed084e1e2426a85ed1ff9006600693ff044e0ca44378827261a0072006c285001a00640178171282e087a00cc285069e00640fa836106f200640fa805f06c21aec006886b10da3cd479b87dd006e04f434482d100760bfa00cc28502220034111834f0032037c194886d10de215c44e88270ff20a0c113870f0a220b1c12a830b028e0afc0a085f300a620ba00cc28502220034111834f013613f410f8057044e1c3c18582430072503400982d300320b4201cc70f094221b44378857113a1fe415f84bf097a01b42a7887e8057157c39f850722fd0036142834f0012075401581f506c200341bc886f104e044427e804e8057002400681d52562003401c821f026a089c142802b065221ac4308119236603341694039805600bc006827b09a2154c031402ba3fa003613d828505a200ac017822f043e0a14138886b1e6a00bc01b81f50146089c43788270076075428381110922003201bc05f236d00ae168827110da3cdc0158227002a04f2015c6bb05a209c44358f350efa00ac020821f018a00da015c2d104e221b479b87bb0279009e01381df05ee00ac0e88257007100ae0e28001004e019c00a802a804f010c0e88027055e0bdc14192a30d2a037a021c2f7004e0abc14c835d069e5034435886122f600e600482a0804f071400182f7018a05c410c40218f0e23dc1fb88fc802b1eec35d804122d21bfc907867103764c0c01c801503ea09ec142824306c20d5411f4015a41e19bc0dd8671002a156401c92c522d21c6c37f815f02ee19a432e81cf02ea0084013828904e604442a782670d7a020c4528ddf1ba64d941c9879d01be04cc0d540398376483c338801502ee181411e86690cba073c034831b009606cc3d48043040a00e428e4027a41e19c40dd863f0cde05dc8b486ff02ea0dac11e85590cd219740e7930300d21ecc0358215050e0d844078111004e21b4437824f015a211c42b8827052e05440cf89a3069a4d1c12581dd011e0882035c0b700d60cd41998361046609f4424811110b202ca010c071004101ae30280b7004e4ec405b8847111e47442208113012206da013c80f076a21b2010d20f0ce206ec0ba866f002a45a437f855902be05dc11e86690cba073c31f930300d23c440358361004209cc1c98e0d0356157c01380de80e3483c33881bb02ea19bc00a91690dfe05dc11e85590cd219740e7863f260601ac3ea8021051209cc40781110a9e21b4437889d104e4d944d180df0356146c09892ea80430dac959886d10ae008405680b702a20a1c0858161049e092c14b81b326710086959886d0c0a1ff41da8113001e06e4962802104dd01ae13e81eb042a02dc221406980d218140bb4069a41e1eec35d80410da219c4337806b037601a403880450ab208f400a8177026e17842ef8043258a106a038c7bb0d760104334865d039e14742ac8177026e1784098831080d71eec35d8041241e19a432e81cf07621e82034c6cf241d01461b0805080cf000c0e24065823a0a6c08684a301f500de11381f5232200da031d22b0581016e3dd800105a60d4c1ae837510d63cd494e81f522fa00240404055869e0a1a024d3af051d0106017804100920b4c1ae8559034207d402f8055044e0bbc02d91890dfe246c032887500c34acc13d4055a7fe505c0ba805480bf157c01b405b8a2245fa02ac1a103ea0b4c0928036809301040178049282e00bc02a802f03420b94407886d277e483c8b4863f0dfe016c13b856f0561016e8b486ff05ca1b2202ac00105120ad40d0827d1c3e21ac43888a7103201540bb93bf050e011405b82a902ca03cc17b80df08fa14da024c041005e505c024405580020136140827d256a0072024c041009200bc2ac816b22d21bfc0d0800101ce03640268177277e0054022805b008a1bfc06793ed00a900e601c8fa1014d01560008055010a1fac136405585ee0abc172805480b70c7c09b81f9051607dc02380f105ee0abc02ac1750c91013601780d901ce000411e81a102d60c8400480310eea39b47758ee50b3a03ac6e980391f423a0402d81cd1de2018c85f83c5055a3b62024c1a1005e002406780010092037c02682b504ee0a8c172880f256a21b4155884702ee4efc907823b056218fc40d82b6809b037c091804d0e9a07ac13e916906a20a6417286ff05750136026877506423a72026c23d0c3a05dc9df91690476013472787910235013641c80a91d661d1a024c55901be000418f82e502ea0dd443588610092020c6dd801525890126131826f0472094a00ad3bf002a036a021c1ff040200e42d04041854e030c13f8041145e07f434a92a28083002414f403780120752019c03b01bd00be00182cc805b0a24457828680533ae435f8eba804b000c10f4023822213f4261401780063f5400180e104ea005c9d782ca803b002406f401b8cb207f200bc351016e0004960827f04be0ca40b7886d108e215c116833b02220ae2004c0090036008c01d804d002e1ecc0bb93bf0e8e505c8b480c70afe0ef430286a103de4e2411e8a15003a0294012834d22ba012c178828f0085009601d801b002e05dc350875f077a05540ab9218803b005c004803b0036505c11e804d277e008c3a3938902ee0ef4350860503de031c8b4920f01ca0a740d7825b063e00bc36d8142802f)))) (q (q (ReplayFast.packedGroup 5 0x4c0c13f827d0aa60d4c1b08e4d11ca01443a287490cb220a42f188710c5e194442285270a5a1fd446784fd008a16ec0bc81d6803b0a1c00280830076010c0188015260609fc13e855306c2393447285e3009621c4437843b111a209c01384cd00a50066002800b01be0ca443788270045004e0028083065209ac025886f019e02b4413815102164c9ca22400b81be00c4019825f0342005412992b50461001e003826f04c60ca443588610012037c11c8265100a094a003c0090062037c002831f000e15c495880e51bf202a413c4007800a006400580830d76010408c81210246047495882b505ba0ac415b8553002621b4438929d1e6e2064151818b01ee39343288643016202d400340198d76010418f800508fa0064005812301360ad200cc571256203946fc80a90031002e002831f01061aec02087bb05c6013c437882700a6051427a929d0d7601041a9801d0c36002c15182b11c9a154c39a85931051002e092827d00161e6a02ac1eb04a605bc13e40298dc600a40174053807600ac0a2403980720b12027c80f06ea0d4c13f40398072013c16c82b0809f00e4139800506a6013c10d92fd1209013e0708002807309cc027802f065221bc4138001050e0154002877d0012037c0b48023022200e2027d4170595012e2c88328808b0f142fc402787de009a021c481004d00ee27c8026806f0d4412c403382e209ba018c003000900ae042802680533ac40148eb10d821b0c75f40198c12006402c8dfe803b00c40ce401981d603a46cf4011850e0854283870b060a4a8a006d3bf008900060008005800a089c00681f506c2004422b821e80230014113800d03ea0d848b486ff00560072006c005044e14440d08005044e087c4028314800b006498181f5001a001437f8723012e087a002c1f506c20014168805f001a006418c81b5236a09ec0a6814b06a207ec0178015043e154406985e327760b02002c00d00320c64152836910160ebc24d800d00320c6415282d7000a06c4008812d0ba1006600481d505a6048c1ae80330032087c2a8929d005e0d4c3dc827b26c20b4448291ab05f6032c27e8234806707d4019802f0032087c02d800c80670b4c35d803710d63cd48be8032806f006410f846905a50066169801903ea00864d4801c80330b4c00c801d001a4ffc11382d30ab200dc085851102a202b41b9835d0f66131409187430a3e008437f84b70f9e18fc228803b1e123b3472b917b08660c940a988631f1621bc030403b801a0a5c195886905b6503413d816d03e621b201bc2d30f76010400693ff044e0b4400c832910de1fe4413886b114e218435d8511021e) (ReplayFast.packedGroup 4 0xb540fe8047059e002406f84fd00ca006c2af8141028e1a4c348831d0232048403f87350e8a05641878311019e0a5c0cb82bd04ba1c5c109878080170ca44378827022200240018001000a05a428f8147003e01ec015800d27e5001e94e86bb0082001c35d930f0081001e37482a2800700040038003002e00c494e800700624efc0018011031e00147348175003202b4009822500aa186c1b0800b06ea020c438881901de033c01e92751b620edc8444019800e155c0a8800700260064008855721920e6408b810100fa00142238d73196603b46664019802209440034003800a001c2b580028027004400385570026032c02e93508027001c009801780920a52009c00500564bca008c007092e00c2005c26f0dd2097a003c0010012001406f800b0106004c19380070032026401d85231b9d001e0098327000a002c04180df000e0a1c01c82c5006e088c0b780171b7636cc147823d0021005e0058287002600e40b78223058a037c002803705ce001c992902f220e39a4442828f0e8e004600880168033002c0098327006212640028083044a375400c840d007e23ac01a809e80333b9c76881f1086a40bc1238eee80270014005808301be001c1b58019050e0074011802f090e0ca44368f370c8e00942ac801280470a443be86bb002a)) (q (ReplayFast.packedGroup 2 0x1e9c344851d093200a2006c4570501002e0008007253a09f42a8835300060d8430e831b0bc60dec414863f10d621b437f8f351e6e002406f8e4d0abe1cd43ee87a70d12147424c86e3051a00b403783f100e5001e001811102e20d3c003836b000a4a74194886b10da21bc4288857104e002c00a800f0636) (q (ReplayFast.packedGroup 1 0xe0028001000e000c94e827d06c20d4c2a8800d0c3a0c6c00585570bc60dec41482870c7e21ac37f92c11e6a002414480df051a39342af87350fba) (ReplayFast.packedGroup 0 0xc494e8001000e09f400180210569000e0008007253a000c13f80150099)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34795 : (runProg 6 (evenMask 217) (s34795,get4 s34795 0) p34795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h32 h42 h64 h72 h76 h78 h79 h80 h94 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s34795 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1037,Z4614,Z1037,Z1037⟩,⟨Z1854,Z5671,Z1854,Z1854⟩,⟨Z2653,(R Z6921 u28 28),Z2653,Z2653⟩⟩,⟨⟨Z153,Z3642,Z153,Z153⟩,⟨Z1198,(R Z4813 u72 72),Z1198,Z1198⟩,⟨Z2043,(R Z5868 u112 112),Z2043,Z2043⟩,⟨Z2783,(R Z7586 u28 28),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,Z5379,Z1401,Z1401⟩,⟨(R u12 Z2249 12),Z6284,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2947,Z7741,Z2947,Z2947⟩⟩,⟨⟨Z923,(R Z4350 u112 112),Z923,Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5516 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z6656,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3055⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3422,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,(R Z4693 u112 112),Z1091,Z1091⟩,⟨Z1870,Z5705,Z1870,Z1870⟩,⟨Z2674,(R Z7110 u24 24),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z206 1),Z3712,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1267 29),(R Z4840 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6000,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u103 Z2819 103),(R Z7643 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z521 12),Z3958,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R (R Z1462 u76 76) u96 96),Z5414,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6452 u24 24) u28 28),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2983,(R (R Z7807 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z954,Z4399,Z954,Z954⟩,⟨(R Z1760 u106 106),Z5558,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2528 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1131,Z4709,Z1131,Z1131⟩,⟨Z1947,Z5785,Z1947,Z1947⟩,⟨Z2736,(R (R Z7286 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u78 Z281 78),Z3765,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1335,(R Z4873 u72 72),Z1335,Z1335⟩,⟨(R u42 Z2161 42),Z6068,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z2846,(R (R (R Z7681 u24 24) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4032 u72 72) u112 112),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1489 93),Z5445,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),(R Z6516 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3006⟩,⟨⟨Z984,(R Z4452 u112 112),Z984,Z984⟩,⟨Z1811,(R Z5593 u112 112),Z1811,Z1811⟩,⟨(R u49 Z2576 49),(R Z6821 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3572,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1171 u24 24),(R Z4786 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2006 103),Z5816,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2764,(R Z7489 u24 24),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z343 79),Z3825,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1374,(R Z4902 u72 72),Z1374,Z1374⟩,⟨Z2225,(R Z6188 u24 24),Z2225,Z2225⟩,⟨(R Z2888 u128 128),(R Z7707 u28 28),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4276,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u32 (R u29 Z1557 29) 32),(R Z5494 u112 112),(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R Z2456 u64 64),Z6584,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3034⟩,⟨⟨Z1020,(R Z4570 u112 112),Z1020,Z1020⟩,⟨Z1832,Z5642,Z1832,Z1832⟩,⟨(R u113 Z2614 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1041,Z4620,Z1041,Z1041⟩,⟨Z1858,Z5678,Z1858,Z1858⟩,⟨Z2661,(R (R Z6970 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u12 Z161 12),Z3649,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1231,(R Z4820 u72 72),Z1231,Z1231⟩,⟨Z2047,(R (R Z5950 u64 64) u128 128),Z2047,Z2047⟩,⟨Z2787,(R (R Z7622 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R Z455 u77 77),Z3876,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1406,Z5386,Z1406,Z1406⟩,⟨(R u42 Z2253 42),(R (R Z6400 u64 64) u128 128),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u42 Z2958 42),Z7752,(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨Z928,Z4356,Z928,Z928⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5520,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3437,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,(R Z4697 u112 112),Z1105,Z1105⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5758,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2678,(R (R (R Z7127 u28 28) u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z233 65),Z3722,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),(R Z4847 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u106 106),Z6012,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u103 Z2823 103),(R Z7654 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u79 Z551 79),(R Z3996 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1468 29),(R Z5426 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2298 45),(R Z6468 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2993 u106 106),(R (R Z7831 u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z962,(R Z4404 u112 112),Z962,Z962⟩,⟨Z1765,Z5576,Z1765,Z1765⟩,⟨(R u113 Z2549 113),(R Z6752 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3103 u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3530,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,Z4714,Z1140,Z1140⟩,⟨Z1962,Z5803,Z1962,Z1962⟩,⟨Z2746,(R (R Z7332 u24 24) u28 28),Z2746,Z2746⟩⟩,⟨⟨Z292,Z3773,Z292,Z292⟩,⟨Z1342,(R Z4890 u72 72),Z1342,Z1342⟩,⟨Z2198,Z6084,Z2198,Z2198⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7688 u28 28),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4039 u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1495 93),Z5452,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,Z3016⟩,⟨⟨Z989,(R Z4493 u112 112),Z989,Z989⟩,⟨Z1820,Z5611,Z1820,Z1820⟩,⟨(R u49 Z2586 49),(R Z6829 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1177,(R Z4797 u72 72),Z1177,Z1177⟩,⟨(R u103 Z2013 103),(R Z5856 u112 112),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2771,(R (R (R Z7511 u24 24) u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z357,Z3830,Z357,Z357⟩,⟨(R Z1382 u28 28),Z5328,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2235,Z6208,Z2235,Z2235⟩,⟨(R Z2892 u128 128),(R (R (R Z7717 u28 28) u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4294 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5499 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6600 u64 64) u128 128),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3042⟩,⟨⟨Z1024,Z4578,Z1024,Z1024⟩,⟨Z1836,(R Z5646 u112 112),Z1836,Z1836⟩,⟨Z2626,(R (R Z6855 u64 64) u128 128),Z2626,Z2626⟩,(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1051 29),Z4679,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1862,Z5695,Z1862,Z1862⟩,⟨Z2665,(R Z6984 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3675,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4824 u72 72),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R Z2051 u39 39),Z5968,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2802,(R (R Z7635 u24 24) u28 28),Z2802,Z2802⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z3880,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨Z1410,(R Z5403 u112 112),Z1410,Z1410⟩,⟨(R u42 (R u12 Z2258 12) 42),Z6416,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨(R u42 Z2963 42),(R (R Z7765 u64 64) u128 128),(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨Z932,Z4366,Z932,Z932⟩,⟨Z1712,Z5528,Z1712,Z1712⟩,⟨(R u113 Z2520 113),Z6692,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3082⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1118 u24 24),(R Z4701 u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1925,Z5775,Z1925,Z1925⟩,⟨(R u113 Z2708 113),(R Z7176 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z251,Z3756,Z251,Z251⟩,⟨Z1307,(R (R Z4863 u72 72) u112 112),Z1307,Z1307⟩,⟨(R u42 Z2150 42),(R (R Z6025 u64 64) u128 128),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u103 Z2830 103),(R Z7662 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4012 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1472 29),Z5431,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2303 45),(R Z6484 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z2997 u106 106)⟩,⟨⟨Z970,Z4415,Z970,Z970⟩,⟨Z1789,(R Z5580 u112 112),Z1789,Z1789⟩,⟨(R u113 Z2553 113),(R Z6794 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3536,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1146 u94 94),Z4720,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1969,(R Z5808 u112 112),Z1969,Z1969⟩,⟨Z2751,(R (R (R Z7342 u24 24) u64 64) u128 128),Z2751,Z2751⟩⟩,⟨⟨Z303,Z3799,Z303,Z303⟩,⟨Z1349,(R (R Z4894 u72 72) u112 112),Z1349,Z1349⟩,⟨Z2211,Z6132,Z2211,Z2211⟩,⟨Z2870,(R (R (R Z7696 u28 28) u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),(R Z4044 u72 72),(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨(R u32 (R u29 Z1502 29) 32),Z5471,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z6544,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,Z3025⟩,⟨⟨Z1005,Z4498,Z1005,Z1005⟩,⟨Z1824,Z5615,Z1824,Z1824⟩,⟨(R u49 Z2590 49),(R Z6833 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,(R Z4803 u72 72),Z1181,Z1181⟩,⟨(R u103 Z2022 103),Z5860,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2775,(R (R Z7545 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R Z375 u16 16),Z3854,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1388,(R Z5347 u112 112),Z1388,Z1388⟩,⟨(R Z2240 u111 111),Z6224,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u113 Z2921 113),(R Z7728 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z904,Z4303,Z904,Z904⟩,⟨(R u93 Z1594 93),Z5504,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2496 49),Z6624,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3046⟩,⟨⟨Z1029,Z4597,Z1029,Z1029⟩,⟨Z1846,Z5650,Z1846,Z1846⟩,⟨Z2644,Z6863,Z2644,Z2644⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3395,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z4687,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1866,(R Z5701 u112 112),Z1866,Z1866⟩,⟨Z2669,(R (R Z7015 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3690,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u29 Z1255 29),(R Z4835 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2062 103),Z5989,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2815,(R (R Z7639 u24 24) u28 28),Z2815,Z2815⟩⟩,⟨⟨Z512,Z3885,Z512,Z512⟩,⟨Z1443,(R Z5409 u112 112),Z1443,Z1443⟩,⟨(R u12 Z2262 12),Z6440,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2968,(R (R Z7786 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨Z941,Z4374,Z941,Z941⟩,⟨Z1751,Z5553,Z1751,Z1751⟩,⟨(R u49 Z2524 49),(R (R Z6708 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3092⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1124,(R Z4705 u112 112),Z1124,Z1124⟩,⟨Z1940,(R Z5780 u112 112),Z1940,Z1940⟩,⟨(R u113 Z2720 113),(R Z7240 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3761,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1328 u28 28),(R Z4867 u72 72),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u42 Z2157 42),(R Z6056 u24 24),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z2835,(R Z7673 u24 24),Z2835,Z2835⟩⟩,⟨⟨(R u12 Z569 12),(R Z4027 u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1476 29),Z5439,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3002⟩,⟨⟨Z980,Z4420,Z980,Z980⟩,⟨Z1799,Z5584,Z1799,Z1799⟩,⟨(R u113 Z2557 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3566,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1161,Z4727,Z1161,Z1161⟩,⟨Z1974,Z5812,Z1974,Z1974⟩,⟨Z2756,(R (R Z7376 u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z3818,(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨(R Z1356 u94 94),(R Z4898 u72 72),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2218,Z6164,Z2218,Z2218⟩,⟨Z2879,(R Z7703 u28 28),Z2879,Z2879⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4254,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u29 Z1509 29),Z5477,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6560,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3030⟩,⟨⟨Z1016,Z4507,Z1016,Z1016⟩,⟨Z1828,Z5622,Z1828,Z1828⟩,⟨(R u113 Z2604 113),Z6840,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z139,Z3632,Z139,Z139⟩,⟨Z1193,(R Z4809 u72 72),Z1193,Z1193⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z5864 u112 112),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2779,(R (R Z7567 u24 24) u28 28),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z408 1),Z3860,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1394,Z5373,Z1394,Z1394⟩,⟨(R u42 Z2244 42),Z6256,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u113 Z2934 113),Z7733,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z908,Z4322,Z908,Z908⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z5508,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩,⟨(R u113 Z2508 113),Z6640,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3050⟩,⟨⟨Z1033,(R Z4604 u112 112),Z1033,Z1033⟩,⟨Z1850,Z5666,Z1850,Z1850⟩,⟨Z2649,(R (R Z6882 u64 64) u128 128),Z2649,Z2649⟩,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1038,Z4616,Z1038,Z1038⟩,⟨Z1855,(R Z5675 u112 112),Z1855,Z1855⟩,⟨Z2654,(R Z6959 u24 24),Z2654,Z2654⟩⟩,⟨⟨(R u12 Z158 12),Z3644,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1199,(R Z4814 u72 72),Z1199,Z1199⟩,⟨Z2044,Z5869,Z2044,Z2044⟩,⟨Z2784,(R (R (R Z7587 u28 28) u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z446 65),Z3873,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,Z5380,Z1402,Z1402⟩,⟨Z2250,(R (R Z6289 u64 64) u128 128),Z2250,Z2250⟩,⟨(R u42 Z2949 42),Z7742,(R u42 Z2949 42),(R u42 Z2949 42)⟩⟩,⟨⟨Z924,(R Z4351 u112 112),Z924,Z924⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5517,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),Z6660,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3060⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R Z4694 u112 112),Z1095,Z1095⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5707,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2675,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z221 65),Z3713,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1278,(R (R Z4844 u72 72) u112 112),Z1278,Z1278⟩,⟨(R u45 Z2096 45),Z6001,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2820,(R Z7644 u24 24),Z2820,Z2820⟩⟩,⟨⟨(R u12 Z522 12),(R Z3986 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1463 u76 76),Z5416,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6456 u24 24),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z2985,(R (R Z7811 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z958,(R Z4401 u112 112),Z958,Z958⟩,⟨Z1761,(R Z5572 u112 112),Z1761,Z1761⟩,⟨(R u49 Z2529 49),(R Z6736 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3100 u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,Z4710,Z1133,Z1133⟩,⟨Z1948,Z5786,Z1948,Z1948⟩,⟨Z2742,(R (R Z7291 u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨(R u78 Z282 78),Z3767,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1336,(R Z4874 u72 72),Z1336,Z1336⟩,⟨(R u42 Z2162 42),Z6072,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z2852,(R (R (R Z7684 u24 24) u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R Z4034 u72 72),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u93 Z1490 93),(R Z5449 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),(R Z6520 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3009⟩,⟨⟨Z985,Z4466,Z985,Z985⟩,⟨Z1815,Z5594,Z1815,Z1815⟩,⟨(R u49 Z2577 49),(R Z6822 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1172 u24 24),(R Z4793 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2007 103),(R Z5853 u112 112),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2768,(R (R Z7500 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3826,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1375,(R Z4903 u72 72),Z1375,Z1375⟩,⟨Z2229,(R Z6192 u28 28),Z2229,Z2229⟩,⟨Z2889,(R Z7708 u28 28),Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4277,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1564 29),Z5495,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6588,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3035⟩,⟨⟨Z1021,(R Z4571 u112 112),Z1021,Z1021⟩,⟨Z1833,(R Z5643 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2615 113),Z6848,(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,(R Z4674 u112 112),Z1042,Z1042⟩,⟨Z1859,Z5679,Z1859,Z1859⟩,⟨Z2662,(R (R Z6971 u24 24) u28 28),Z2662,Z2662⟩⟩,⟨⟨Z164,Z3651,Z164,Z164⟩,⟨Z1234,(R (R Z4821 u72 72) u112 112),Z1234,Z1234⟩,⟨Z2048,Z5956,Z2048,Z2048⟩,⟨Z2791,(R (R Z7631 u64 64) u128 128),Z2791,Z2791⟩⟩,⟨⟨Z459,Z3877,Z459,Z459⟩,⟨Z1407,Z5387,Z1407,Z1407⟩,⟨(R u42 Z2254 42),(R Z6404 u24 24),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z2959,(R (R Z7753 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z929,Z4358,Z929,Z929⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5522,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6676,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3439,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R Z4698 u112 112),Z1114,Z1114⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5759,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2679,(R (R Z7151 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R Z244 u77 77),Z3733,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1292 93),(R Z4848 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u42 Z2144 42),Z6016,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u103 Z2827 103),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z554,(R Z3998 u72 72),Z554,Z554⟩,⟨(R u29 Z1469 29),Z5428,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2299 45),(R Z6472 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2994,(R (R Z7832 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z967,Z4406,Z967,Z967⟩,⟨(R Z1786 u39 39),(R Z5577 u112 112),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2550 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3104 u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3531,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1142 u94 94),Z4715,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1963,Z5805,Z1963,Z1963⟩,⟨Z2748,(R Z7335 u24 24),Z2748,Z2748⟩⟩,⟨⟨(R u78 Z293 78),Z3774,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1343,(R Z4891 u72 72),Z1343,Z1343⟩,⟨Z2199,Z6092,Z2199,Z2199⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7689 u28 28),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4040 u72 72),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1497 93),Z5453,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),Z6533,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3017⟩,⟨⟨Z992,(R Z4494 u112 112),Z992,Z992⟩,⟨Z1821,(R Z5612 u112 112),Z1821,Z1821⟩,⟨(R u49 Z2587 49),(R Z6830 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1178,(R Z4799 u72 72),Z1178,Z1178⟩,⟨(R u103 Z2015 103),Z5857,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2772,(R Z7515 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z360,Z3847,Z360,Z360⟩,⟨(R Z1383 u28 28),Z5330,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2236 u111 111),Z6212,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z2893,(R Z7721 u28 28),Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4296 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5500 u112 112),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2490 49),Z6608,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3043⟩,⟨⟨Z1026,Z4584,Z1026,Z1026⟩,⟨Z1837,Z5647,Z1837,Z1837⟩,⟨Z2628,Z6856,Z2628,Z2628⟩,(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3382,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1056 29),Z4680,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1863,(R Z5698 u112 112),Z1863,Z1863⟩,⟨Z2666,(R Z6985 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3677,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1252 u72 72) u96 96),(R Z4825 u72 72),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R Z2053 u39 39),Z5980,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2805,(R (R Z7636 u24 24) u28 28),Z2805,Z2805⟩⟩,⟨⟨(R u78 Z491 78),Z3881,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1411,Z5405,Z1411,Z1411⟩,⟨Z2259,Z6424,Z2259,Z2259⟩,⟨Z2964,Z7770,Z2964,Z2964⟩⟩,⟨⟨Z933,Z4367,Z933,Z933⟩,⟨(R u42 Z1723 42),Z5530,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2521 113),Z6696,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3086⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1119 u24 24),(R Z4702 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1935,Z5776,Z1935,Z1935⟩,⟨(R u113 Z2713 113),Z7221,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z259,Z3758,Z259,Z259⟩,⟨Z1316,(R Z4864 u72 72),Z1316,Z1316⟩,⟨(R u42 Z2151 42),(R (R Z6028 u64 64) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2831,(R Z7663 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z558,(R Z4014 u72 72),Z558,Z558⟩,⟨(R u29 Z1473 29),Z5433,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2305 45),(R Z6488 u24 24),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R Z2998 u106 106)⟩,⟨⟨Z971,Z4416,Z971,Z971⟩,⟨(R u103 Z1796 103),Z5581,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2554 113),(R Z6795 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3540,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1147 u94 94),Z4723,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1971,(R Z5809 u112 112),Z1971,Z1971⟩,⟨Z2752,(R Z7345 u28 28),Z2752,Z2752⟩⟩,⟨⟨Z306,Z3800,Z306,Z306⟩,⟨Z1353,(R (R Z4895 u72 72) u112 112),Z1353,Z1353⟩,⟨Z2212,Z6148,Z2212,Z2212⟩,⟨Z2872,(R Z7697 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4046 u72 72),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u32 (R u29 Z1504 29) 32),Z5472,(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u45 Z2337 45),Z6548,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3026⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4499,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1825,Z5616,Z1825,Z1825⟩,⟨(R u49 Z2591 49),(R Z6837 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3228⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1183,(R Z4804 u72 72),Z1183,Z1183⟩,⟨(R (R u103 Z2024 103) u111 111),Z5861,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2776,(R (R Z7551 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3855,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1389,Z5353,Z1389,Z1389⟩,⟨(R Z2241 u111 111),Z6228,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u113 Z2927 113),(R (R (R Z7729 u28 28) u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z905,Z4306,Z905,Z905⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5505,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2505 49),(R (R Z6628 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3047⟩,⟨⟨Z1030,Z4600,Z1030,Z1030⟩,⟨Z1847,Z5651,Z1847,Z1847⟩,⟨Z2645,(R (R Z6868 u64 64) u128 128),Z2645,Z2645⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3397,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),Z4688,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1867,Z5702,Z1867,Z1867⟩,⟨Z2671,(R (R Z7021 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3691,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u29 Z1260 29),(R Z4836 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2068,Z5992,Z2068,Z2068⟩,⟨(R u103 Z2816 103),(R (R Z7640 u24 24) u28 28),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z515 12),Z3886,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1448,(R Z5410 u112 112),Z1448,Z1448⟩,⟨Z2276,(R (R Z6448 u64 64) u128 128),Z2276,Z2276⟩,⟨Z2973,(R (R Z7795 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z943,Z4386,Z943,Z943⟩,⟨Z1754,(R Z5554 u112 112),Z1754,Z1754⟩,⟨(R u49 Z2525 49),(R (R Z6712 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3093⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1125,(R Z4706 u112 112),Z1125,Z1125⟩,⟨Z1943,(R Z5781 u112 112),Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R (R (R Z7247 u28 28) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z270,Z3762,Z270,Z270⟩,⟨(R Z1329 u28 28),(R Z4870 u72 72),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u42 Z2158 42),(R Z6057 u28 28),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z2840,(R Z7674 u24 24),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z574 12),(R Z4028 u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1477 29),Z5440,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),(R Z6496 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3003⟩,⟨⟨Z981,(R Z4449 u112 112),Z981,Z981⟩,⟨Z1800,Z5585,Z1800,Z1800⟩,⟨(R u113 Z2558 113),(R (R Z6818 u24 24) u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3568,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,Z4730,Z1167,Z1167⟩,⟨Z1975,Z5813,Z1975,Z1975⟩,⟨Z2757,(R (R Z7382 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R u79 Z340 79),Z3820,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1358 u94 94),(R Z4899 u72 72),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2219,(R (R Z6168 u64 64) u128 128),Z2219,Z2219⟩,⟨Z2882,(R (R (R Z7704 u28 28) u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z830,Z4258,Z830,Z830⟩,⟨Z1553,Z5478,Z1553,Z1553⟩,⟨(R u45 Z2383 45),Z6564,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3031⟩,⟨⟨Z1017,Z4510,Z1017,Z1017⟩,⟨Z1829,Z5624,Z1829,Z1829⟩,⟨(R u113 Z2605 113),Z6841,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨Z1195,(R Z4810 u72 72),Z1195,Z1195⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5865 u112 112),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2780,(R Z7572 u24 24),Z2780,Z2780⟩⟩,⟨⟨Z429,Z3861,Z429,Z429⟩,⟨Z1395,Z5376,Z1395,Z1395⟩,⟨(R u42 Z2245 42),Z6268,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u113 Z2939 113),Z7734,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z920,Z4334,Z920,Z920⟩,⟨(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64),Z5509,(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64)⟩,⟨(R u113 Z2509 113),Z6644,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3051⟩,⟨⟨Z1034,Z4606,Z1034,Z1034⟩,⟨Z1851,(R Z5667 u112 112),Z1851,Z1851⟩,⟨Z2650,(R (R Z6883 u64 64) u128 128),Z2650,Z2650⟩,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3357,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1039,Z4618,Z1039,Z1039⟩,⟨Z1856,Z5676,Z1856,Z1856⟩,⟨Z2659,(R Z6960 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u12 Z159 12),Z3645,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1200,(R Z4816 u72 72),Z1200,Z1200⟩,⟨Z2045,Z5871,Z2045,Z2045⟩,⟨Z2785,(R (R Z7611 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,Z5381,Z1403,Z1403⟩,⟨(R u12 Z2251 12),(R (R Z6292 u64 64) u128 128),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u42 Z2952 42),(R (R Z7747 u64 64) u128 128),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨Z926,(R Z4352 u112 112),Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5518,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),Z6664,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3066⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3433,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1101,(R Z4695 u112 112),Z1101,Z1101⟩,⟨(R u109 Z1905 109),(R Z5756 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2676,(R Z7120 u28 28),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z226 65),Z3715,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),(R Z4845 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z6004,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2821 103),(R Z7646 u24 24),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z538 u15 15),(R Z3990 u72 72),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R (R Z1464 u76 76) u96 96),Z5418,(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6460 u24 24),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z2987,(R (R Z7816 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z959,(R Z4402 u112 112),Z959,Z959⟩,⟨(R Z1762 u106 106),Z5573,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2531 49),(R Z6737 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3512,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1134,Z4711,Z1134,Z1134⟩,⟨Z1950,Z5788,Z1950,Z1950⟩,⟨Z2743,(R (R Z7319 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨(R u78 Z290 78),Z3769,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1337,(R Z4875 u72 72),Z1337,Z1337⟩,⟨Z2189,Z6076,Z2189,Z2189⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z7686 u24 24) u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4036 u72 72),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1492 93),Z5450,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z6524 u28 28),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3011⟩,⟨⟨Z986,Z4467,Z986,Z986⟩,⟨Z1818,Z5596,Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R Z6823 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1173 u24 24),(R (R Z4794 u72 72) u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2009 103),(R Z5854 u112 112),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2769,(R (R Z7501 u24 24) u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3827,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1380,Z5317,Z1380,Z1380⟩,⟨Z2230,Z6196,Z2230,Z2230⟩,⟨(R Z2890 u128 128),(R Z7710 u28 28),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4278,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),Z5497,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6592,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3037⟩,⟨⟨Z1022,(R Z4572 u112 112),Z1022,Z1022⟩,⟨Z1834,(R Z5644 u112 112),Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z6849,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),(R Z4675 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,(R Z5693 u112 112),Z1860,Z1860⟩,⟨Z2663,(R Z6974 u24 24),Z2663,Z2663⟩⟩,⟨⟨Z177,Z3656,Z177,Z177⟩,⟨Z1240,(R Z4822 u72 72),Z1240,Z1240⟩,⟨Z2049,Z5960,Z2049,Z2049⟩,⟨Z2794,(R (R Z7633 u24 24) u28 28),Z2794,Z2794⟩⟩,⟨⟨(R u12 Z462 12),Z3878,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1408,Z5388,Z1408,Z1408⟩,⟨(R u42 (R u12 Z2255 12) 42),(R Z6408 u28 28),(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨(R u42 Z2960 42),(R (R Z7758 u64 64) u128 128),(R u42 Z2960 42),(R u42 Z2960 42)⟩⟩,⟨⟨Z930,Z4362,Z930,Z930⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5526,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),Z6680,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3080⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1116 u24 24),(R Z4699 u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1917 109),Z5760,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2680,(R (R Z7157 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z247,Z3735,Z247,Z247⟩,⟨(R u93 Z1293 93),(R Z4859 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u42 Z2147 42),Z6020,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2828,(R Z7660 u24 24),Z2828,Z2828⟩⟩,⟨⟨(R u79 Z555 79),(R Z4002 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1470 29),Z5429,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2301 45),(R Z6476 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2995 u106 106),(R (R Z7841 u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z968,Z4410,Z968,Z968⟩,⟨(R Z1787 u39 39),(R Z5578 u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2551 113),(R Z6767 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3105⟩⟩,⟨⟨⟨Z87,Z3533,Z87,Z87⟩,⟨(R Z1143 u94 94),Z4718,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1966,Z5806,Z1966,Z1966⟩,⟨Z2749,(R Z7336 u24 24),Z2749,Z2749⟩⟩,⟨⟨(R Z296 u72 72),Z3793,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1347,(R Z4892 u72 72),Z1347,Z1347⟩,⟨Z2209,(R (R Z6100 u64 64) u128 128),Z2209,Z2209⟩,⟨Z2867,(R Z7690 u28 28),Z2867,Z2867⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4042 u72 72),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),Z5464,(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R u45 Z2332 45),Z6536,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3018⟩,⟨⟨Z993,(R Z4495 u112 112),Z993,Z993⟩,⟨Z1822,Z5613,Z1822,Z1822⟩,⟨(R u49 Z2588 49),(R Z6831 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1179,(R Z4800 u72 72),Z1179,Z1179⟩,⟨(R u103 Z2016 103),Z5858,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2773,(R Z7520 u28 28),Z2773,Z2773⟩⟩,⟨⟨Z366,Z3852,Z366,Z366⟩,⟨(R Z1384 u28 28),(R Z5335 u112 112),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2237 u111 111),Z6216,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u49 Z2895 49),(R (R (R Z7722 u28 28) u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z883,Z4298,Z883,Z883⟩,⟨(R u93 Z1592 93),(R Z5501 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2492 49),Z6616,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3044⟩,⟨⟨Z1027,Z4587,Z1027,Z1027⟩,⟨Z1838,Z5648,Z1838,Z1838⟩,⟨Z2633,Z6857,Z2633,Z2633⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1057 29),Z4682,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1864,(R Z5699 u112 112),Z1864,Z1864⟩,⟨Z2667,(R (R (R Z6991 u28 28) u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R Z190 u72 72),Z3679,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1253 u72 72) u96 96),(R (R Z4833 u72 72) u112 112),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u103 Z2057 103),(R Z5984 u24 24),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2809,(R (R Z7637 u24 24) u28 28),Z2809,Z2809⟩⟩,⟨⟨(R u78 Z502 78),Z3883,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1412,Z5407,Z1412,Z1412⟩,⟨(R u12 Z2260 12),Z6428,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u42 Z2965 42),(R (R Z7775 u64 64) u128 128),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z934,Z4368,Z934,Z934⟩,⟨Z1735,Z5531,Z1735,Z1735⟩,⟨Z2522,(R (R Z6700 u64 64) u128 128),Z2522,Z2522⟩,Z3087⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1121 u24 24),(R Z4703 u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1936,Z5777,Z1936,Z1936⟩,⟨(R u113 Z2714 113),(R Z7231 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z260,Z3759,Z260,Z260⟩,⟨Z1317,(R Z4865 u72 72),Z1317,Z1317⟩,⟨(R u42 Z2152 42),Z6032,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u103 Z2832 103),(R (R (R Z7666 u24 24) u64 64) u128 128),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4016 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1474 29),Z5434,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),(R (R (R Z6489 u24 24) u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2999⟩,⟨⟨Z972,Z4418,Z972,Z972⟩,⟨(R u103 Z1797 103),Z5582,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2555 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3555,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,Z4724,Z1148,Z1148⟩,⟨Z1972,(R Z5810 u112 112),Z1972,Z1972⟩,⟨Z2754,(R (R (R Z7352 u28 28) u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3810,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨(R Z1354 u94 94),(R (R Z4896 u72 72) u112 112),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2213,Z6152,Z2213,Z2213⟩,⟨Z2873,(R Z7698 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4047 u72 72),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1505 29),Z5475,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z6552,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3028⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4502,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1826,(R Z5620 u112 112),Z1826,Z1826⟩,⟨(R u113 Z2602 113),(R (R (R Z6838 u28 28) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3229⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1184,(R Z4807 u72 72),Z1184,Z1184⟩,⟨(R (R u103 Z2025 103) u111 111),Z5862,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2777,(R (R Z7556 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3857,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1390,Z5357,Z1390,Z1390⟩,⟨Z2242,(R (R Z6232 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u113 Z2928 113),(R (R (R Z7731 u28 28) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z906,Z4308,Z906,Z906⟩,⟨(R u32 (R (R (R Z1627 u16 16) u24 24) u28 28) 32),Z5506,(R u32 (R (R (R Z1627 u16 16) u24 24) u28 28) 32),(R u32 (R (R (R Z1627 u16 16) u24 24) u28 28) 32)⟩,⟨(R u113 Z2506 113),Z6632,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3048⟩,⟨⟨Z1031,(R Z4602 u112 112),Z1031,Z1031⟩,⟨Z1848,Z5652,Z1848,Z1848⟩,⟨Z2646,(R (R Z6873 u64 64) u128 128),Z2646,Z2646⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3399,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),Z4691,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1868,Z5703,Z1868,Z1868⟩,⟨Z2672,(R (R Z7030 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z195 1),Z3708,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1261 29),(R Z4837 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2082 u72 72) u112 112),Z5993,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2817,(R (R Z7641 u24 24) u28 28),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z516 12),(R Z3895 u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1454,(R Z5411 u112 112),Z1454,Z1454⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z6449 u24 24) u28 28),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z2976,Z7797,Z2976,Z2976⟩⟩,⟨⟨Z945,Z4388,Z945,Z945⟩,⟨Z1757,Z5555,Z1757,Z1757⟩,⟨(R u49 Z2526 49),(R Z6719 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3094⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3501,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,(R Z4707 u112 112),Z1127,Z1127⟩,⟨Z1945,(R Z5782 u112 112),Z1945,Z1945⟩,⟨Z2731,(R (R Z7271 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R Z271 u14 14),Z3763,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1330 u28 28),(R (R Z4871 u72 72) u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u42 Z2159 42),(R Z6059 u28 28),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z2841,(R (R (R Z7677 u24 24) u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4030 u72 72) u112 112),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1480 29),Z5441,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2316 109),(R Z6500 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3004⟩,⟨⟨Z982,(R Z4450 u112 112),Z982,Z982⟩,⟨(R u103 Z1808 103),Z5586,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2574,(R Z6819 u24 24),Z2574,Z2574⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3569,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1169 u24 24),Z4731,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1976,Z5814,Z1976,Z1976⟩,⟨Z2762,(R (R Z7387 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3821,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R Z1359 u94 94),(R Z4900 u72 72),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2223,Z6172,Z2223,Z2223⟩,⟨Z2885,(R Z7705 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4274,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 (R u29 Z1554 29) 32),Z5479,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u45 Z2385 45),(R (R Z6568 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3032⟩,⟨⟨Z1018,Z4511,Z1018,Z1018⟩,⟨Z1830,(R Z5638 u112 112),Z1830,Z1830⟩,⟨(R u113 Z2612 113),Z6842,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3635,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1196,(R Z4811 u72 72),Z1196,Z1196⟩,⟨Z2030,(R Z5866 u112 112),Z2030,Z2030⟩,⟨Z2781,(R (R (R Z7577 u24 24) u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),Z3864,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,(R Z5377 u112 112),Z1396,Z1396⟩,⟨(R u42 (R u12 Z2246 12) 42),Z6272,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨Z2942,Z7735,Z2942,Z2942⟩⟩,⟨⟨Z921,Z4336,Z921,Z921⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u24 24) u28 28) 32) u64 64),Z5511,(R (R u32 (R (R (R Z1631 u16 16) u24 24) u28 28) 32) u64 64),(R (R u32 (R (R (R Z1631 u16 16) u24 24) u28 28) 32) u64 64)⟩,⟨(R u113 Z2510 113),Z6648,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3052⟩,⟨⟨Z1035,Z4608,Z1035,Z1035⟩,⟨Z1852,Z5668,Z1852,Z1852⟩,⟨Z2651,(R Z6889 u24 24),Z2651,Z2651⟩,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1040,Z4619,Z1040,Z1040⟩,⟨Z1857,Z5677,Z1857,Z1857⟩,⟨Z2660,Z6965,Z2660,Z2660⟩⟩,⟨⟨Z160,Z3647,Z160,Z160⟩,⟨Z1228,(R Z4817 u72 72),Z1228,Z1228⟩,⟨Z2046,Z5872,Z2046,Z2046⟩,⟨Z2786,(R (R Z7617 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z452 65),Z3875,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,(R Z5385 u112 112),Z1404,Z1404⟩,⟨(R u12 Z2252 12),(R Z6360 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2953,Z7748,Z2953,Z2953⟩⟩,⟨⟨Z927,Z4354,Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5519,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z6668,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨⟨Z35,Z3434,Z35,Z35⟩,⟨Z1102,(R Z4696 u112 112),Z1102,Z1102⟩,⟨(R u109 Z1906 109),Z5757,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2677,(R Z7121 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z232 65),Z3716,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),(R Z4846 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6008,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2822,(R (R (R Z7651 u24 24) u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R u79 Z550 79),(R Z3994 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1465 u76 76) u96 96),Z5422,(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u45 Z2297 45),(R Z6464 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2990,(R (R Z7826 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z960,(R Z4403 u112 112),Z960,Z960⟩,⟨(R Z1763 u106 106),Z5574,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2532 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3102⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3528,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1137,Z4712,Z1137,Z1137⟩,⟨Z1956,(R Z5802 u112 112),Z1956,Z1956⟩,⟨Z2745,(R (R Z7331 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R u78 Z291 78),Z3771,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1341,(R (R Z4889 u72 72) u112 112),Z1341,Z1341⟩,⟨Z2197,Z6080,Z2197,Z2197⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R Z7687 u24 24) u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4038 u72 72),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1493 93),Z5451,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,(R (R (R Z6529 u28 28) u64 64) u128 128),Z2329,Z2329⟩,Z3012⟩,⟨⟨Z988,Z4478,Z988,Z988⟩,⟨Z1819,Z5597,Z1819,Z1819⟩,⟨(R u49 Z2579 49),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1175,(R Z4796 u72 72),Z1175,Z1175⟩,⟨(R u103 Z2010 103),(R Z5855 u112 112),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2770,(R Z7506 u24 24),Z2770,Z2770⟩⟩,⟨⟨Z354,Z3829,Z354,Z354⟩,⟨(R Z1381 u28 28),(R Z5322 u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2231,Z6200,Z2231,Z2231⟩,⟨(R Z2891 u128 128),(R (R (R Z7711 u28 28) u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4280,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),Z5498,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6596,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3038⟩,⟨⟨Z1023,Z4576,Z1023,Z1023⟩,⟨Z1835,(R Z5645 u112 112),Z1835,Z1835⟩,⟨(R u113 Z2617 113),Z6850,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1050 29),(R Z4676 u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1861,Z5694,Z1861,Z1861⟩,⟨Z2664,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨Z183,Z3672,Z183,Z183⟩,⟨(R (R Z1248 u72 72) u96 96),(R Z4823 u72 72),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨Z2050,Z5964,Z2050,Z2050⟩,⟨Z2796,(R (R Z7634 u24 24) u28 28),Z2796,Z2796⟩⟩,⟨⟨(R u42 (R u12 Z474 12) 42),Z3879,(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,⟨Z1409,Z5389,Z1409,Z1409⟩,⟨(R u42 (R u12 Z2257 12) 42),Z6412,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨(R u42 Z2962 42),(R (R Z7762 u64 64) u128 128),(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨Z931,Z4364,Z931,Z931⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5527 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3081⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1117 u24 24),(R Z4700 u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1924,(R Z5774 u112 112),Z1924,Z1924⟩,⟨(R u49 Z2682 49),(R (R Z7166 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z250,Z3739,Z250,Z250⟩,⟨Z1304,(R Z4862 u72 72),Z1304,Z1304⟩,⟨(R u42 Z2148 42),Z6024,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u103 Z2829 103),(R Z7661 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4010 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1471 29),Z5430,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2302 45),(R Z6480 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2996 u106 106),(R (R Z7848 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z969,Z4414,Z969,Z969⟩,⟨(R Z1788 u39 39),(R Z5579 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2552 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨Z88,Z3534,Z88,Z88⟩,⟨(R Z1145 u94 94),Z4719,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1967,(R Z5807 u112 112),Z1967,Z1967⟩,⟨Z2750,(R Z7341 u24 24),Z2750,Z2750⟩⟩,⟨⟨Z300,Z3794,Z300,Z300⟩,⟨Z1348,(R Z4893 u72 72),Z1348,Z1348⟩,⟨Z2210,Z6120,Z2210,Z2210⟩,⟨Z2869,(R Z7691 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4043 u72 72),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R Z5468 u112 112),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z6541,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,Z3023⟩,⟨⟨Z999,(R Z4496 u112 112),Z999,Z999⟩,⟨Z1823,Z5614,Z1823,Z1823⟩,⟨(R u49 Z2589 49),(R Z6832 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1180,(R Z4801 u72 72),Z1180,Z1180⟩,⟨(R u103 Z2019 103),Z5859,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2774,(R (R (R Z7521 u28 28) u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3853,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1385 u28 28),Z5342,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2238 u111 111),Z6220,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u49 Z2902 49),(R (R (R Z7726 u28 28) u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z894,Z4300,Z894,Z894⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5502 u112 112),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2495 49),Z6620,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3045⟩,⟨⟨Z1028,Z4588,Z1028,Z1028⟩,⟨Z1840,Z5649,Z1840,Z1840⟩,⟨Z2639,(R (R Z6862 u64 64) u128 128),Z2639,Z2639⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3393,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z4684,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1865,(R Z5700 u112 112),Z1865,Z1865⟩,⟨Z2668,(R (R Z7008 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R Z191 u76 76),Z3689,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1254,(R Z4834 u72 72),Z1254,Z1254⟩,⟨(R u103 Z2059 103),(R Z5988 u28 28),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2810 u39 39),(R (R Z7638 u24 24) u28 28),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3884,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1441,(R Z5408 u112 112),Z1441,Z1441⟩,⟨(R u12 Z2261 12),Z6432,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u42 Z2966 42),(R (R Z7781 u64 64) u128 128),(R u42 Z2966 42),(R u42 Z2966 42)⟩⟩,⟨⟨Z936,Z4373,Z936,Z936⟩,⟨Z1750,(R Z5546 u112 112),Z1750,Z1750⟩,⟨(R u49 Z2523 49),Z6704,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3088⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1122,(R Z4704 u112 112),Z1122,Z1122⟩,⟨Z1937,(R Z5779 u112 112),Z1937,Z1937⟩,⟨(R u113 Z2719 113),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z263,Z3760,Z263,Z263⟩,⟨Z1327,(R Z4866 u72 72),Z1327,Z1327⟩,⟨(R u42 Z2156 42),Z6052,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u103 Z2833 103),(R (R (R Z7672 u24 24) u64 64) u128 128),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4025 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1475 29),(R Z5438 u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2312 45),(R (R (R Z6491 u24 24) u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3000⟩,⟨⟨Z979,Z4419,Z979,Z979⟩,⟨(R u103 Z1798 103),Z5583,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2556 113),(R Z6806 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1160,Z4726,Z1160,Z1160⟩,⟨Z1973,Z5811,Z1973,Z1973⟩,⟨Z2755,Z7355,Z2755,Z2755⟩⟩,⟨⟨(R Z323 u39 39),Z3813,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1355 u94 94),(R (R Z4897 u72 72) u112 112),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2217,Z6160,Z2217,Z2217⟩,⟨Z2876,(R Z7699 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4048 u72 72),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u29 Z1507 29),(R Z5476 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6556,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3029⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4506,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1827,Z5621,Z1827,Z1827⟩,⟨(R u113 Z2603 113),Z6839,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1190,(R (R Z4808 u72 72) u112 112),Z1190,Z1190⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z5863 u112 112),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2778,(R (R Z7565 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3858,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1393,(R Z5358 u112 112),Z1393,Z1393⟩,⟨(R u42 Z2243 42),(R Z6252 u28 28),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u113 Z2933 113),(R (R (R Z7732 u28 28) u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z907,Z4310,Z907,Z907⟩,⟨(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),Z5507,(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64)⟩,⟨(R u113 Z2507 113),Z6636,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3049⟩,⟨⟨Z1032,(R Z4603 u112 112),Z1032,Z1032⟩,⟨Z1849,Z5663,Z1849,Z1849⟩,⟨Z2647,(R (R Z6877 u64 64) u128 128),Z2647,Z2647⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3403,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z4692,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1869,Z5704,Z1869,Z1869⟩,⟨Z2673,(R (R Z7107 u24 24) u28 28),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z200 1),Z3710,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1266 29),(R Z4839 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2083,Z5996,Z2083,Z2083⟩,⟨Z2818,(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u12 Z520 12),Z3939,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R (R Z1460 u76 76) u96 96),Z5413,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z6451 u24 24) u28 28),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z2979,(R (R Z7802 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z953,Z4398,Z953,Z953⟩,⟨(R Z1759 u106 106),Z5557,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2527 49),(R Z6720 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3098⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3503,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,(R Z4708 u112 112),Z1128,Z1128⟩,⟨Z1946,Z5784,Z1946,Z1946⟩,⟨Z2734,(R (R Z7277 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R Z272 u14 14),Z3764,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1333 u28 28),(R Z4872 u72 72),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u42 Z2160 42),(R Z6060 u28 28),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨Z2843,(R Z7678 u24 24),Z2843,Z2843⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4031 u72 72) u112 112),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1483 29),Z5442,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),(R Z6512 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3005⟩,⟨⟨Z983,(R Z4451 u112 112),Z983,Z983⟩,⟨(R u103 Z1809 103),Z5588,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2575,(R Z6820 u24 24),Z2575,Z2575⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3570,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1170 u24 24),Z4732,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2004 103),Z5815,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2763,(R (R Z7396 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u103 Z342 103),Z3823,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1360,(R Z4901 u72 72),Z1360,Z1360⟩,⟨Z2224,Z6184,Z2224,Z2224⟩,⟨(R Z2887 u128 128),(R Z7706 u28 28),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4275,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 (R u29 Z1555 29) 32),Z5480,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u45 Z2394 45),Z6573,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3033⟩,⟨⟨Z1019,Z4556,Z1019,Z1019⟩,⟨Z1831,Z5639,Z1831,Z1831⟩,⟨(R u113 Z2613 113),Z6846,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3237⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3639,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1197,(R Z4812 u72 72),Z1197,Z1197⟩,⟨Z2041,(R Z5867 u112 112),Z2041,Z2041⟩,⟨Z2782,(R Z7581 u28 28),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,Z5378,Z1400,Z1400⟩,⟨Z2248,Z6276,Z2248,Z2248⟩,⟨Z2946,(R (R Z7740 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z922,Z4347,Z922,Z922⟩,⟨(R (R u32 (R (R (R Z1632 u16 16) u24 24) u28 28) 32) u64 64),Z5512,(R (R u32 (R (R (R Z1632 u16 16) u24 24) u28 28) 32) u64 64),(R (R u32 (R (R (R Z1632 u16 16) u24 24) u28 28) 32) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z6652 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3054⟩,⟨⟨Z1036,Z4612,Z1036,Z1036⟩,⟨Z1853,Z5670,Z1853,Z1853⟩,⟨Z2652,(R Z6890 u28 28),Z2652,Z2652⟩,Z3339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34795 ok34795)
