import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s29541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878301993096364056) (lf 57349) (lf 57349)) (node (lf 128104447385737) (lf 7379562404179991855128) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035269) (lf 963870381587415094) (lf 128107132035269) (lf 128107132035269)) (node (lf 59930564993069) (lf 6789140484234552836104) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 900812293645844612) (lf 1008900880973979692) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16308953267) (lf 7896026211044618059816) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 1008923970718318670) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 114358739402766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30238247673875) (lf 107214598537270) (lf 30238247673875) (lf 30238247673875)) (node (lf 3825639449) (lf 7527172396562072010796) (lf 3825639449) (lf 3825639449)) (node (lf 1827037) (lf 1130504671472320532) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 140753461166112) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 1080980466318344259) (lf 1400995) (lf 1400995)) (node (lf 4362575905) (lf 8265096203806836424750) (lf 4362575905) (lf 4362575905)) (node (lf 8929278100447367282850) (lf 1130538759554515012) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473749) (lf 114362497499206) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7158066364012550996100) (lf 89620399226904) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 8855355973274968883224) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 900825486912454720) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 1153022668803866632) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758472325) (lf 900815587818102830) (lf 13758472325) (lf 13758472325)) (node (lf 101716973625493) (lf 8265060171711282511912) (lf 101716973625493) (lf 101716973625493)) (node (lf 1080987069898653896) (lf 1130480481410842632) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2023543) (lf 134150485868566) (lf 2023543) (lf 2023543))) (node (node (lf 14429642887) (lf 1008913531800387648) (lf 14429642887) (lf 14429642887)) (node (lf 864792845495992488) (lf 954857687324721196) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389369941) (lf 2056224) (lf 8389369941) (lf 8389369941)) (node (lf 3211559) (lf 101166210285606) (lf 3211559) (lf 3211559))) (node (node (lf 8412490009117514285188) (lf 131949717749827) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 7527136372163099492404) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1130538760359821392) (lf 15906676901) (lf 15906676901)) (node (lf 3490145) (lf 135253889826896) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074183301) (lf 954855490918711336) (lf 11074183301) (lf 11074183301)) (node (lf 3154436111) (lf 1080947481775046680) (lf 3154436111) (lf 3154436111)) (node (lf 130306960662733) (lf 963875881695756352) (lf 130306960662733) (lf 130306960662733)) (node (lf 131957436268718) (lf 17180983304) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 270349) (lf 95665833664558) (lf 270349) (lf 270349)) (node (lf 93696104730989123407855638) (lf 7084333445201925619756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 1130538755527983112) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913337) (lf 936849882931986464) (lf 7986913337) (lf 7986913337))) (node (node (lf 84122774184073) (lf 963880284506996808) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564843) (lf 7379517380278345973806) (lf 1564843) (lf 1564843)) (node (lf 1843423) (lf 1130537657895387172) (lf 1843423) (lf 1843423)) (node (lf 3375425) (lf 1153029269094957112) (lf 3375425) (lf 3375425))) (node (node (lf 8486322024707362447522) (lf 774702704026288152) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670172895966150788) (lf 954862082686828596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 1130537662727225452) (lf 16577798375) (lf 16577798375)) (node (lf 3244399) (lf 135255903092846) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11208351879) (lf 864785697394393132) (lf 11208351879) (lf 11208351879)) (node (lf 925743) (lf 783718699374067752) (lf 925743) (lf 925743)) (node (lf 61028331806735) (lf 954875276826361932) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192107217) (lf 9076626823570268815372) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268876947) (lf 1080962877555081268) (lf 10268876947) (lf 10268876947)) (node (lf 9076653868811560468630) (lf 810742499248603180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12617996332616565440534) (lf 1130485979371716622) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 210014103650366) (lf 13959299104) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14765490316) (lf 1080976073842098252) (lf 14765490316) (lf 14765490316)) (node (lf 1548469) (lf 900815588220796974) (lf 1548469) (lf 1548469)) (node (lf 876645) (lf 1130517868027969592) (lf 876645) (lf 876645)) (node (lf 3424585) (lf 9076897063737167347768) (lf 3424585) (lf 3424585))) (node (node (lf 7046766629) (lf 7084360455804573614104) (lf 7046766629) (lf 7046766629)) (node (lf 57729259987013) (lf 7822284278442500816950) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388457) (lf 78074452492296) (lf 132506789388457) (lf 132506789388457)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 900827138058944536) (lf 1204357) (lf 1204357)) (node (lf 1044928033423917192) (lf 7896071238244798824472) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044949476249747652) (lf 8855392018564662329398) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68726792429613) (lf 7674593206973476683784) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 80396297311661228071944203) (lf 1080971124496269356) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31339638579221) (lf 7527136365566029725736) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223433) (lf 123153624596558) (lf 6510223433) (lf 6510223433)) (node (lf 7852679221) (lf 9932374036) (lf 7852679221) (lf 7852679221))) (node (node (lf 100615582834835) (lf 918839888039215168) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825541145) (lf 8855337969871575646252) (lf 3825541145) (lf 3825541145)) (node (lf 1827027) (lf 1130537656821645332) (lf 1827027) (lf 1827027)) (node (lf 3457297) (lf 91270471270436) (lf 3457297) (lf 3457297))) (node (node (lf 88253503491431971867082756) (lf 116561319788628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115624304824) (lf 963865986091106350) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258149) (lf 16845946950) (lf 7047258149) (lf 7047258149)) (node (lf 3473751) (lf 127556637229126) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2483134469) (lf 783718705078321192) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 1008889885857792024) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 8265060184905422045248) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 8560172030501967134728) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 95668451000366) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 1080956277062484008) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 1130493675550572552) (lf 16309215443) (lf 16309215443)) (node (lf 974903) (lf 1044925280483049504) (lf 974903) (lf 974903))) (node (node (lf 18143619768341) (lf 105561438289955) (lf 18143619768341) (lf 18143619768341)) (node (lf 864792845361676440) (lf 8855446056262632734764) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1843421) (lf 138005084799008) (lf 1843421) (lf 1843421)) (node (lf 3178801) (lf 114360350015526) (lf 3178801) (lf 3178801))) (node (node (lf 88859811120685952419553314) (lf 6715371531134182948888) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 42336097181701) (lf 8265006135112823734324) (lf 42336097181701) (lf 42336097181701)) (node (lf 9003074085041038983332) (lf 16846258284) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195235) (lf 8781713142954398154832) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2617319431) (lf 1008913530189774888) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971407) (lf 7084324435803647606824) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 918844280381472840) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 9076897037348888281096) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 663561) (lf 864790088998453300) (lf 663561) (lf 663561)) (node (lf 101717107957927) (lf 7895990184446622285868) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206549) (lf 1130494775330652172) (lf 134705007206549) (lf 134705007206549)) (node (lf 206716105719864) (lf 1098979471933243424) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 828746454143238280) (lf 109959484866627) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056363) (lf 7896026214343152943150) (lf 2056363) (lf 2056363)) (node (lf 12986944728738600452128) (lf 1130511269750145062) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3506497) (lf 9076689898154307928120) (lf 3506497) (lf 3506497))) (node (node (lf 1384489) (lf 8855211858086892765208) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 98964368638004) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 140754334629998) (lf 16040911047) (lf 16040911047)) (node (lf 3252619) (lf 17181884534) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13356032135) (lf 900814488306475052) (lf 13356032135) (lf 13356032135)) (node (lf 7583834157) (lf 8855220874082240544808) (lf 7583834157) (lf 7583834157)) (node (lf 100948774286038799349235726) (lf 112158508171340) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 141303419347177) (lf 1153055654421626892) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14295408787) (lf 107214464319540) (lf 14295408787) (lf 14295408787)) (node (lf 3825655861) (lf 7896026213243641315372) (lf 3825655861) (lf 3825655861)) (node (lf 999917328870719638) (lf 1130511268139532302) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17248944320) (lf 1107999865461932064) (lf 17248944320) (lf 17248944320))) (node (node (lf 14899396750) (lf 116553870327875) (lf 14899396750) (lf 14899396750)) (node (lf 4362592303) (lf 900815591307804718) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 1130534360702631992) (lf 1990885) (lf 1990885)) (node (lf 3440973) (lf 108864805060676) (lf 3440973) (lf 3440973))) (node (node (lf 3825541129) (lf 7896017195049270280216) (lf 3825541129) (lf 3825541129)) (node (lf 57729259986953) (lf 864791192335286326) (lf 57729259986953) (lf 57729259986953)) (node (lf 1049465172316979368) (lf 9002686722688942260232) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 107212584894488) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 7527172385566955733016) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249747592) (lf 963870384137617462) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 110016382146554406048989228) (lf 9076545756577952743432) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476787339) (lf 810743601377476654) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 8855301938875533361192) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178579145) (lf 8855446078252865290324) (lf 132505178579145) (lf 132505178579145)) (node (lf 7852433461) (lf 135249863294996) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429659287) (lf 105558351306816) (lf 14429659287) (lf 14429659287)) (node (lf 106115288719529) (lf 8265060173910305767468) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056403) (lf 90162369658907) (lf 2056403) (lf 2056403)) (node (lf 3490073) (lf 1153030367264423972) (lf 3490073) (lf 3490073))) (node (node (lf 99517413531813) (lf 1080981571400237142) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750441922744) (lf 7084369478396991160372) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564517) (lf 1130537660177088582) (lf 7852564517) (lf 7852564517)) (node (lf 3440987) (lf 135253218738246) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630814725) (lf 819747502097350696) (lf 4630814725) (lf 4630814725)) (node (lf 846771849111306380) (lf 8265096191712208519192) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827885064449117683724) (lf 1008911876090347584) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927759) (lf 1153030365385375752) (lf 7449927759) (lf 7449927759))) (node (node (lf 95667109314694) (lf 963865983540813870) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857884217955877012) (lf 954855488301465640) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135158341) (lf 1130512367248523272) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805189939383) (lf 828753594659684384) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 31337759301641) (lf 918844286085726280) (lf 31337759301641) (lf 31337759301641)) (node (lf 516147) (lf 7379508373079091216430) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 1130494776941264932) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 17181229094) (lf 3375413) (lf 3375413))) (node (node (lf 100617059377319) (lf 8855193843688383250456) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747322053) (lf 900818886755680308) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 16846340214) (lf 7047274567) (lf 7047274567)) (node (lf 3228009) (lf 1153055658985029712) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2617434119) (lf 107213659013160) (lf 2617434119) (lf 2617434119)) (node (lf 1071952929991475342) (lf 7895981175048344272936) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707800064226900869260) (lf 1008916274136858696) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211049) (lf 738667307118886924) (lf 7584211049) (lf 7584211049))) (node (node (lf 12013707411) (lf 918841538447507508) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 6715425585324827770924) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364884) (lf 1130517865075179532) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1711436585663037532) (lf 13153894432) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 101165338624136) (lf 954875276826345539) (lf 101165338624136) (lf 101165338624136)) (node (lf 8389140541) (lf 7379562416274619760686) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401323032608) (lf 1130531060959739942) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3195205) (lf 9002947957855609290808) (lf 3195205) (lf 3195205))) (node (node (lf 57727112241189) (lf 7527055291976643887128) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023060679) (lf 954862085371232308) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 140754334679156) (lf 15503777959) (lf 15503777959)) (node (lf 3449251) (lf 9076897093423981297774) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760605869319544422404) (lf 94568939372588) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 925761) (lf 7379508369780556333096) (lf 925761) (lf 925761)) (node (lf 53331750412365) (lf 8265105227498765598796) (lf 53331750412365) (lf 53331750412365)) (node (lf 1153054011731837160) (lf 1071934784021987342) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 99516071190661) (lf 918841538581725238) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772715033) (lf 7379562415175108132908) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798001593970114710) (lf 1130531059349127182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 16375513120) (lf 3187075) (lf 3187075))) (node (node (lf 4362346521) (lf 123151745400899) (lf 4362346521) (lf 4362346521)) (node (lf 516143) (lf 8855355985369596788782) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 1130512371275055172) (lf 1990887) (lf 1990887)) (node (lf 3408207) (lf 8560226106682844512324) (lf 3408207) (lf 3408207))) (node (node (lf 101716168335525) (lf 7084369463003828371480) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874249) (lf 8855337975369133785142) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 828737101985218568) (lf 16040960235) (lf 16040960235)) (lf 3539327)))) (node (node (node (node (lf 1335435) (lf 1008889885857701912) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 918817892102406168) (lf 11745452171) (lf 11745452171)) (node (lf 7181279307) (lf 7527172407557188288576) (lf 7181279307) (lf 7181279307)) (node (lf 132507057823917) (lf 101164197019656) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5167751181) (lf 878301994572759086) (lf 5167751181) (lf 5167751181)) (node (lf 101716973740197) (lf 8855337967672552390696) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734856) (lf 1080981566635507798) (lf 123159329734856) (lf 123159329734856)) (node (lf 134706416484532) (lf 1107967979624333334) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 12282159251) (lf 963875879145463872) (lf 12282159251) (lf 12282159251)) (node (lf 106115288703129) (lf 1008900880974069804) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321749) (lf 138001863180320) (lf 6510321749) (lf 6510321749)) (node (lf 3227941) (lf 17181212708) (lf 3227941) (lf 3227941))) (node (node (lf 125906229469349) (lf 123156242071648) (lf 125906229469349) (lf 125906229469349)) (node (lf 614467) (lf 8264961099116549947444) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1130531063778312272) (lf 15638241477) (lf 15638241477)) (node (lf 3375457) (lf 127557308317776) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221568645) (lf 900827139132686376) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 8855401009271242670104) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 8265096213702441074752) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 1153035862943596552) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 270351) (lf 1080959579020197934) (lf 270351) (lf 270351)) (node (lf 65424767508519) (lf 8855446054063609479208) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544200348022960848916) (lf 1130531058946473992) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1112522164304265398) (lf 1098969576328445984) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31338296188937) (lf 109956397858883) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548467) (lf 7896017207143898185774) (lf 1548467) (lf 1548467)) (node (lf 6376054863) (lf 16845668388) (lf 6376054863) (lf 6376054863)) (node (lf 3424567) (lf 7305793459875714990136) (lf 3424567) (lf 3424567))) (node (node (lf 100617059360903) (lf 6715389545532692463640) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172896167502018) (lf 7822338320538517733428) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798663) (lf 1130537662458789992) (lf 7986798663) (lf 7986798663)) (node (lf 3244397) (lf 135255500439656) (lf 3244397) (lf 3244397)))) (node (node (node (lf 10134560903) (lf 810742495423397932) (lf 10134560903) (lf 10134560903)) (node (lf 385069) (lf 6641611585233067819048) (lf 385069) (lf 385069)) (node (lf 44535523139655) (lf 954873080487510088) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194641) (lf 1098955282677235724) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161436819) (lf 954870335466537012) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 7822230229749414133804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 1130534357749841932) (lf 1761367) (lf 1761367)) (node (lf 14020088509751603462204) (lf 13288128544) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 14832607373) (lf 1008918473160097859) (lf 14832607373) (lf 14832607373)) (node (lf 12953559221) (lf 7896071250339426730030) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668572) (lf 1130538757541249062) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211591) (lf 135252279214136) (lf 3211591) (lf 3211591))) (node (node (lf 57728185999399) (lf 8264925054926368129048) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486466154191170060422) (lf 1008905280899776564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 7674476113383164837896) (lf 132506789404873) (lf 132506789404873)) (lf 3391869))) (node (node (node (lf 110512261111941) (lf 954870334929666092) (lf 110512261111941) (lf 110512261111941)) (node (lf 12282405043) (lf 810740300225347624) (lf 12282405043) (lf 12282405043)) (node (lf 5436465225) (lf 1008918475039309900) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 1153012773601722382) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295670933) (lf 1008913531129298998) (lf 14295670933) (lf 14295670933)) (node (lf 35737953542169) (lf 7896071249239915102252) (lf 35737953542169) (lf 35737953542169)) (node (lf 761883) (lf 1130538755930636302) (lf 761883) (lf 761883)) (node (lf 3416479) (lf 140753058463776) (lf 3416479) (lf 3416479))) (node (node (lf 303139) (lf 13087244366) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 1008901980485697582) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 1130531062973005892) (lf 1925315) (lf 1925315)) (node (lf 3211601) (lf 129755526299716) (lf 3211601) (lf 3211601))) (node (node (lf 128105521160359) (lf 7896026202248525037592) (lf 128105521160359) (lf 128105521160359)) (node (lf 110514274869385) (lf 8265060179407863906358) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 1044909887320227848) (lf 1941613) (lf 1941613)) (lf 783715955561054232))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864780748853870616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160329) (lf 7527136356769936703512) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455598217) (lf 1008906378532208694) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930637) (lf 90169080578056) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7379454317793297612932) (lf 1008913530458210348) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16308920467) (lf 8264961092519480180776) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192781) (lf 1080981565829988430) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007157) (lf 127552879132686) (lf 2007157) (lf 2007157))) (node (node (lf 47830433718279) (lf 900825489529700416) (lf 47830433718279) (lf 47830433718279)) (node (lf 35737953443865) (lf 900814488709169196) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810643) (lf 1130517865612050452) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 1108019656671526944) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 1080980471888609364) (lf 1466531) (lf 1466531)) (node (lf 4362543137) (lf 954858786836348974) (lf 4362543137) (lf 4362543137)) (node (lf 7315726437) (lf 140754334285892) (lf 7315726437) (lf 7315726437)) (node (lf 3359063) (lf 8560226107782356140102) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409359877) (lf 83571205759000) (lf 1409359877) (lf 1409359877)) (node (lf 3020201997) (lf 918817895189413912) (lf 3020201997) (lf 3020201997)) (node (lf 59928551710789) (lf 918839882334961728) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080994218401956012) (lf 7305793433487435923464) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 112711552835717) (lf 900827139535339566) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025317) (lf 8855355982071061905448) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 1130481580922486792) (lf 5839167571) (lf 5839167571)) (node (lf 974963) (lf 747687700647411744) (lf 974963) (lf 974963))) (node (node (lf 14429905047) (lf 1080969474624847936) (lf 14429905047) (lf 14429905047)) (node (lf 864792845495992472) (lf 8265105209906579554348) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389369933) (lf 138004279394336) (lf 8389369933) (lf 8389369933)) (node (lf 3227943) (lf 9076626837863919976486) (lf 3227943) (lf 3227943))) (node (node (lf 8412526037914533249156) (lf 131954482577520) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 864790089736650804) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 140751447654427) (lf 16443547845) (lf 16443547845)) (node (lf 3514795) (lf 17181573200) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 954870334661230632) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 6420241649148895789096) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323533) (lf 8855446067257749012544) (lf 130306155323533) (lf 130306155323533)) (node (lf 131957436235950) (lf 9076842994153359736840) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 663565) (lf 107214061666350) (lf 663565) (lf 663565)) (node (lf 93696104703966975552176150) (lf 7379481350381815316524) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 117112149942421) (lf 140754333794312) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986815033) (lf 12348489760) (lf 7986815033) (lf 7986815033))) (node (node (lf 101715094462613) (lf 1008916274136809539) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056383) (lf 7527091332868290822190) (lf 2056383) (lf 2056383)) (node (lf 1827031) (lf 1130538757407031332) (lf 1827031) (lf 1827031)) (node (lf 3408193) (lf 7674737348549831868472) (lf 3408193) (lf 3408193))) (node (node (lf 8486285992611741450374) (lf 7822194189957278826520) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 963869282075787316) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 140754334613612) (lf 15638257863) (lf 15638257863)) (node (lf 3309935) (lf 17181818990) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13355835527) (lf 864785690951942188) (lf 13355835527) (lf 13355835527)) (node (lf 368681) (lf 7822203205952626606120) (lf 368681) (lf 368681)) (node (lf 61028197556295) (lf 963882476215320652) (lf 61028197556295) (lf 61028197556295)) (node (lf 141303419363561) (lf 107761535320076) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 99516071190675) (lf 1080971125033140276) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 7084369473998944649260) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 1130493675953225742) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1720439936224313406) (lf 1062963868517138464) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 120958896734348) (lf 112161125793868) (lf 120958896734348) (lf 120958896734348)) (node (lf 1548461) (lf 7822320302841473335342) (lf 1548461) (lf 1548461)) (node (lf 106994141370981130044981282) (lf 16845832248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457353) (lf 1153055657374416952) (lf 3457353) (lf 3457353))) (node (node (lf 31338833158153) (lf 7527082313574408159256) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 7896071254737473241142) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789159081) (lf 9002650693891923230728) (lf 132506789159081) (lf 132506789159081)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 918817891968114712) (lf 1335429) (lf 1335429)) (node (lf 8560118005452542083208) (lf 8265006119719660945432) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 936859236700815496) (lf 954863184882860086) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 59930162339885) (lf 91268592222216) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 9597722763) (lf 94568939749420) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 7822284270745919422504) (lf 31339638464533) (lf 31339638464533)) (node (lf 7584096337) (lf 131949717749838) (lf 7584096337) (lf 7584096337)) (node (lf 8389566549) (lf 1098959680723746836) (lf 8389566549) (lf 8389566549))) (node (node (lf 118207768879251) (lf 918839882200670272) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719541) (lf 900814491796176940) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 1130511268676403222) (lf 1827019) (lf 1827019)) (node (lf 3522833) (lf 1153022670682914852) (lf 3522833) (lf 3522833))) (node (node (lf 88255274414894044227608610) (lf 1008923970718318659) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1153027620231151800) (lf 8855446057362144362542) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 1130531063107223622) (lf 7315693637) (lf 7315693637)) (node (lf 3490135) (lf 129755660517446) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 878297596123529256) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 1080947480969461784) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 918839885421969472) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211023) (lf 7674737322161552801800) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 107214061289518) (lf 5301985295) (lf 5301985295)) (node (lf 9002857885867424759972) (lf 92367298871336) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 1130494775062216712) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 1062939679260966944) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 105564056027200) (lf 13745439023113) (lf 13745439023113)) (node (lf 516157) (lf 1008900882853265452) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 138005219033120) (lf 14832804045) (lf 14832804045)) (node (lf 3211569) (lf 1153035864956862502) (lf 3211569) (lf 3211569))) (node (node (lf 88859811084653856798556166) (lf 7084306412609045069848) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943860034904130) (lf 8855301945472603127860) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 16846274670) (lf 1892455) (lf 1892455)) (node (lf 3342691) (lf 1153051260938453072) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4764803079) (lf 1080971124227833896) (lf 4764803079) (lf 4764803079)) (node (lf 131403384938639) (lf 7379472340983537303592) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629901) (lf 8855355999663247949896) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856946257) (lf 1153055654153191432) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 663585) (lf 878307492533633076) (lf 663585) (lf 663585)) (node (lf 101717107957911) (lf 8264925065921484406828) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 1130504670935449612) (lf 134704470204565) (lf 134704470204565)) (node (lf 206715971502136) (lf 1107986671322202144) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 84122707067016) (lf 109964250021960) (lf 84122707067016) (lf 84122707067016)) (node (lf 1126004373065187498) (lf 8264961095818015064110) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1585320401457348640) (lf 1130512369261789222) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522881) (lf 1153030368606601272) (lf 3522881) (lf 3522881))) (node (node (lf 2751782949) (lf 774702707113295896) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 7896161325630509187124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 1108019656671526939) (lf 16040911015) (lf 16040911015)) (node (lf 3375481) (lf 9003074085033454960744) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122313) (lf 900827139401121836) (lf 1122313) (lf 1122313)) (node (lf 925741) (lf 783718702461075496) (lf 925741) (lf 925741)) (node (lf 100949364644900102929465358) (lf 7896161338824648720460) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057856721) (lf 747675606019473422) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268876933) (lf 864791188510081078) (lf 10268876933) (lf 10268876933)) (node (lf 35737953558569) (lf 8264961094718503436332) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951382) (lf 1130512367651176462) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248813248) (lf 140751447654432) (lf 17248813248) (lf 17248813248))) (node (node (lf 14899724438) (lf 116561319460942) (lf 14899724438) (lf 14899724438)) (node (lf 532543) (lf 918829986730311726) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 1130537659237564472) (lf 1876163) (lf 1876163)) (node (lf 3457357) (lf 8560181070686570725444) (lf 3457357) (lf 3457357))) (node (node (lf 7046897705) (lf 8264952076524132401176) (lf 7046897705) (lf 7046897705)) (node (lf 57729796874309) (lf 7527172402059630149686) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110232232) (lf 9076473698983914684424) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 954846689523949592) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 7822320290746845429784) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249731208) (lf 8855446061760190873654) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507057873101) (lf 7231952413996934955016) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624270987) (lf 878300895061114926) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 864783495753891880) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353741) (lf 1008922873085821012) (lf 132506252353741) (lf 132506252353741)) (node (lf 68727329169461) (lf 9076897043945958047764) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615582834823) (lf 107215269249088) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719513) (lf 8855355984270085161004) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056395) (lf 137999715434528) (lf 2056395) (lf 2056395)) (node (lf 3522841) (lf 114360215797796) (lf 3522841) (lf 3522841))) (node (node (lf 95119098552453) (lf 117656066375747) (lf 95119098552453) (lf 95119098552453)) (node (lf 140750441906360) (lf 7379517383576880857140) (lf 140750441906360) (lf 140750441906360)) (node (lf 6778560549) (lf 1130538759688732742) (lf 6778560549) (lf 6778560549)) (node (lf 3490139) (lf 17181491270) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9463472261) (lf 878301994170105896) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763674276) (lf 8855392002071987912728) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947084) (lf 1080969471202017344) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449731119) (lf 114358336749576) (lf 7449731119) (lf 7449731119))) (node (node (lf 122893) (lf 1008901984982138926) (lf 122893) (lf 122893)) (node (lf 9002857885867424645268) (lf 8265105207707556298792) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 1130517864806744072) (lf 46734814781461) (lf 46734814781461)) (node (lf 135805928259798) (lf 936839987327189024) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 18143619751945) (lf 918844280247222339) (lf 18143619751945) (lf 18143619751945)) (node (lf 516123) (lf 7527082325669036064814) (lf 516123) (lf 516123)) (node (lf 6510338135) (lf 1130504672546062372) (lf 6510338135) (lf 6510338135)) (node (lf 3391797) (lf 1153052357631524902) (lf 3391797) (lf 3391797))) (node (node (lf 96218610196615) (lf 756688308603781144) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907840344261) (lf 8265042163909842763828) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 2097403) (lf 7047274535) (lf 7047274535)) (node (lf 3309929) (lf 1153056758496673872) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4764917767) (lf 783720904101576748) (lf 4764917767) (lf 4764917767)) (node (lf 1071961176664260750) (lf 8264916056523206393896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898132620) (lf 1080973869248528456) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211025) (lf 747674506507845644) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161191059) (lf 98961281540148) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 7084360466799689891884) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098995421161226388) (lf 16845471756) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1711436585663037500) (lf 1098986069003108384) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 221195) (lf 954875284275494988) (lf 221195) (lf 221195)) (node (lf 4094074925) (lf 7527136368864564609070) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490641) (lf 1130533259983028262) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227973) (lf 9076734934150581715000) (lf 3227973) (lf 3227973))) (node (node (lf 2751782921) (lf 783709903281045528) (lf 2751782921) (lf 2751782921)) (node (lf 1035945575462789314) (lf 8265105214304626065460) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9076870068535266164902) (lf 140754334695542) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3187075) (lf 1153055660998295662) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92919001325703) (lf 94563235029036) (lf 92919001325703) (lf 92919001325703)) (node (lf 11216124835161132335144) (lf 7527082322370501181480) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 5436465229) (lf 8855401037858544992332) (lf 5436465229) (lf 5436465229)) (node (lf 1085498367919587536) (lf 1107963581577822222) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117110136316053) (lf 100060793167926) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655849) (lf 7527136367765052981292) (lf 3825655849) (lf 3825655849)) (node (lf 778333) (lf 1130533258372415502) (lf 778333) (lf 778333)) (node (lf 3195139) (lf 16509747232) (lf 3195139) (lf 3195139))) (node (node (lf 6509830169) (lf 131948912164931) (lf 6509830169) (lf 6509830169)) (node (lf 12953575607) (lf 918829989817319470) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 1130517868833275972) (lf 1892547) (lf 1892547)) (node (lf 3440975) (lf 8707800059272789360708) (lf 3440975) (lf 3440975))) (node (node (lf 92919941079177) (lf 7379517368183718068248) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101424440460528091144) (lf 900819989354315830) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906726091) (lf 891787497707929608) (lf 15906726091) (lf 15906726091)) (lf 756694357796782104)))) (node (node (node (node (lf 1597579) (lf 1008913529116033048) (lf 1597579) (lf 1597579)) (node (lf 15772016811) (lf 7822338305145354944536) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 900825483825446976) (lf 15772262603) (lf 15772262603)) (node (lf 132507057627309) (lf 8560117987306438590472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11610988683) (lf 864786796906020910) (lf 11610988683) (lf 11610988683)) (node (lf 101716973740181) (lf 900812292772921384) (lf 101716973740181) (lf 101716973740181)) (node (lf 131955422757064) (lf 1080987064193646688) (lf 131955422757064) (lf 131955422757064)) (node (lf 1103514964915290292) (lf 140747554947094) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14429642899) (lf 963877535526600768) (lf 14429642899) (lf 14429642899)) (node (lf 101716973658265) (lf 94566322126892) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321741) (lf 138001997414432) (lf 6510321741) (lf 6510321741)) (node (lf 3309861) (lf 8707908128071660404772) (lf 3309861) (lf 3309861))) (node (node (lf 99517413499013) (lf 123153624596547) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 8855256909476329340980) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1130533262801600592) (lf 15638241445) (lf 15638241445)) (node (lf 3408225) (lf 129756331606096) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 918826688060915747) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763625100) (lf 963853891463200792) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 954868682440998976) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436268774) (lf 127552476479496) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 663567) (lf 1080959575597277230) (lf 663567) (lf 663567)) (node (lf 65424633159703) (lf 1008898683830009896) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879316) (lf 1130533257969762312) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 135805122822326) (lf 1107976775717404704) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10330428900450345598996) (lf 109964249645128) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1548459) (lf 8264952088618760306734) (lf 1548459) (lf 1548459)) (node (lf 778327) (lf 1130531060825522212) (lf 778327) (lf 778327)) (node (lf 3391803) (lf 7674728341350577111096) (lf 3391803) (lf 3391803))) (node (node (lf 127005875364007) (lf 7084324427007554584600) (lf 127005875364007) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 7896125296833490157620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798631) (lf 1130538761970434152) (lf 7986798631) (lf 7986798631)) (node (lf 3309933) (lf 17181769832) (lf 3309933) (lf 3309933)))) (node (node (node (lf 11208302727) (lf 878300894926897196) (lf 11208302727) (lf 11208302727)) (node (lf 4362461225) (lf 7084333443002902364200) (lf 4362461225) (lf 4362461225)) (node (lf 52232238784583) (lf 8265105225299742343240) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584161873) (lf 7305739392490930634764) (lf 7584161873) (lf 7584161873))) (node (node (lf 945853788350218387) (lf 963869282075697204) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653869361651925142) (lf 7896017206044386557996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003847) (lf 1130537656284774412) (lf 65426781003847) (lf 65426781003847)) (node (lf 210014640652382) (lf 1098987168514752544) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12617678988) (lf 1008918479804039244) (lf 12617678988) (lf 12617678988)) (node (lf 12953559213) (lf 8265006131814288850990) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942032) (lf 140754334040102) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227975) (lf 17181376568) (lf 3227975) (lf 3227975))) (node (node (lf 57727112241161) (lf 8855220865286147522584) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575395639430) (lf 7379562420672666271798) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404841) (lf 639585916024897544) (lf 132506789404841) (lf 132506789404841)) (lf 3416479))) (node (node (node (lf 110512261243017) (lf 963864889196724268) (lf 110512261243017) (lf 110512261243017)) (node (lf 12148170899) (lf 7084369471799921393704) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192783) (lf 963886874261880910) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 7674674275065304383502) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283269) (lf 1080963977066709046) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543157) (lf 8265006130714777223212) (lf 4362543157) (lf 4362543157)) (node (lf 778323) (lf 140754333843470) (lf 778323) (lf 778323)) (node (lf 3449251) (lf 1099008059235991584) (lf 3449251) (lf 3449251))) (node (node (lf 319523) (lf 963886874261880899) (lf 319523) (lf 319523)) (node (lf 1564855) (lf 1080959575597367342) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 1130533261996294212) (lf 1925283) (lf 1925283)) (node (lf 3375445) (lf 130855037943876) (lf 3375445) (lf 3375445))) (node (node (lf 128104447402121) (lf 8264961083723387158552) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035271) (lf 8855355989767643299894) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930667) (lf 1107960283042938888) (lf 68727060930667) (lf 68727060930667)) (lf 878297595049787416))))) (node (node (node (node (node (lf 1106053) (lf 864774695835664408) (lf 1106053) (lf 1106053)) (node (lf 828755251310133384) (lf 864774696573861912) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595131529) (lf 1080963973643878454) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930605) (lf 8560027915313891016712) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 900812294652502150) (lf 1080958479508570156) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8929043885775664726162) (lf 819747499480105000) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 117656066375758) (lf 6510223437) (lf 6510223437)) (node (lf 8389566579) (lf 135249460641806) (lf 8389566579) (lf 8389566579))) (node (node (lf 47832447000599) (lf 900825483422752832) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543145) (lf 7822320301741961707564) (lf 4362543145) (lf 4362543145)) (node (lf 1810635) (lf 16845537300) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 140753863868448) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 116559172304980) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568160) (lf 8265105211006091182126) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852597349) (lf 1130517868967493702) (lf 7852597349) (lf 7852597349)) (node (lf 3408215) (lf 8707800060372300988486) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483101701) (lf 107212585271320) (lf 2483101701) (lf 2483101701)) (node (lf 7315234853) (lf 954846689524039704) (lf 7315234853) (lf 7315234853)) (node (lf 59928820162629) (lf 7822338327135587500096) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 7674728314962298044424) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13758734477) (lf 918829992434565166) (lf 13758734477) (lf 13758734477)) (node (lf 134702591025301) (lf 918826691282436136) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 1130484879457419272) (lf 14430150867) (lf 14430150867)) (node (lf 974951) (lf 828752495148040224) (lf 974951) (lf 974951))) (node (node (lf 7896026202252887867526) (lf 1080969471201927232) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 833265998702641304) (lf 8855401020266358947884) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101305045) (lf 138004547862560) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 107763280150566) (lf 3309863) (lf 3309863))) (node (node (lf 8412526040113556504708) (lf 6346436649659320827928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 7822284277342989189172) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 140754334384208) (lf 16443547813) (lf 16443547813)) (node (lf 3539297) (lf 8707908152260916215888) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221798021) (lf 963877533915988008) (lf 13221798021) (lf 13221798021)) (node (lf 7449468943) (lf 6641602578033813061672) (lf 7449468943) (lf 7449468943)) (node (lf 130306960629957) (lf 1008911877969543232) (lf 130306960629957) (lf 130306960629957)) (node (lf 131407344877742) (lf 1153051256106614792) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 270345) (lf 878301994975412276) (lf 270345) (lf 270345)) (node (lf 93696104730989123407757334) (lf 7527055302971760164908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206597) (lf 1130484879725854732) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852597305) (lf 1044936275599491104) (lf 7852597305) (lf 7852597305))) (node (node (lf 101715094462601) (lf 1080973872671359048) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466539) (lf 819750794927980590) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 140754334023716) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 108863999754296) (lf 3440961) (lf 3440961))) (node (node (lf 8486322021408760414342) (lf 7895981166252251250712) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47834058006599) (lf 1008905279020580916) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257831) (lf 1130537662861443182) (lf 15638257831) (lf 15638257831)) (node (lf 3342703) (lf 135256305746036) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11208417415) (lf 878307491996762156) (lf 11208417415) (lf 11208417415)) (node (lf 7583670313) (lf 7895990182247599030312) (lf 7583670313) (lf 7583670313)) (node (lf 61028197523471) (lf 1008918473160114252) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192074449) (lf 108861046964236) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117108257235091) (lf 98966986260532) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558581) (lf 7379517379178834346028) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 1130494775464869902) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303419248833) (lf 1071971067906097184) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 14966513807) (lf 112158508154947) (lf 14966513807) (lf 14966513807)) (node (lf 1564735) (lf 8265042160611307880494) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1130531062167699512) (lf 1892581) (lf 1892581)) (node (lf 3375437) (lf 1153056756886061112) (lf 3375437) (lf 3375437))) (node (node (lf 57728185999397) (lf 810731501045317656) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874311) (lf 8265006136212335362102) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992019110461640) (lf 81372987424776) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 918841536568459288) (lf 1597573) (lf 1597573)) (node (lf 1044936279962468488) (lf 8855301930079440338968) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560226109437932765320) (lf 8265105215404137693238) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792233005) (lf 8560036922513145774088) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476770955) (lf 94566322036780) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 7896071247040891846696) (lf 64325255864357) (lf 64325255864357)) (node (lf 101553901350691461298487368) (lf 8265105231896812109908) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8389566517) (lf 101165002326036) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893319) (lf 918841539252813888) (lf 10268893319) (lf 10268893319)) (node (lf 101717107974313) (lf 918828887218683948) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056415) (lf 1130512368188047382) (lf 2056415) (lf 2056415)) (node (lf 3408153) (lf 107763145932836) (lf 3408153) (lf 3408153))) (node (node (lf 88255274378863047984037892) (lf 1008923977362178134) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 1008901982364893230) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 1130533262130511942) (lf 7315693605) (lf 7315693605)) (node (lf 3359067) (lf 130855172161606) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483200005) (lf 810740302842593320) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 83571205849112) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 954868679756595264) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584210991) (lf 108860778528776) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 954858789453594670) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 8265096200508301541416) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 1130504670667014152) (lf 16309182611) (lf 16309182611)) (node (lf 7986896951) (lf 1098968476816801824) (lf 7986896951) (lf 7986896951))) (node (node (lf 18143619768329) (lf 105561438314560) (lf 18143619768329) (lf 18143619768329)) (node (lf 499763) (lf 6715425586424339398702) (lf 499763) (lf 499763)) (node (lf 1810645) (lf 17180131355) (lf 1810645) (lf 1810645)) (node (lf 3244337) (lf 127554489745446) (lf 3244337) (lf 3244337))) (node (node (lf 88859811120682653817520134) (lf 7895963151853741735960) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 864790092823658548) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 16846323828) (lf 7449944167) (lf 7449944167)) (node (lf 3178857) (lf 1153052360450097232) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2617368583) (lf 92367298560035) (lf 2617368583) (lf 2617368583)) (node (lf 855780147877691534) (lf 774711500119310376) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898132676) (lf 918844283468480584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211053) (lf 1153056753664835592) (lf 7584211053) (lf 7584211053))) (node (node (lf 10035389081661311385608) (lf 900827139937992756) (lf 10035389081661311385608) (lf 10035389081661311385608)) (node (lf 105015777091751) (lf 8855220876281263800364) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653364932) (lf 1130511268005314572) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056435) (lf 140749836845088) (lf 2056435) (lf 2056435))) (node (node (lf 101165338640532) (lf 112155421147203) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575925) (lf 8855256906177794457646) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600452128) (lf 1130517866820010022) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3547567) (lf 114361557975096) (lf 3547567) (lf 3547567))) (node (node (lf 31338833174565) (lf 6641611576436974796824) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821732469624815622) (lf 8265096207105371308084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 1130538762775740532) (lf 16577781959) (lf 16577781959)) (node (lf 3408249) (lf 1153052362329145452) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2751668233) (lf 918828892922937388) (lf 2751668233) (lf 2751668233)) (node (lf 532521) (lf 6715425583125804515368) (lf 532521) (lf 532521)) (node (lf 100949364644899552838074382) (lf 8265096220299510841420) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419347153) (lf 936826793187606542) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12147957909) (lf 878307492667850806) (lf 12147957909) (lf 12147957909)) (node (lf 35737953558553) (lf 8855256905078282829868) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108003719927611542) (lf 1130517865209397262) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303352131776) (lf 15570108448) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 14899724430) (lf 117653516173379) (lf 14899724430) (lf 14899724430)) (node (lf 4228309039) (lf 7822338317239982850094) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 1130538758749208632) (lf 1876131) (lf 1876131)) (node (lf 3490125) (lf 1153030369411907652) (lf 3490125) (lf 3490125))) (node (node (lf 7046766601) (lf 8855247886883911794712) (lf 7046766601) (lf 7046766601)) (node (lf 44535120437257) (lf 7822320307239519846454) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992018976014504) (lf 738665108095631368) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3473791)))) (node (node (node (node (lf 1597575) (lf 963853888912908312) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 8265042148516679974936) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 1008906380411404342) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 7305739390291907379208) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 909820592747806859) (lf 819750800632234030) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93091568025198314593337364) (lf 7527172394363048755240) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353737) (lf 8855446079352376918102) (lf 132506252353737) (lf 132506252353737)) (node (lf 134706416615636) (lf 1153055654958497812) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 118207768879239) (lf 954868679756505152) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107875993) (lf 954857684640317484) (lf 101717107875993) (lf 101717107875993)) (node (lf 1126021967398977738) (lf 137999849668640) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3178789) (lf 127554355527716) (lf 3178789) (lf 3178789))) (node (node (lf 125905692598437) (lf 1080987066810892384) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 7527091336166825705524) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 140754334302278) (lf 15906709733) (lf 15906709733)) (node (lf 3539291) (lf 1153051260267364422) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000343173) (lf 864783498371137576) (lf 10000343173) (lf 10000343173)) (node (lf 1062944631225090188) (lf 954846692208443416) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939107644646129676) (lf 105561438404672) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110620845065368920025317422) (lf 8560226073697495678984) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214715401) (lf 1008901980485607470) (lf 2214715401) (lf 2214715401)) (node (lf 1499191) (lf 8855401018067335692328) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 9127026696) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805928259766) (lf 11140382752) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 31338296188949) (lf 918844288233209928) (lf 31338296188949) (lf 31338296188949)) (node (lf 11584834534455200006170) (lf 810743595673223214) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338127) (lf 1130511269615927332) (lf 6510338127) (lf 6510338127)) (node (lf 3424565) (lf 9076897053841562697766) (lf 3424565) (lf 3424565))) (node (node (lf 127005338443943) (lf 6420241640352802766872) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713432342661) (lf 8855337974269622157364) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 1130533264412213352) (lf 7449927751) (lf 7449927751)) (node (lf 3178861) (lf 129757942218856) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4765048839) (lf 878297596391964716) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664227982) (lf 8855211866882985787432) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854107422429315212) (lf 109959484915784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722695761) (lf 828739301008474124) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013723795) (lf 107214463942708) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 7379508371979579588652) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 1130531059214909452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711436585662906428) (lf 140750642249760) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 12684796045) (lf 963882476215304259) (lf 12684796045) (lf 12684796045)) (node (lf 8389107765) (lf 864786791201767470) (lf 8389107765) (lf 8389107765)) (node (lf 141302345474257) (lf 1130534359494672422) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293509) (lf 1153035866164822072) (lf 3293509) (lf 3293509))) (node (node (lf 7046766631) (lf 7822203197156533583896) (lf 7046766631) (lf 7046766631)) (node (lf 963880284776317062) (lf 963869284625989684) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908841) (lf 630578716770140168) (lf 1908841) (lf 1908841)) (lf 3219847))) (node (node (node (lf 110512261111943) (lf 107213927071788) (lf 110512261111943) (lf 110512261111943)) (node (lf 1466419) (lf 8264952085320225423400) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 963882478765523020) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153054011731804368) (lf 140747018076174) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12147925125) (lf 107214598160438) (lf 12147925125) (lf 12147925125)) (node (lf 3825655833) (lf 864785691690139692) (lf 3825655833) (lf 3825655833)) (node (lf 761939) (lf 1130534357884059662) (lf 761939) (lf 761939)) (node (lf 3219847) (lf 2097184) (lf 3219847) (lf 3219847))) (node (node (lf 53330676293657) (lf 131954482479182) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575599) (lf 954858784151945262) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 13153894427) (lf 1892515) (lf 1892515)) (node (lf 3457359) (lf 1153035866970128452) (lf 3457359) (lf 3457359))) (node (node (lf 128104447402149) (lf 7527091320773662916632) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614661) (lf 918834384776822838) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943819) (lf 936823494652723208) (lf 16040943819) (lf 16040943819)) (lf 774708756306296856)))) (node (node (node (node (lf 1335443) (lf 1080947480969371672) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 7896125281440327368728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 8265042170506912530496) (lf 13758980235) (lf 13758980235)) (node (lf 1080994218402152652) (lf 8781478916191355863048) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13758472331) (lf 864786790463569966) (lf 13758472331) (lf 13758472331)) (node (lf 103916265447589) (lf 918826688195428392) (lf 103916265447589) (lf 103916265447589)) (node (lf 131956429430988) (lf 138001057775643) (lf 131956429430988) (lf 131956429430988)) (node (lf 1103514964915290292) (lf 108861718052886) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118209782145171) (lf 1008911880586788928) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288604825) (lf 7896161321232462676012) (lf 106115288604825) (lf 106115288604825)) (node (lf 8389402717) (lf 138002668584992) (lf 8389402717) (lf 8389402717)) (node (lf 3326245) (lf 9076897052742051069988) (lf 3326245) (lf 3326245))) (node (node (lf 125906229502117) (lf 123158389555296) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 819754096549871668) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1130534362313244752) (lf 16443613413) (lf 16443613413)) (node (lf 3440993) (lf 130855843250256) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074117765) (lf 918841537642201128) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 8855446045267516456984) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 8265105220901695832128) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080995317913796782) (lf 134149546344456) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 106505) (lf 1080971124630487086) (lf 106505) (lf 106505)) (node (lf 93694038668630720082395158) (lf 6641611587432091074604) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308434414017740820) (lf 1130534357481406472) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1112522164304265398) (lf 140748628738080) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10330428900450345598984) (lf 954873077803057219) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2056381) (lf 810743598760230958) (lf 2056381) (lf 2056381)) (node (lf 778319) (lf 1130533259848810532) (lf 778319) (lf 778319)) (node (lf 3522875) (lf 107764488110136) (lf 3522875) (lf 3522875))) (node (node (lf 127005338427527) (lf 7379472332187444281368) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412634141899923931268) (lf 8265060178308352278580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 140754334580840) (lf 6912794663) (lf 6912794663)) (node (lf 3342701) (lf 135255768875116) (lf 3342701) (lf 3342701)))) (node (node (node (lf 13355786375) (lf 819749701120606252) (lf 13355786375) (lf 13355786375)) (node (lf 385065) (lf 7379481348182792060968) (lf 385065) (lf 385065)) (node (lf 61028331806791) (lf 1008916276016054344) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507192107241) (lf 7674674273965792755724) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 1008905279020490804) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 8264952087519248678956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 1130538755796418572) (lf 65426780905495) (lf 65426780905495)) (node (lf 210014640652350) (lf 1107994367903711264) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14765162636) (lf 1080976071694614604) (lf 14765162636) (lf 14765162636)) (node (lf 1581245) (lf 8855301942174068244526) (lf 1581245) (lf 1581245)) (node (lf 140752589668560) (lf 1130511270958104632) (lf 140752589668560) (lf 140752589668560)) (node (lf 3293511) (lf 9076843020541638803512) (lf 3293511) (lf 3293511))) (node (node (lf 3825541157) (lf 783709906368053272) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 7527136373262611120182) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 6789041405042750504968) (lf 128108608430249) (lf 128108608430249)) (lf 3441021))) (node (node (node (lf 756688309476966532) (lf 963864884029186092) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16308936883) (lf 7527091329569755938856) (lf 16308936883) (lf 16308936883)) (node (lf 6510223439) (lf 1008922871206674510) (lf 6510223439) (lf 6510223439)) (node (lf 16577880275) (lf 9076626824669780443150) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230218758660702340) (lf 1080971125167358006) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638497305) (lf 8855301941074556616748) (lf 31339638497305) (lf 31339638497305)) (node (lf 680011) (lf 1130493676355878932) (lf 680011) (lf 680011)) (node (lf 3482023) (lf 140753326932000) (lf 3482023) (lf 3482023))) (node (node (lf 1351843) (lf 1008922871206674499) (lf 1351843) (lf 1351843)) (node (lf 1564847) (lf 95665833754670) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1130534361507938372) (lf 1990851) (lf 1990851)) (node (lf 3391829) (lf 135253084520516) (lf 3391829) (lf 3391829))) (node (node (lf 101716168319113) (lf 8855256894083166552088) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614601) (lf 918834387863830582) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792478797) (lf 140746615422984) (lf 68726792478797) (lf 68726792478797)) (lf 810737553325326360))))) (node (node (node (node (node (lf 1138821) (lf 878307490654584856) (lf 1138821) (lf 1138821)) (node (lf 1044936279962468516) (lf 7822284261949826400280) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107132035209) (lf 100063880265782) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722466349) (lf 6789149491433807593480) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 900812294652502148) (lf 1080958476085649452) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1482805) (lf 7379562412976084877352) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 1080987063388209230) (lf 7583965261) (lf 7583965261)) (node (lf 7852679253) (lf 1153052356020912142) (lf 7852679253) (lf 7852679253))) (node (node (lf 10268893331) (lf 900827140743299136) (lf 10268893331) (lf 10268893331)) (node (lf 4362543129) (lf 7896107278036934131756) (lf 4362543129) (lf 4362543129)) (node (lf 2056413) (lf 1130533258775068692) (lf 2056413) (lf 2056413)) (node (lf 3490059) (lf 140753998102560) (lf 3490059) (lf 3490059))) (node (node (lf 29140078370853) (lf 116556554731587) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744825) (lf 8855401021365870575662) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258181) (lf 13288128539) (lf 7047258181) (lf 7047258181)) (node (lf 3424599) (lf 1153035867104346182) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630585349) (lf 774711505823563816) (lf 4630585349) (lf 4630585349)) (node (lf 7315234829) (lf 963853888912998424) (lf 7315234829) (lf 7315234829)) (node (lf 44535388872717) (lf 7896125303430559924288) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994217999302828) (lf 107761266884616) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 918828891447050372) (lf 918841538044854318) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322458773) (lf 1008898681950814248) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 137997836353544) (lf 14295916691) (lf 14295916691)) (node (lf 974935) (lf 11006148640) (lf 974935) (lf 974935))) (node (node (lf 1253401) (lf 1080971125838446656) (lf 1253401) (lf 1253401)) (node (lf 864792845495894168) (lf 963864886579478572) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101305037) (lf 138004682096672) (lf 15101305037) (lf 15101305037)) (node (lf 3326247) (lf 108862791794726) (lf 3326247) (lf 3326247))) (node (node (lf 1368103) (lf 6641584554839210524696) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 7896071253637961613364) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 16846225512) (lf 15369543845) (lf 15369543845)) (node (lf 3162467) (lf 1153049061915164752) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1105927) (lf 1008898686447255592) (lf 1105927) (lf 1105927)) (node (lf 96218744414351) (lf 6715389554328785485864) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 1080969472007602240) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 1153052355618258952) (lf 1974385) (lf 1974385))) (node (node (lf 5436088329) (lf 864790095440904244) (lf 5436088329) (lf 5436088329)) (node (lf 93696104730988573316399126) (lf 7822203208151649861676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510330671253) (lf 1130493675819008012) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716105818168) (lf 1062950674377408544) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 101715094446217) (lf 1080973874818842696) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056371) (lf 7822239238048180518958) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 1130504672680280102) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473729) (lf 8560181064089500958776) (lf 3473729) (lf 3473729))) (node (node (lf 8486322024707295297670) (lf 8264916047727113371672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768226848834) (lf 1080962874132250676) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577847527) (lf 1130538762373087342) (lf 16577847527) (lf 16577847527)) (node (lf 3482023) (lf 17181868148) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355901063) (lf 900814494413422636) (lf 13355901063) (lf 13355901063)) (node (lf 532525) (lf 8264925063722461151272) (lf 532525) (lf 532525)) (node (lf 100949364644900102929465414) (lf 1080976068271784012) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419363537) (lf 114358605185036) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12147925139) (lf 98964368547892) (lf 12147925139) (lf 12147925139)) (node (lf 31339772813337) (lf 7822239236948668891180) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553951430) (lf 1130504671069667342) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248944352) (lf 1098992666072973344) (lf 17248944352) (lf 17248944352))) (node (node (lf 12751913102) (lf 112163273277516) (lf 12751913102) (lf 12751913102)) (node (lf 4362592311) (lf 8855337970971087274030) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 1130533261190987832) (lf 1925349) (lf 1925349)) (node (lf 3391821) (lf 7674737355146901635140) (lf 3391821) (lf 3391821))) (node (node (lf 57727112224777) (lf 7822230218754297856024) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453641) (lf 8855301946572114755638) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080992019110461608) (lf 675614713043927048) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 83568118751256) (lf 1138823) (lf 1138823)) (node (lf 1044936279962452104) (lf 864774699660869656) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044945627757707400) (lf 8855401025763917086774) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110016824881924623630630988) (lf 9002758780282980319240) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13624254603) (lf 107213927448620) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 8265006128515753967656) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556937) (lf 963886876812034132) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852564533) (lf 134150351650836) (lf 7852564533) (lf 7852564533))) (node (node (lf 12282175639) (lf 105564055650368) (lf 12282175639) (lf 12282175639)) (node (lf 101717107974297) (lf 7822338316140471222316) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728715) (lf 16845553686) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 108862657576996) (lf 3424537) (lf 3424537))) (node (node (lf 88255274414891845003001860) (lf 1080981565829988419) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140750441922748) (lf 1080959576402952238) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564549) (lf 1130534361642156102) (lf 7852564549) (lf 7852564549)) (node (lf 3391835) (lf 134153707094086) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 878300894658461736) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884109) (lf 7896161310237346398232) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344237589254090412032012) (lf 963875879145553984) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960527) (lf 8560181037701221892104) (lf 7449960527) (lf 7449960527))) (node (node (lf 11745222791) (lf 954858784151855150) (lf 11745222791) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 8855392010868080934952) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 1130511267736879112) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 1107975676205760544) (lf 7986667575) (lf 7986667575))) (node (node (lf 31338296188951) (lf 107215269625920) (lf 31338296188951) (lf 31338296188951)) (node (lf 499739) (lf 7084360467899201519662) (lf 499739) (lf 499739)) (node (lf 1810637) (lf 17181925408) (lf 1810637) (lf 1810637)) (node (lf 3326257) (lf 135251071254566) (lf 3326257) (lf 3326257))) (node (node (lf 88859811120685952352403462) (lf 8264898033328603856920) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 7527172400960118521908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 16509747227) (lf 7986815079) (lf 7986815079)) (node (lf 3211625) (lf 9076897076931306881104) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4764852231) (lf 92369916493864) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664260774) (lf 7822194198753371848744) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8117504253868195217548) (lf 954873077803106376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913489) (lf 639588115048153100) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 918833285130903604) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 783720901484331052) (lf 101717107859607) (lf 101717107859607)) (node (lf 990909030104334484) (lf 1130512367516958732) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056427) (lf 936856480001851424) (lf 2056427) (lf 2056427))) (node (node (lf 101165338640520) (lf 112163272900684) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362575917) (lf 819750798014988334) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457250336) (lf 16845684774) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178821) (lf 8560226100085774745656) (lf 3178821) (lf 3178821))) (node (node (lf 22542605918217) (lf 7084333434206809341976) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821735768159698950) (lf 8855392017465150701620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 140753863868443) (lf 16577781927) (lf 16577781927)) (node (lf 3424633) (lf 1153055660864077932) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4899151881) (lf 918841537910636588) (lf 4899151881) (lf 4899151881)) (node (lf 925737) (lf 7084360464600666636328) (lf 925737) (lf 925737)) (node (lf 1712209) (lf 954875279510765644) (lf 1712209) (lf 1712209)) (node (lf 141303419314385) (lf 9529720846) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14295441557) (lf 900827140072210486) (lf 14295441557) (lf 14295441557)) (node (lf 4362543159) (lf 819749698503360556) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568553853078) (lf 16845488142) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303352131776) (lf 15972810784) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 122058542596238) (lf 117660831105102) (lf 122058542596238) (lf 122058542596238)) (node (lf 516151) (lf 8265060175009817395246) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 140754334187576) (lf 1925351) (lf 1925351)) (node (lf 3359055) (lf 114362363281476) (lf 3359055) (lf 3359055))) (node (node (lf 57728185999369) (lf 810731504132325400) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 8265042165009354391606) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 747672307484590088) (lf 7449976939) (lf 7449976939)) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 1008895936929988632) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 900803496679899160) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 1080963974449463350) (lf 5302231115) (lf 5302231115)) (node (lf 132507057823949) (lf 7674674271766769500168) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1155085) (lf 819750794189783086) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 7822320299542938452008) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1080987069898653896) (lf 1008923972597448790) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 134706416615604) (lf 10066591766) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118209782161559) (lf 954870336271843392) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703145) (lf 963864884029276204) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810525) (lf 138001057775648) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 135250937036836) (lf 3195173) (lf 3195173))) (node (node (lf 99517145063557) (lf 1080987068958376032) (lf 99517145063557) (lf 99517145063557)) (node (lf 581699) (lf 7896026217641687826484) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 16846028880) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 9076897071433748742214) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 878307491728326696) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763674252) (lf 8265105198911463276568) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114897932) (lf 7896161332227578953792) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192090799) (lf 8707800026287440527368) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 122889) (lf 1008913530592428078) (lf 122889) (lf 122889)) (node (lf 31339772698647) (lf 963862687556223016) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262509879364) (lf 16845438984) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 135805928128694) (lf 1044926379994693664) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 31337759285257) (lf 109962102161480) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564861) (lf 7822230230848925761582) (lf 1564861) (lf 1564861)) (node (lf 794719) (lf 1130512369127571492) (lf 794719) (lf 794719)) (node (lf 3408183) (lf 1153055656166457382) (lf 3408183) (lf 3408183))) (node (node (lf 100616656707719) (lf 6641602569237720039448) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111478853765) (lf 918833285265195060) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 1130534363923857512) (lf 7449927719) (lf 7449927719)) (node (lf 3195245) (lf 130857453863016) (lf 3195245) (lf 3195245)))) (node (node (node (lf 9597689991) (lf 810742501865848876) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 774711503206318120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898083468) (lf 8265096218100487585864) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194665) (lf 936825693675978764) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161207443) (lf 954862087988478004) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 810742496161595436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 1130533258238197772) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1711436585126035516) (lf 936857579513495584) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 14832279693) (lf 1008918477656555596) (lf 14832279693) (lf 14832279693)) (node (lf 8389107757) (lf 7822284274044454305838) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095056) (lf 1130537658029604902) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162439) (lf 127555697705016) (lf 3162439) (lf 3162439))) (node (node (lf 31338833174537) (lf 7895990173451506008088) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035937878814244998) (lf 8855446060660679245876) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108807456308923179341512744) (lf 6789032397843495747592) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375485))) (node (node (node (lf 92919001325701) (lf 954857684640227372) (lf 92919001325701) (lf 92919001325701)) (node (lf 3691421747) (lf 8855247895680004816936) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434569) (lf 8855446073854818779212) (lf 62127843434569) (lf 62127843434569)) (node (lf 1153054011597586640) (lf 7674593210272011567118) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14295408773) (lf 963877534855512118) (lf 14295408773) (lf 14295408773)) (node (lf 35737953542185) (lf 7822284272944942678060) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 1130537656418992142) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 1099005860212703264) (lf 3350935) (lf 3350935))) (node (node (lf 6510092321) (lf 8322138179) (lf 6510092321) (lf 6510092321)) (node (lf 1581247) (lf 963865983540903982) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 16845930564) (lf 1990891) (lf 1990891)) (node (lf 3490127) (lf 127556503011396) (lf 3490127) (lf 3490127))) (node (node (lf 101716168335497) (lf 819738700300075032) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147973) (lf 7896125297933001785398) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 9127067656) (lf 16040943787) (lf 16040943787)) (lf 878296495538143256)))) (node (node (node (node (lf 1597587) (lf 1080971123154092056) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 8265060162915189489688) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 8855337980866691924032) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080994218402152620) (lf 9002839845076273135624) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11610988677) (lf 900815593925050414) (lf 11610988677) (lf 11610988677)) (node (lf 103916265447573) (lf 7822338313941447966760) (lf 103916265447573) (lf 103916265447573)) (node (lf 131956429430984) (lf 138005084799003) (lf 131956429430984) (lf 131956429430984)) (node (lf 134705476960436) (lf 114359276273686) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 12282159239) (lf 1008911876090257472) (lf 12282159239) (lf 12282159239)) (node (lf 7084382990303170461848) (lf 8265096202707324796972) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6241820749) (lf 262171) (lf 6241820749) (lf 6241820749)) (node (lf 3162407) (lf 1153055656032239652) (lf 3162407) (lf 3162407))) (node (node (lf 6641602578041397330052) (lf 131952335093872) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 7379562419573154644020) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1130537660848177232) (lf 15906676933) (lf 15906676933)) (node (lf 3473761) (lf 134154378182736) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221601413) (lf 107213658636328) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 1008889887736987672) (lf 3154468903) (lf 3154468903)) (node (lf 114912724033677) (lf 8855401031261475225664) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080995317913796782) (lf 135249057988616) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5435924489) (lf 95668451377198) (lf 5435924489) (lf 5435924489)) (node (lf 93696104730989123407855654) (lf 6715398563727063498796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509764628) (lf 1130537656016338952) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986913385) (lf 891813885987192864) (lf 7986913385) (lf 7986913385))) (node (node (lf 10330428900450345582600) (lf 954873085252239432) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564851) (lf 7084369475098456277038) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 1130534359360454692) (lf 15101321431) (lf 15101321431)) (node (lf 3350935) (lf 9002893914660080746552) (lf 3350935) (lf 3350935))) (node (node (lf 6715398561535624495238) (lf 7527046284777389129752) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670170696942895236) (lf 918833288352202804) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 1130534364192292972) (lf 16040927463) (lf 16040927463)) (node (lf 3211631) (lf 17181802604) (lf 3211631) (lf 3211631)))) (node (node (node (lf 10134610055) (lf 878301994438541356) (lf 10134610055) (lf 10134610055)) (node (lf 532527) (lf 7527055300772736909352) (lf 532527) (lf 532527)) (node (lf 44535523106831) (lf 1080973870054113352) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419363565) (lf 8560117989505461846028) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 46732801155093) (lf 1008913530995081268) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 8855247897879028072492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672326) (lf 140754333827084) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 210014640521278) (lf 140750776483872) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14765490324) (lf 1080976068271767619) (lf 14765490324) (lf 14765490324)) (node (lf 12685058221) (lf 864786794288775214) (lf 12685058221) (lf 12685058221)) (node (lf 140752589652176) (lf 1130512370469748792) (lf 140752589652176) (lf 140752589652176)) (node (lf 3342663) (lf 9003074058645175894072) (lf 3342663) (lf 3342663))) (node (node (lf 2751766537) (lf 6715425574329711493144) (lf 2751766537) (lf 2751766537)) (node (lf 44535120453701) (lf 864791189248278582) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789388489) (lf 7674485120582419595272) (lf 132506789388489) (lf 132506789388489)) (lf 3473789))) (node (node (node (lf 900803497552822404) (lf 1008900885470511148) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12282388627) (lf 819747496393097256) (lf 12282388627) (lf 12282388627)) (node (lf 7583965263) (lf 116556554731598) (lf 7583965263) (lf 7583965263)) (node (lf 16577880243) (lf 107761669537806) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 100063880175670) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 864785694777147436) (lf 3825639465) (lf 3825639465)) (node (lf 12765570287955020955674) (lf 1130494775867523092) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3547567) (lf 1108016358136594464) (lf 3547567) (lf 3547567))) (node (node (lf 1368227) (lf 1008922877850550356) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 7896161322331974303790) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 1130537660042870852) (lf 1990819) (lf 1990819)) (node (lf 3424597) (lf 17181474884) (lf 3424597) (lf 3424597))) (node (node (lf 128105521160357) (lf 819738703387082776) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147913) (lf 954863182198456374) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478765) (lf 6125057697579801018376) (lf 68726792478765) (lf 68726792478765)) (lf 810731500307120152))))))
set_option maxRecDepth 524288 in
private def p29541 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x200a40bc91d02e2205a867c34106760854854821302be033c82fc0b102cd3ece201855d07f20e7403a807900f6434c5f8836302c2057c04d905f1f65431628684e7024a05aa855c36302c2026c0af80212156033c85dc34b0a1a05aa7d9cfb302e605c45f286a91f913ece7d98177102e008407480e7219e43127d9c9f121761aa47d950d386b643461bb838ea197100c0ab840500ea01e4865839d0a5a2fc48688363088a0f0404d85a7047143461ce852d06c643042228232a1970e74109852d17e211141e085650cee18f22afc33b06820e3a2aec55f0a0215720abc40300ea055c10a821321951cf63f883350e9a1cf2867c4ab0a86139a160c2c1219b1fac39cc7d10e71432e05890ac9f431aac7d050c98d523eba863c6a71f43032c7d050c5946e28c44fd8a3f13d61a4c3558fc4a1630e742b484ad078214b407484d0a0bf0e742d183c10a5a132c0af415782ae0d6c8588405080608cc0fe835b07120dd432285c720bd43062d3839d17e20f0486090bf8a5a057a0abd0b100ea01e40ab8bf106c6057c0b0809b217e430411950c38aca18f2860c39d0b4e416c07483c0a17f0d8c0af8bf1073a42a410980e9078215943224157a162055a85bc6b50d660b5427450b585a613a20abc079073a01ec2968bf10782169c2b685a30aca140c202840300ea0d8c119823b068a42a410981570562036c85a8345216e036a85ec0b102d942ee5018485141542e60b9817118722ea43498c44a16f046419150ad819642b285ac207038e0b5482f50b38a0208e41a090a902d6033c0ad50b18cbe167c5f8861ca15f15042ab50ad81723a02855c09b02be0344010505f8196417a854c181042a0082853c5bf0c75429615c81aca1470dd41c450a18026160284fc5bd07970e5c1e5509d8b9218ea84dc39700aa0f3284cc2790695425e0bf85cb0b011c063218700a10b172c842472d8f921cb284ac5d703561f4e32187ac8e531f4c39447e58fca1f9c3bd4e1183aa07b470850938d7e3682848c3f107ca32c2847c213049942366b5828b1a11422e3458d08a11312dc3ee877f8fa21dfa843c039077d421632f863a8cfb1604366867d0a291f6617a830717b51be63ec86f90f36152a3e7c7dd0d8e1bee37d87cea107147436843ad872a0eb21e3c397078d1d5e3e987569d53420475b81cb1d5142060f081d51d4541fe0bc818ca0fb016403f507b849a18fa83cc3550da541de68e80c9194d41d61ca858707d60eb2727ce4f018602cc7364e4f9c9e02ec72b5073882e146c2174ff386f63fca838c52b0762113a837c6a70db541b61ab860d0dad10de3d087a30e9110c621884f7086d1bd6280816c872711ec3158fac872305f401b85a5054607f40d1408787260cdc1c84085810e001404246f380860eea001c0030dea1bca1edc06707b541ae2a686e120d33f9c3cc5067824a022c0b3470f8fa21c3a1edc39f09ca17341ed41f982fe0b3c0fc81c4a0cb16240c6506385020d2a830c6c31e5d417e7a68f990d863e8282ec0cf0249416e1ce817d008a008282cc4a50a2911162cf84450781415e2d3804507791d563cb87548e2f1f5438b50558b86414a38ec0d106951bde37b871c87ab0e7c1ea5053873e0f5a827c5c90ba2093a7f7c39f209d1dd67f78774a0a317c431d504f8ba20f5a826c5cf0389412e0bf81c6a09314a47eb504786c615423b7c76f0fce1e62822c0f7208703a401050418426094a2a8c52d0aa140fe29584cea07b0e7c1ed503ba062153281cc17f0ba2071a81bc35d071d40d63f3876e8f731f243dc47518faa1d42819c5d103891e0e3f387828dfb1bf43ba50319fd21e6a817c7830fce1f5a3c5c7a30f151e1e37d8786a05314bc7ecc35d02c11c6e3aa87970e35317e1ad901697e314bc7ec47a78ea21f543d7474b8d1a0d5436a47318e96124c24785270e621e9a5dac35d07112b962f8861e8e630d741c482e3176a2fc47f1831104d63f640af902915aa2c0c57280dd0d1a0d5429e836f0d5209dc3984bb586ba0e241718fd91612098c54c8fe306222ed25f8c26f04d63f645254bb598a6317c5da8bf10a7a057c346835506de1aa413b80dd0e631b7c14a87e50fce1cc2816c213049d3c0e34685ed8d523c0a2f5c5eb0aca17b22bbc5710aee18ea815c5650ace18ea814c26b16153fb629e8feca04f171c35a50259fce1f5a811c53d0c561b6a810c35b0711407e18e8388a0270c647f047a78926123c29387a71fb2404a80ec0a102c1406e0c081830695406680a8384a02f084c11b50159fb61b82809c27104ce2c22808c6bf1dd93fd61b38ff4a01f3ff41c2500d83220d7c118500b815e05b2804c0d702d51cce3ed8732a00f0e841d18514a00b128c25d50038946138a800c2791fff084c1af834a9ffb3fa43a14ffb86c23fe6076815e9fef05840ae836101f93fd613b82c09fe7043c0b54ff18b460efa60fc7150c871f4c38f46418c8215bc32147a7983e3f641358af08e97123c24983770f4e307c1be825f16cd1bfe37f874a8f4f123c1bb827106fa09845a846f18de21e9c2b14fef8f8e1fb27f6c62b0dc13fae06780209fd31f6c3ec4fe78fce1f927f2c4f708d53f8e18b8fe186b20e227efc35f04653f762b187ad0fa61e9a7edc7e50fce1d027ecc0a51faf0d8c0b04fd58a6a15322a8c0ef02bd153e2a884f30a9d) (ReplayFast.packedGroup 6 0x1bce1ce86f2a0430dd481046818d9a1a0210ec1810439070e0bf81c2883f0e8420f41a582fa06920d1c17d034506860be81a0837f05fc0df43bb873a0eea1e0c39d07810f661cf83d8850b060c142419f82fa067a1dec39d07790ee61ce83b885ab019416a47d58b9a1f520fcc06503f140e60349038a0af0e7482b5123887e0ef2890c34506820b6288fc107004108ee323863a846b08d419d823aa12b075484a511d8b92414a14fc59f053d40061bc9000a213016c0fb90e28e4f1cfc39347a983d644220ecc1d90f51446e164834aa23315fc2ba86b2a22f171c359509582f6090c3289094a22b1f4c2eb506b8a6e41aa889c07d209b001c05842d582fe0b5482650cfa19e175a0e0c17f05a2173c0e045678a5e159a871c17f21c544463cd877d8fb61df21d7c395075d06b60bd81ac8f5305ec2d987a8a0bf01940bf82d520bd40ce0bf9032a10f05ec8435033859e40ca047c08f0a29443e2c385ad0ca2175a871c5cf21c544362e786b28be717cc28a510b8be21872884c6570bad020e0a380828fab0e7c03384e507b11f262e183d7873e01741eb47b78faa1eda3e0c7c90f81441e113858b085643ba041c03501051f1631a87270e7e1f12882c2190499440e01c807ea2030f7404050ff86ee059a87ec03500fd43ee0bf9032a1f3050404144d7806a01f2269c4d30a06135a87bc54321eb0ddc0b643bf873a0efa879c52d02b91ca61ae815a8e3f1ca438f50f186e60b5c19c83888f530adc0d6429f873a00fc3d4429b853e0a6c1a550a582f64292877c5ef0c2143b611e80b0a1ab43543ae47a988920ef2223c447087214522ccc7d50f52158a0e2c17f03890fde2e183f70b3217a2875c75d0c6a1e5c3e150e982f60124852c5bb2149439e2f88620a1cb090c31a50e385a20712870c395004e0eba82ec14320b9437e32e863f8b7e18fa264c4c90d29437633c86b2a1b705ec2de81ac83f317140fc50d58f2e1c92867c7570f59421e12181aa89df0e7c1fc908689db13b428484ee9fdf01a47f750cb894a13aa7f8c39d1fe1431615d90c48e0b16e426e83cc85bf1e5c38242dd85ba0cfc16f50c780660eca862c17b21891c060bd81d703561c0403850c58b6601440d643d3873e0f4a159c06307ad0abe1598339055d42fe29290ad8a7e155a819c0692065410e077852d09a13fde24786229f430d3c5d6835715a50d3e1a8834d069e2b82744cec30d3f04dc744469982fa00f40cf462786120c144f046238a4a155a2b4c69f0ad21a622b3c017013a3fda0b2c6270ace188a0acc68d0d2230ea0abc157145611cc5104157890e11fc50c40d381a6055c201839d00ea01e403d904306ba05647d0816521593e8640b833702ce3e8419c8155217d43062d381a4a17f14240b2808b217b036c0104159902e0cf419b839d02da3e840ac808b0042029c21c84c6a17719e434b50b98cf2168c34b50b3866e42ae2a0816c81a7100c7d980d2838f0dec1be81c6a0cf0de416b50098ece1f6c3b84c6588fe122c2438c649fa73f4c7cc418d82f200a4114818c9fa73e7c3628f4c81a7100c0698fa18196030473346bb86ee3f8c0b5867f819e03f2069c40300ea19fc06946b781f20ab233fc37d215a111604580b081a7055c1fc8405080601d403c807b01a6112435d43b38116029a069c39d01a60e3c40b83b30a0e14340af816b02da033c0458020876719dc35b838f102e0e74053802107620ecc223815f01ce0344067869f0696059c0588249088a05dc0b98a0d07262812222c445147a282c13489c6888b05c485c8c43186218ac7e940d38dd63f8c1c4831101a6111433f46bb814e1ade04590ac8cff19fc05383b1088e057c07e80cf01a242ea33fc01720cd111622285430d6e03f40af85030a0e139c80d834b0cfe0a1235bc3b1014e022c0b64445802e12ac053844702be033c06884e90a1a0d2a069c38906220e741a48181011a00840538439088e057c06780d30a2a11142a1816701620924339855f0d6e431c64a46b782e627f47d08a388abf1adc2b886ba888b191c373422b84d6271a0abc3f9080a100c03a807900f6055c2af835b20860ddc1c4831106b60ddc1c7900904561112804c6730dcd131e8048514898703a485f422b873a167c224822b07820e74296815f2156130c074857f0aea406c35a90c4888b2fc41ce815b02c2131c22283c10b4e08ea858c17f20bf173c0e3504388063eca820c3752081157e201855f1f67150429485568abf0e7403a807900f62fc41b1855f0a5a11141e085a7216601e41ce807b17e201d42af852d0782169c222850106c6026c1198341042642f22afc36317e2205c1ce816102be157c04d802101d20f042cf836302be205c0b0809b0042033c7d983410426417a7d9c3630465055e1ce807500f2055c2bd856717e20d8c1e0852d02c2057c04d90428abf026c8604157880a100c1ce807500f201ec0ab8fb30b8e432c1ad80870abe07f4188823304621ad4224809b0afe19e48588020a19715741ce881717e2432c10990cf0a5a111433b90d521b205c451e8a1f147e121c3018faaa1b32d6c86bc261188543560bb8173139e098450650cb86c62fc41ce90cb0a5a11141e085a70465432e2e3839d21560df43224fb38806055c2ae839d00ea01e403d90cb219e434c7d9837b2156205e40b817702e6)) (q (ReplayFast.packedGroup 6 0x59a938c543022205a2937c4690dfa1e22936c543022205aa7c1c37b023e059a385c70b0f493dc605081629c6b3dc471a83e31f05439e33090e6a4d70f7c1f68e14a4d306c412841b7836e0b727eecfdd0bad095607682ae84a309541a08250a4cf03bc879524786c2491a836c51b23d241b2932c1b105b9498e07784cea24306c4890824ea3db1b7c8e282fb23d949863539002a4bf14a47fd525d8dd2156262cc68d0d22316292dc09702b5496628e874aa4af12ac06d525584ea0d2a929c375203d494618e8bb4a49f0c74830524d86ba453a925c061037d492634686c6a45348a43ee524781da056a922c3752025490e29186d68e7b1aa413b873d0dbd49060d981b9064948fe36391c50dbd48f61b98bb4a47714948da523986ba03740ad52378362093a91ac5190a8d48ce06e84ba8db3183429186d8a463148c836522f86620a52916c417086548ae34586c6a4531dfc25d52278372419a912c5691f8d488e30c86150b0148861b591f98a7647e290fc6a7243b0dac36f514f86e6453a90dc78b09c548661888388a42f1e6490acfe7242714dc8db47e589461a9c25d87e50dbd484613c920f83220aa2906c62d0dc1482e35386c68e771cec3f05209836e0b5a903c2770d2647da902c5210d8e46c436a50cda19a1b7a901c5292092057c01d809b01c20082900c27723ef0d548fb51ffa06a11aa8fec27f23f7129c06d51f98d4e1b7a8fbc2950e6a1f7436a51f581da0ab28f9c191055547c61ad91bea3df129427451ed8d221b1a8f5c0610041157624d855ca3d31f848f3c7770a8d479635491e3a38e46da8f0c5210e95477e2a08ff2a3871abc13b91c2a3bb1dd423351db8a7a105c8e751d98bf210ca8ebc5f9046d475631986e0a3a71fa48e8cfe90e95473e370877508d54736290868b0da9472e23587750dc5472607c815ea38f1b1c8e2c6fb0fd5470e39e86e2a38303740af51bf86ea0e3a8dec529226946ee35786dea37314f48dbc36f0d521b7a8dac53f0ab146ce18e8086a3631bec3ee478b8f161fba1ebc5cd07ad1cfe39f87e0a35f08c410b861ca35b0dcc1858fe0833f01040cf51ab836209328d4c3110bd5469e2948fd8a34b14a40b0406780ce0f528d1c59322e146862cd803703413fae02f8feaa33f16f40d5511d80c644722c7c4b50b1d44ee26c82b52275467632386408fcf01843f3519b807a06821dfc5a7077d462e020918aa333019416781c4a32f01042d282a70345465601f83baa32716248b845f78b4e01141e0421d8bee08728c8c02700e1463e2c485ad0ca245848b8518d819e0a8407e503383e240ca1dfc045077d433e1fa87a0899716b4327845d219d010e02184ca8f4300fc3d050878b6e421a8c5c1ff0b36462615081a2a30b0a348c251878b260eb21fdc5c307f546162c8818ea30709e416d518180be454a1fdc3fb056545fe2e881c2a2fb016c03e504da09a01fa8bdc65b07ca175a8bcc3731fc5433e86783caa2ef0eb43d385d6a2eb015c0459152a2e707cc04051718052088c83f516fa1da1c523c7c77f0f1d45b62d281a2a2d70d7c80b51698216036a8b3c59b034145961ba8fe2a2c70a840ad51618e2e1ebc2eb512f8b7e44ba8afc5a7034545762d381a0a2b701640a2807ca2b303b41b0852f02bd455e01885890bae1ebc3a88717075a41fc210821f218d1f4e2d987d288af16cc0ed81aa88a311442828456a2ab16f402a824308ba1d7a8a9c5bd00aa43b632190ed0355454630d86728fcf092c3f35123a24641928a7c313071145362a587070f35452e13c82a8a293086c2c051478bee023410e5145899a03f28a1c5bf0b2a19742f35141895e00bc1d7513f884a41d2165c2cb0249076602881d8a27b172481e501d809a40723e9d0950cb61f4a832c02b20c9163e2c783aea27706b486a83cca27309040d55137866e0b8289ac35d02bd44ce13d80daa26314040af512f8cc61792896c27f01b544ae297815c9fe315040b444cb89963fc2894c05d07a9107620e8094a24f34dc28a5125868a0b82891c7a720e51f4e3e99072a20f41cc2c3802f0f5e1d441d750b78b620f2a84ac04d048216cc0d550738b0e175a837d0d521b5419621390748ebf1d7c84f4f1b8cb6196478d506186ea2ed280ed1250b7a09043af500b8aee445a7fac6e5010d3c86294815c8ebf1d7c39381aa8fcf172c0e147db9e1e0f7c78647d18b9e42da3e3c05720a51c0602487008f5716cc84a47a98b061ea23d1d0611e411e861ce91228e0b1934883469f872e1c120bcc17920c904e609c869e8f2f14ec837479588e241ca3c9c52f2039062e0bc818a831305e40c4418f82f2063a1d5c39507551e461728ff4835f05ec0d743cd872e0f320d5c17b035506a60bd81a88e9b0df480543c9872e0f221e7c397079d1c4e3a687128e171d34385473b8f461cea044c7a301111dde3d187a08edb1e8c3bb473f8f461db2388c7a30e211cbe39f872e8ebb1e5c3ae476b8f8e1daa3b1c7c70ec51c263e387088ec31f443b047358fa21cd2383c7db0e0d0cd63ed83348ecf1f6c3b3478d8fce1e322b1c7ab0ac513fe3ca84fe8f1f1e4427f478d8f1a13fa39dc79309fd1c1e3c784fe866b1cec19a40898e0e0222892c5bd00aa117c1e550db80aa436a159c39f0565071e0bf81c6a18305f4860418d8b1a063284fc055213d) (ReplayFast.packedGroup 6 0xc340d88233205a1974103537f86ce0bb41c2537d820a1abc1614303a6fa0c0c1768a82a6fb27ec17589aea6f70d4436a53798dd63b32908c6eb1a5d01de03b921126ef099c595521180ee484418d937584da2aea908c0770dd60d840768ecd060a0bbc55d921118294cae0c88234a3ab3194986899788e6321a3f8c197055101de03b82e30dd60c3c4cb932b063609b442487f0932f01dc171830f26560d441b583850e821d0c7f48fe706d6265c5a58c031ff314f48ea49979fce4b048db853d208e31f23f8c35f06fa4ae4697901a8deb00fc267443180ae017c0a54255a5fa1fc203bc25508624cd407686f500ee05424cac6eb0ced1bd61b0837d22b2491c7fc83b30de919ee0c1934084ab10c412a8271132a265c95c425586be10c413680ed04aa09e41bc900123e60aa436686cf0b4a05f40c888490b024ba40dd902c84ab03b4109835f06a24dd40c8900d26de095411982a9013e1f5c2ce861503060cfc7f3867b11f246ec936898ca6eb211c42492b986be0df49238ff90136027c28085070e9a4da4010443188624d3210bc6cf042e0d2a218c431265d447e086911e88630d7c1a880ed22b2411c923809704be2dbc5c0931103224ae49b782a916ca1f7c9618481074e1dac2fc8430a6e7015c040536f86be06449b75339814a4ce28fdc10723f54dc61f48f4ea6df0aa415792c30d0617e43695043894a410a9b6cfe90dad4dae01e83b2a6d309ec7ff534b815e4d2a902c68b24094d9e918873f26053dc607a8f70a6574cac7fd5365a5822ab28a8c49122a14d8e04f8020a6c30ec493d532b8a5a4caa9afc16d01164c5a9aec69505594d6e07380f500414ae62f192b8a6b30c1c17789faa6af0c141778a828d6f0d8435b53559d9a4d4e1828307135d4c0e291860d26054d4693e816aa69f0c1c4ec528f80fa4a3a9a6c25f04e22e2a9a5c0ad00414d260718020898f05ac2638124a68f1a2c782534590fe220c2c0534395d60bb44e3534184f6008213ec35f1ffe406c13e8580a67f148c2908c6ca67b4bdc61c533b8a46183404c92310fbe1dac9168c30a67314bc0b141b3836602bc12851c98a5e0d848e4879302be1d342b3933781ce008299ac26d04ce294a999c24f264e094a992c15f264a0582998c0ed0561452680d914906954cbe12f932d84ce2b2a995c26706a22bac58f8367201e4b02994c06121c54c9e03081c4a64b00ec053532382c2057c01d83b2a6432d6c12e8a8ea63f3adc75d86bf1d714c7613e834aa6370e741cf8408a6331ee438c530786be4c1a98bc16b02da4c5602f80b0a627005c092531184da097c533530f80b606fa986c0a518ed4c2e1d8844ca61309c41338b28a60f08cc982c29906954b6e29692daa6070264916c47324594c0636b92ff86ce403a97ec6ff07094bee1b180a5046d4be61bd834aa5ef0d848e452f586be064496182b0a5e70d7c07c80a502c5490e3019242a5e308648d552ef86c2057a95cc07b25714bb61af819d25d7084c11952e98c6e18e42c0517f8b6645fa265c3e5099545ee2d8917aa2470fac89147d387d61f4a2b3c0070acd48361b8920ca3eb12949314fdd88e23f728f9c36123e9463e1af91f2a27307848c742cb81aa0b2a0a9c04d227102260a98088a3770dbc8dd51878062461a956c5c72559467e02a919e8b1f00bc2c746d986ae1b628e4c52d239142560ea90948d3f014c34f52e786ee42aa972c4650c9a16d412285ef0c694b8e1ae8550858b1684162515d808a45728d0c2012341430602290c0a5c30ddc93652df8a82156296ed057053e08c296dc15f02c2022c82252d981ee058a96bc1b120cd46ee29d91ba8c03181c30052d58a6e152a901c36324054b4e96885810d9a09f47ff52d1836a18e4816467b81da0c6c15782a90cf609ec2c0863923d54b3e6698514a59b0d0419b8232a59705d42a7455b8a821b942ad52c98a964b1e83486dea3570de48d544ff882e147c27f52c5821e0dec16b52c3868a0ce40c88232a3d7093c129808b23d54b061a891cca57f018485852bd8a5e058295dc4db0e0d4ae60c8820e858b00f411681a485870b1419882c2838f071c0b5526f8a72128c93784e088af012422b52b780b2033c0a08124a56b0a1c2b45115a22a06aa38dc5930e351d7e02a875e8e3700c438d52b38062164c83f50a1802a428238dc3ad0e3641fa3afc5bd0ebd4ac630e80a30c3d4abe2c383aca55b17c432f863ca5570fd4953503ba0761b5a954d0310dad4a9e21e9056a54700f495152998b2a4a62952c11702994a8e2d0822d034145fe2c181db0bad01a6034917ea543438c275529f8482290a94ec651128d468e0188593253a468a536c59f0072100c536529d8e360eb294dc2231e254a6633485e6a52f08c40b25295983e421a873c59f21cd4a4e02a87aaa32707848c950518b924142873c43d21cd4a4602583cca51f0e741cf840ea51b0b4435a528b833608c2536c43d07791eee15c8a6c8eab1eec3aa83aca5131c5c39552878b8a070a8b0c1e122c205e2309c6130c2e1602942c3a3073e13a2941c59f0b3a1332940c18102fe093293fc52d0126022c28a833d02c149f608d8121004149ee25284cea4f30e741d0844c9fbb146c916460b8a6e484c834854a8c03182c3008fdca4ef0dec2a1812302d549d6209840b0b8640f2939c37b021e))) (q (q (ReplayFast.packedGroup 6 0x6f60ce8c6d037a06fc0f282cd17ca4c840fb86eb0d5237f478380b7257e39d20f2cc6d037a2d6c86b835f033a0cfc0f2819105520d04806803b046606fc63681bd16b62474490861501ce026c010806100b6083c61890df015618cc73841e598da06f499041bf98da06f45ad82c3037e0974547830d0dd62f943548f071d7a4bdc1218c391e021a2c81386791e0906fe63681bd033a0dec5f286eb056d06f61bb819d833a15bc6368de7037e084c0de830f061a06e45058e73151e1bac99f9000837b06742b78c6d1bce247449081bf042606f42e58dfb04fa18ea0decde718da06fc109825317ca0dbc0ce891d1242444c62190b125720c9a0cecde718da15bc48e8921037e06f413c81bb0362400474c8a8f0dd606742cb81e4837b379c636856f123a24840df821317ca0afc858827d2666094c0de85c505e2248448e92b885e32a3c48e89210426282c739806d05e24e2c70d936903c238049a542bf9bce31b45f2836f0ade069c48e8921037e084c1618c432226094c31486a90dba1fa43f58fe90e724ae49b78a0b065a0bd415f51139bce06fc6368c310c5611fc889456f837e084c816916318da379c48e892104fa37ec6188c4308fe248448e902d04fa084c12686290c76444c2e3856f06de4d2c5f2827b02320b828b1cc6d1bce248448e81bf205a09f46218213049a30c423f86292056444c1b78be504f20b642e38e98a22730c429e80a9123a24841af91cf082e30a499c80f501ce4d2a727c62b1e0137ee36791129bcf379c6fd817f037e084c1af93991c9e15cc2e5928b23d6458c1184e4f9bce06fc109937506160c5c6fd817f264e0714999801500b609f424e8e4f23aa37d405b8e6ca517039c9b492118a0e4bba889c5f1260d39ce1af938d1ce542c6109835f0322484411950778d4e3032700c19b1c013a6680086cd0d9e16022b7c56f0aca0d7c9584e2b87c238aa6fdcfe31bf539ce945807c9bf7379c18c81bf04260934057902d06be0e3c37382130cbe199c8b59307271a41da6f3d021037d0a6613c82d6837f31b49c38299037e379c1868be50d521bac7838e732161379e99081bf862e0c2c0df429998da0a645ad825d18da0a645478dfb1bce39ce6369387061a2f9468e85430d52157c7834de798da0a645478dfb053231b49c3830d17ca2474490835f0d5234bc783855f2732379c2a1834b02d6085493e4dfb85321baa6f3c34504f64d3a243c48708650a669c3830b062e0c6414c8d1d0a86157c6fd91131d3209745a589d9170a01b40828de69bf7016402f8e7314ce2d2c4ec8b8500da1aac6fd4e7384ba2a0c5598aa70d5602ac7394e99935e2a0c55986ab020a3a6268ec16b00be05b214cd387062e0c2c9c7835f071e0c6414c93932732347480d834b2152039c0ad844527320d7c9c9938f272e299c4ec806d1bed347668a8ca71a3a074c533539986be03d404f815aa72f085493e825d15062acc9cac6ab0abe3bca9c9c07d271a00d40ad53918fae3f9c8dd4d1d9a2a329c37382430192349c3338d1c85334e1c185835f06320d1413d829904624e44222c44502cd4e46092854326bd4e3e45b825d10914e36019807ca71732b40f58cb88b2f0d7c2cb53898d2a0aaa9c3c35f07124e163758ef4a6fb00cc03f536fa39a490c61c8c2925e714b49794597833a165c15541e59ade36f40f28d449d47170435a41e380ae11120ebd36f03c6075c751536f9bde07346f6536586e247e299fc06d1985321e3198c86a227059c02b9112a6530d7c0cd80f5055141060378c1c9d37016409242b78d522f947668ebd1e0e0bd415b855f1416044474d499985ea282a161cc6d188a4cfc18b8abb05860dd49b242c3a6de084c6368c45267e0c6418b830b182a2aec51f82e3133a26641af826f193609f4127904119120dbc354853d034e43ec99486df0fd61ce4161937d057e03fc64b82750a860d2c28884f0a6df31b4622933f062e4dba958c19b04664ac4118533fa67e31b4622902126df2aec9b2c25d17191c363be870ca6c7002409253558376093a31bc377071109f697686370c7209f497441bf837e492c032816684fb1b3413e534fa01a026c9b1533f98da3114969c3771fc54846976861525a531b61bf934f18da09c464d5209823e4822636cc6d04260d441af836b267e0b8c1c287410e863f9c7f4921103220c3411993750bf24d92908d33f18da01dc193921120014cfe1b58c6d06a24d3c03b9355267e1f8c37f838504e20c1c51e533f8322084c1af936f01f24cfa9aad34f0dda01dc9aa53838a764832648d2c119214dd61af9339014a0a84118534f86be31b4109934f133226749769375032208cc30a837d25a53ffe1be8ffea5db18649765375a6ea4d3e636821306be4d3c0c882330bf24034052938106a201dc9ac836b070a1d043a18fe71fd24d9636b84f30a461b7c3548bf8a69f01dc136935306d60d449b28384a67f08c411980a50bf24cfc36b532b813e08c2636cc6d04be2e3297ac0ff02d531b61b5835100ee31b43f186ff04be4d3c1c24c6d86d64c441a8807718da4d641c287411fce097c5a591b7258213cc5c080f925e9463e037813e98db0c341af819104f20aa407c918f0d061b5436985230a4217e463680a526554bd636b86d50bf21a0c97a53658e863fa497b9364a7030de4109835f0322) (ReplayFast.packedGroup 6 0x2fc44cb414d821e053227cc3510dad0886868863900ee2f949d48ba904ee0dbc62283550d1a37f436a907909e613e48db873d0fd21ccc1498523044237ec6144dfd8fae3f9c8dc8c309bf72fc457d44a98952145233ec5cd0cf918e688590d11eb637f4622831505c618e42f182031ce6390231cc1b1186214f403b8ba90d1a0d541bc891d1242473c19891c50bf241e43eb87dd0fbe3f9c81a87350df61c24149920b024637ec05492f10c5218e436d93c10d4230a417082810c254bc60d88185041201ac80c867515f611bc11180cca38b06c48e78331186214f4346835506f219c433b86290c7247142488c290a464d9c3a58afb0fba0d8c975873525e147168e286a10d4e30f40918dfb056613b28e2c6c7238a1b6a8e7cc310a7a1a341aa8379239e17e483c87d70fba3f9c37d86e10dbe482c31486a102464496892824ea39f14f433886770c5211bc37087e90fd61fb47f486fb0dfa1b5490584f71bf602a42354f5b9bfa01dc5d48c450d1a06c476693b5021e49949c78f049bfb3d6c5ad8371188a0c548e785e3040639cc6fe51cf80ee2ea43468355239e2d6a9f4c6a71f913d6e03b8ba9188a1a348588f5b208e15a47824f5b97524ed47ad51cf986202ac319853d1ff21fa47f486d30daa17e427b867708de473a9f3c0df20090cd6108835306694f9630d92faa7c718cc9e053e186c60d5492191e1185230e40779338a7bf2b942f890c2a21743449ee8c45188630c4315847f17e230a47d6c49d0c063eb47d5cfab2056442a9eed39d21a30d748684997893a265c77553d383620c54962452b832a08d2229c52b08aa4f4c22953db846217c49ecc5a10c394f5e35586c6a7ab005c00880b0a7a70ec424f4c938d22324a9d4d3d327522ea29e9c2fb05d22f9280cc1b106f240b2340c36b203112b62568680a7a349b42af53cf86fa15d42bd863b26854f36349852101be47da9e5c53b0a7a32029e4c6290db547c637391f0a78f0d349dd521986e64862997c53b265d482e9058c3ca78b0d5492153c382fa05fc10353c1882e11cc2354c878326028c11a4b8b990e2e2c3158b78990f18b4643501f86ee407a9dfc105270d0b6e13f82daa77b0d6c1c753bb86d64e829dcc741276f3f9c8fc53b585f60c0450553b386ea48629d8c629049d4ebe1b9831107154eb62e18580a7570ce416d53a985de2e629d3c37b1bf532568fc8c94a74b1ce43c853a185f60e129cdc27f25ad0876124821ca71f19e434b85e10b4a081a878c10f21e14e1e1b786af058246ea9b7c6290f2d4d8e119803d26b3166c0d152f1830a0a4a958c367070948262b28696a2bf01148af520580ae02c28b6c009002201f283bc03d22d941061d1839d09993d96354907698ef0dac7f64c659eca4d8c05348839242099c441499798ca265c63b4f65801e0014053419d8abe3d9203bc19d00ee2cac8208267188941069c38077a412481403b819d26b1165e2488eea80ef01dc95883572412099c97b904080ef48242cb837d24da01dc61e855f17ca1bac3578f06a5634824902819d26b248240ce920505c64e6a913c37d275148269048357240a0c5c18582e304c62a0c97b92b0a413481418582e3033a2bac58c91b90d521fac37d922b25ee2c7a902d20527424e9a902d20904ce165c90282792412489c9d093a4a413067443f88830b2e481413c922727424e3c96b87f102324d2c9785205a742165c0ce936f24124bdc9d5874d0a86099c90253aba742099c9d2cc3126ce248448e895b185126664cc93a4a41348249cd536fa742067403b8afb186245649b7519b86c2466a9d4d393015e01640b353a7988a06749bb5387833a4e8418b9386a6b30c349c7519b81da466c9234999a6b226629d2d35917c94e8e1ac90a2a7430d848518596a73f1a9c72644e389ea138a20ec219013a10729ced30915f609ac621539b95f62bac58c8351272f0dac29e83851fb646da9c7d335269f4d3c57d503f894a0ec481f53879656098c55d5227823e489a978d2f100414dd6618936fa6ce30a29a9c59d0c3d4d3e1318a8ea0832f945059041187148169028be4a68706040bf824ea67f187c22a53378b42187a997c6af0dc54c86252852b0762133298ec11f023200826f3cde7262301941264b298d9a4c7255ccb2914a609ac55c4b2984c609bc5944de784a609342e581c48b2f06742cb8de6a0b314ac82c52f9800a02c210ec09104394afe1bb935ea563458c55645978b2e0c5c8584f718a5e0d847b84ecb8d523b2a6f3c19d1bce42c2945c78b09bd1fc61b080f50fe148269a18afa92b74bdc1b0852f22b21e4c2b3933725dd255e4ab895b004148165058c39187a475629d86af2376128c082921aa0831aa4820519ba226466c15451638d524812889c2a90b4a0ab286fc37b2411435e13c92f8a1634cbc800d00116b5410617a9204a01b081c107805b2095400612f8fe184b22bea75ec30900da04fa74cc05700f939ce8208a0a9c0314ac2264dfb8a86048c0b74de786ee3f82636c377202518562888507099d165e2cb825904ba294a2cbca6704c62b2a2b7c0ff02750cb62ec8672860714f48e741bd860606f454742f18226489a161d353151e0c2450542bfa6224c8215bc35f03364caa13ec5730af218ea0f2c377071906f6179830913f506760ce837d037906fe285809b0129)) (q (ReplayFast.packedGroup 6 0x50ea3d4c6cf0f52351c6ae85b3221e41cc6b4864721391ea61cf86cf0a261b34286850702fa1ea433e85810b9246743618d80a33b443c3618dc6a22f36fc8878d7a8f5316842d287a90b661b146ab47a98f5235863628dc08c7b1b3ca1b943f255a18f411e8d61222e3524a1e90730b8e08ea88bcd890d9a467c392875d0eaa13648ce86c3222e36028ced0730d86191c8058db09ac34ab43678d5f1aba161c839917b0c8e195c8158d611ade359c37387310c3918f6956863d1aba467483952ad8b6216cc6a5463d8d9e1ea4a1c85c70c7a191c8398d7b255a360aa1fc6cf0d9a05f41ce85a70b02171ca1d543d8d863562a1dcd6328731b0c6d854379b1236ac2d88651221e175c2c18d77286b353c8aa94339b5229b46cb475f84861d7aa18cd4f212a33baa17c5870b0a35faa16c3bf091e17da0a9c5bd0396054c60fcc1f256545be8b792b2a857075402a9114a5134a241395429844a41fa731ce6507c2398a026c04d03aa090488a517380b600dc8b954278906180c81d54258b7e172c104542387be10942c583cb00020eb288ac5b32229505e1b5851d282d508628c92d4a83f0d5c302903aa83b0bbc958541b8a820ddc0b55077854641da87cc059006a43e2a0cd4191f253e8e7d18f92a83339041f18f7e8e3f015412190870e3e09ca7d1cf7f07be3e8a84dc05700fd3b360628ecc8eab16f484d4705885600ac3aa8704a6bb4d7490e52c78a6e4b1a7adc3771eb54a0e29481628be74a0c30e86cf0be54efe13b93bea82f0d4496a92c90f361e947f486ff26f61b041c254158f9e4dea211c68b0a46128c29992350f321e6c3be8fe9096e1b54368832f08461e32a09c35b229d4f2e1c284370a9d4e861a693a0a45347843499228a4c70dc496450f1862643c2908c52d24c51f4e0ea87d2a39f0c548e751fb8a6e4f2a072c0e523f53fe61b88ff8895b149496f4283850612b28f5d34323d51f9629d87e4a3870dbc8e1503b8a3a40ea8f6c36b23d90a761509211053950461b78b3ea7e30e7c0bf93f0a81f389c1f58e3aa7370d5c36a536d86a24db28b4c0e322d139b62e8858085ab0b542734ddba736376c0648e6ca81b4fdc9fcce2727f238ea1ecc56507b14d769ae87eea58f4b1c2a6540b8a6e4872a04c33f066e0aaaa03c0170012029a704c1cb03be38229fec17d27f94c360bb930c8fe705cc3f9540586d641aa9c5c3f1227120de1f78f6e83d34e2c0f481ed1ac920ae41b825f1055500e1d1857d0ae61ad42735401a6b6057a9ffc3a30afa15cc35a84f0a7ef4fdc7bb83e31f114ff60c08232a7f74fdc71393f987c238b29fbc3e907de3da29fac51b0a3230929f9c51b0a322db28b4c4ab22d14fc62e88612a7c3334c05e8cb687774f841dd50cd862e1baa163c36f219a0b1a9f7cdd70186385a4a9c51b0a32254a9f6c82727d7099c41a52c98a6e4b229f1c60b14f94f861b080f5007e056a6eacdd5238b032c8e24f0986c219ec15682ab02fa4d6a705cf091c16072c7014f0983be074c78453dd8a5e11329dac89b04b221829d4c26704be214a9cec56d0af618928b4c27b22d14e6e05b80bb1be903ee07980fb00f92a1e543826d04ba2d42543ca5d04be2a1a9a4c03b26914e3e7c08f9907d238ca982c2e3070942f60a381452179395e02e8037010126a601b9372853b0a7498241e78a66152a0edc9a905de26aa0e8ce5703b607440f38e0a83b7380c0ed8f089caf3c5471d81cf1e5937566ea8e57017a37d26eac0c301923752158c34506760ac214cc11109d1017e02f806105314d4612c8b58a65f4cbc9a853898a3a146c615534186c2406c9a0834aa6bb1ddc2a65351a6a2097412c8a48a6a32b041318a5aa69b05f40c1857f0ada4e22807d2c106a2403a8cfc1d5233d4ce628e851b0a3231ba33cc2ad0cf2444c9ae532f84ce097c1368a42a65701bc24483f2936b097c13389b4a62714cc26f400f801e4c4a986c173100d1a6e2be856b0d35138e271874aa61309dc19a52f98d32067c0ad42c986960b241264c938b4a1a5a55ccab919262f6255cc68d157147d629691f4a5e314b40b0428586220c5c142419383264caa96cc09f01d6056a8e2c0c50182376286cc00725f13eb60a2816a9c9b00dc03e4c9b850a0d2a64ac2e91ec5324629e80ab27c5310e0628e4c8e771aa45414221a1a2088496c8c9a88ff1fa42518706844343441108c4304e2088464890d1188630c429e847f192a1cec9ce4c95844243446218c3108fe18ac9ee8c9517e23eb2648c22121a2310c1388c90992b434411093dd17e24712648d0d121b1310e621817106d628f49a6837d24da32543f48fe92612411c64852d984e23112885d27322164f4a6d1c69301ba47da39dc37d24da30f4618891d12422fc482392b91852127461c8ba90a46105c6d184a30e764f82905d1530e291cf629780eb0e79473e084939aa217060c88551c5985205c450f510b867209fc3c9934aa0f3045402b814e9eb7150c9a84e7386c64ce231ccbf11779088631c82209bfb478463e4dfb8a5a0d8c04f92d897af0dbc9974bcd8a86432a55cc68b179908861108ab89717004407e4295869a0a52110c2211bf609c41b1836b00ee2f5c64d834d27761a343a087431fce3fa43a586d309e6148c2fc86e1261a405c5c54dfba61208824cbc04104611cf6050815c8c73) (ReplayFast.packedGroup 6 0x41cc88790e90c8e36ac6c490511b5110662c383ef21c108fe3668d0d047e4aac6c4423f847e0f741fa90e91b1908fe2d38349067a141c28883bf0f42134411b90c0811302241f8865b0bad022636785130a1a141c6c28d9f0cfa424a001c0491ba6072400183ef07d20222080d095210e04020d6cd910d7e364a080cd9d1b0a44746764089a10e5102001c3cf0d9a343400180c51a51000e1e78dd319de01248bf87b305be02f43d787510f5a50bc22b823f0392421c84a85b3035a0ad41b6817b05c61afc86a8395004e4abc870858f23221a1c06286f10832000c3f786dc80071c44044813b0202000a8bfd42f039216cc2eb826108ad43563668d81204e35f2862c6cd1a1933be02481c9210e33bc86280c91b3943166778dd3233a0f3c36685c7017a435486290e90d7e45148bf82c51926336a8bfc6cd192637028a2c5a70d9e0a8c0c88dc119b6112431250c59ba607241e785b3009206b4677919d0b8e431486a87ad0eae1ec286ac0c91b4143168ce85c70b921b346c986bf1b2234361518c9299df072402490871ba642548ce8457047a02f46d585c90b8e33bc6758d93199e431404593151a1933be8ce81c91ba6012484390d50f5a36ac2e38199212a36c49f08cef218a022c8c08d0ea1ab07240249087233a374c1e781ff21aa171c6d550d5a1d20124843919d228a172486a5145a33a174c9558dbea1d3195c8bf50d5a33a115c11e85d30c82191c333866122fe370a860c2a1218140766a886cf06920d0c1268cf10c8a4074867c5c91b15429636783490686172488e824d0c89374e1e781ff033232e4500c0c51a451f662d380bd19aa433c0648d988bbb1b3435986b509b20ad483743cf879e066410643cf879e176c2ee47018fb227cc1778a008bbb45146d943cf82fa166c9d683cf0bba066436786cd233a16046c48343068e429401383e321aa0b64380834706860b640e48dd321d2178c89dc6a911dd43a68a28d5a9ba70ae43afc6a720dd1c060e48349068635642de87010bc609f41278dc704861d7c31588bc8e03179447782f50e02374c12186631b8d435685283e303921b3435986b509b20ad46a7906fa0de1d52852c1c90d9a35242de90a51b021acc35a84d9056a3a8c86d90d5252142966a485bd039243a4392875d00961a9c6c183cd228a0f9c3378d72879f510c2ee819902fa32e42cd93ad19620f3c8ce913b195d0f3e65585bd00aa07241a48343068e176c2e085bf05b233041278cbd214a0ae41218725169a50cc3ae84d90c560f3a89dc3a5275a32c465586cf0d9a1604a1e8cc11d4616f402a81c90d9a1acc89d86b4a87b32ac3678343068e1a8415c82d928a623bca2685e32879514e65883dd07be32cc2f2866f19854eb636786cd073e4eb2a28c6c51b59513e3668694826f04dc68254498d8a32fa6b2c5c7197917762ee8d5d233a510c6b285db1adf45146b745dd833208340cc8cad2892357c1f18d4703920d241a1817d0b36513c2ed85dd0b7e093c6b482430ebe2d9e3158b66a89f351c0e486cf06921b341a18581289e093c6b482430ebe228c31585e31179513e13e86631add51361a483430c52090c12786a91131512636786cd02fa0e7ca218d650b364eb2a21c1990baa0832a20cd891aee36ac2e4919ca87b18ec65e519187de4642a1bcda707d232daa19c6a7169123de35388f6a28b0cf41a1909d87121ba2751ccb71b120f8c6bb44e58d9a3a8a0ccc1f303fa06641ee84e5213a0f5c8a2519f9aee0fac6cb5145868e0d0c16b850d0a2213a42af509da13a07f4a1d4cff89d644a2272c1fd03320f7427287d528764272272c1f303fa066484e84e528751e8e3d183e507d635c23d1cd8507c235ca272c63d09ca467231ecd8907c235da272c5650b8e36241a48343049e0f7419e83e107ca353c6b18d971b5635dc1218a6d0f4250cc1c48d21046e334c1c1822715810f6e3d08236833308046d38199047714341a1816a833307240f981fd0c7a1ebc3a8823b0b5616cc0cc92ac84770724a1b86430d9a08ec1ed9095035a0ad43d18cff0b9a139435e4cff8eae07243219087035a0ad40d5823d0abe1b3c26c83cd233d1e8e15a81c9286e190c843875703fa1e8c6b68ce71ad251246af87b18d5e1d523d1c1c9286e190c8438757067a141c8528cf91b8e51246c9875509b24adc0af43db83e6353a0ccc1f3073e00dc36786cd0a0e14440be919d0b0235242d281991aae163c67f8141019e451211dc7a307b61ec411d519fa33e363a3d8c0551b1108ee0f981fd28821e8c00081c90c7a1ec439687af0ea21b3c1a483431a96013c672943d047a093c2e3919d1a924abc2109443070608ec13980c1043e431c664543da88614341a1943ca8970304664543d81824d7c66447a383e607f43d19441287a01543618d92a887346c02a8d14a883357c02a8d468f4707cc0fe944128861e8aa24c34303fa0e7c10086cf0d9a0cf4286850702fa172488e863b0b020ff42d086770712511e2ab86eaa887510ca22d43f1ad9510e15c8db0a88307cc0e494370c8651040d48d4ea88307cc367823d288235641218dc70b921912a20c1fd287f1b0c6b1543783e607240fe87ad0c7a42728cfc5c70c89467636786cd02fa0e742d38580a13b08046d347a9847a191231ec6cf0a261434283817d0c7a0e7c3d485a70cfa)))) (q (q (q (ReplayFast.packedGroup 6 0x20c0cc86cd0c8e0f342d885d7220e1ebc25784b50ea244fc53e43cd8c8e0ae42c585f9055a00bc04187250786066400186cf06921b3419e8d99084a2a5441e83ad081a1d3c3a980370f72068410f90ef1b6e425c11b901d22ea354215cc2ad01061c940cc86cf0d9a0ae46cd85a10c3a191c1e68d990b622a5e88384af096a29f634a8d9e85731a1c15680dd0c2a020c1e1819900060ae42ea8409152e12d46d642b9855a037430a80830e4a066400182b914fa12d454b88431b521a7e00186cf0d9a05f495185a119aa16042ec861c8573000c2138a9f096a370434f91431b710ab600185070a220ab48cb84cd05712a6e2d8865520e529f60018dc12546336a539c05702dd1e3e54b868b15350ae615c86c48eab2a943458a9e8d8b020c6cb43cd8cd2369215cc003055a020c39286cf0572109421383cd0b3636a4951861d08b719a466f4459819232821e6c427084a000c8cb83cd08b2000c8cb92a31ace35846da44599996336c3628cd4879b000c8cb80830786066441582a10b4237041e68b8a85730ab40418725078606640018a95153e0ae48c583cd99de103215cc0830e4a000c552868b055a000c0418725154a14840cc91970d9e327c15c8db90b620f346e092a30b42187466d864722450f362c385b10caa175c3d787ad0ea21d5c89f94230002116c22c83cd09461e3c802469f9b8a117454e42b99ad6000c41e86cf0d9a0d0c1a3817d0b3616042e285c105b2355c6e682b914f90ab604187250006340c3088615055a2a7c0018aa5218a422a308c003084a109c68392a319890ab604187251a06184436686950106340c001833d068e0ab40d18037007a329405f8cc48c23000c19e8507068e14442d085a52226341c68484d5084a2a7c552869314e5020e0418c9d0d3e1b146b1438b88c61e320d7c6cd0b9e4a32041c61107160f0c0cc80030d9a14342888da71aee36c42d890c51b5a020c0d78d051056159435990b50d6906be1e186cd0a2214343e88d4f00aa163c3a786430eae427c3aa84d92016157c6d582b50c6606ba041d0c51b5a35dc6d381991ada34340418d051ade32da686c6cd0a1a144468687d11a9d35be0cc80030a0e14448cb82a1099a36b40f68b8b95362a5c3498a70810735dc0cc80030a0e144401b8391221213346d68d4f1a1a341404182a1028e2e2a686c6471a1935b63238d771b4e066400185070a22103c1c89109099a36b46a78cef1a0a343625a81d5220d33be01b8ced8542051c656d16d01f932766d686878b4a1a1a308c69f193a1afc3084c9da87e1a7a415c04123111a7e6d3838b8d3e166c0cc838b0d0e35dc6d6882b1a0a462c3608d62905716e4025858f0e9e1d5c35383cc871714442cd869f0786000c36783490d9a0cf4286834302fa36c42e086b50d661f442c085e7250a199433782d3049e0e2c6a781d310551a1e00186cd232e1a1a649c1d31ab52846319862d18a51c461218a5c8d3f32dc0018037080e26a404080590d3d1a1e30a869483330f740cc86870e22415c75147d98d9e19ac30e47258006144c283844f25461132389ccb707ce365a388cbf10d0e0664001915d1d451c0e8488cb307d236120fac7a303e91a1e1a1868700ae143436ec05902dd1a7e1a1850d02dd1a1e01b83dd0006020233ecd8b03eb35e41ef8d9883330f740cc81f48ba7090c53441998332065c2e98d79032e1f622e9c1991aee174c35f943f0c2343146d645d38a1a0e7c0be85070d9e144c2d385858cfa36c227fc6c30d7e35748628d7e896317bc3248610854f1afc65f419983320fbc1ee81f5996e000c72b41999b4e065e0be859b2759000e0018197054e0662001c199000607c40fa817d045a169450080c51a521b1468b4419a8a2358a153c0c51a3508fe50b8a110c1a26f2116c6cf0d9a0e7c7364199832e000c0f881f503321b3c366817d197232b4658839f0ba216042d2944883ff172c367845f0c8a092c6514197833232dc0cb800303ea369a0cbc003032e46742e794390006065c8ce85cf03e251120cbc3e90b62000c0f881c903fe0a9c6ae8d6b047e065c0c88419045a41ca20cc0270f5e1d449578421017a02dc66583b319cd0a9e0ff8d771b5a012c0e486cd0b4a08fc153813723221c0c3a88695095e106211fc6cd192507fe00181f103fe1b146ae41ff8392000c0f881ff07d2012c0138419255e163c258823f0f5a1ecc16f919107d216c4025875707964a4429c84d9079e1b1464e8d6d09fe031434f871302750f3e366910c847f16c483986c5045b191c6b741ff87d216c4366874f0eae4a4435f86c509b244346b6408980824632001c003033232ac0628d148007066465b83cf218a374c00186430f5a02241f481c903fe43a405e85b30d9e50bc2eb8647047e1afc66d822d1b8108fe6e980030c861eb40e4808907d216cc2eb864700920f3c0ff87ab21d21c9405e875d0eaa136411f85850abe171c1869117058a33622c2c6cf1f7a3374116c22d266d08fe367863b0bba371a0ffcdd300061c9432187ad01120fa43ae875509b202f487485130a1a141c28881ff1b520b1496741ffa33a0f0c6e983cf03fe07241868191228a157c2c286bf0ba645ec7de90e71b41022600186430f5a374c2d983cf03921b3411f86871a1a169c1ce817d011216146d6423f847e1a1e2d98d7707de) (ReplayFast.packedGroup 6 0x1612034c069079a03ea2c2c1d522450f36343839f0d9e144c286850702fa36a46d685a10d7e161207dc0690106000c6da92a301f501a60348cb71b4e0f346bb4429a23a05b21e6c17d079a08b42d28003085237143f3848d8a1a0d0c0b6442982fa0f3411685a50a22141c2668083084a11bc392805d006e000c21484b51a0a33b4690833d068612346b1856187120e0c54444298006174454f903d085212360f58d628853000c286851120664a821e6c083084a19542fc846f0e4a066400183cd1a9e07542d985c90caa160c36785d70f5e1d4489f80010f5244521e6cd550ce607545514069810610a465784251972192c31485f908de1c94001834906860f343398b71154601a412781e900c6438c86282a7198110a6041864b0c5217e41cf846f0e4a0664001833d0a0e05f401b805d1b4e160c3398429084a1c14034845b19a501a6551862906920d0c129806916e2091402744298b0601743258629073e0d2419e83430a0e10a422d825319d201a40268d4888b7022c03e802101c2057a214c5f906920cf411b8ccd0852089c58943ad806e000c286834326e61b7404040839b2e000c1d6808307fb32dc1e7c0c51a410f3611e824300d232aa1d6c02b1b1106b6884839103590ab67f790a481070ff472b402b8d8a0ab4041872500061b3c366817d00560eb42cd85bf21421604006916703460f2c31d8349067a141c3318237017633ec3f38c9319863fec9c643cb8d9e197430e43c78d9e0d241a1863b0c82172c12643ad80560ab404183c300060eb405d8cf10fce35440e98cb9081226a21d6c02b01860ab41d680bb009e07b40f58ca319ce44241c88cf90d7e33da1d6c2ad01060f0c00187e7075a00f41e581ed078e32aa1e5c1d505590f1e02b86a2875b0754664404f99e20754672402b800600ac0278dbf2546030c66c404f8056013c029c0c91979013e02784250bf2014c01580830e4a19cc01b86470332000c36786cd02fa166c9ac83c908be33d402dc0570006141c2fe405380560f0c041804f0e4a1b3c366850d0a2205f40238dbf084a014c6db859b0cb225842c085c11b8e1a9c2738c7280a7013c01580830e4a011c6df842507860ab40cc85d50caa319c625845f081a33d402b80030a1a0d0c0f58d691f5a3932015c0830e4a013c1e1805308ba00ac0cc845b008e36d4327840918a5011e36793d88057020c392804f0786014c22e82ad0332000c36786cd0a0e14440be864700b64a8c2d086250cea03ec01592231276253c206842703d6332c415839109aa184466d84b512d500ae0278003254603ec15685730056109c0f581ed03aa332c6508cc90722173c66d86bf19b900ae027845d00064a8c04187250b4203ec2c382ad07860664624840d005600dc1d681a30ea2011a07dc0c319a900ae2d08003254600bc0158cc50d3e20ac0f58cca808f11742da819900060d0c3ac87790796123402385451c9a404c375405b81061c94027867300a711742da819900061b3c366817d0b36016c2c090a1129e109421383cd0c8e014c35681c3047a03ec1e384d90d4e0f3c7de40fb884a000c00681a303321b343ac875b0ea21f0431a856101f637048cb86952282184207dc42512f20664001858f0d161844870896b01f632ea356c3490686354c127824311550f36329897480b7166c22e86cf0b8a016c30e845b06920d0c12783cc88b710943258c66879b354c329824316f5016e2e2859b03321b3c1a486cd068605f432385d90792109421380531aa6093c1218b6080a7000c951845a809f020c39286cf00b635e42cd804f1af618743348d82809f016c6bc80831ae61b3c02786470c96429c6be404f810635cc3568d7d08ba1ab46be85b5009e016c6bc819900060f343e1875d213e0f2c6a480470096014c2e29327195e342c0878e4c8d5b013c001805b1af2166c0be86cd0d9e16fc2c0800d03461f9c6a490a1055a141c0e98caf0bfb3fec72643cd80b635e42cd80830e4a066400186cf0d9a05f41e483cd0b5616fc2e28d7d1a9217bc87243cd8d9e1b342c090a112f225d42fe8d830cc635f42da8635047a090c9438d488793319c624894f0bb21602027c05b1af2020c6b9819919d2117c02783cd0eb5013e02786cd07960f242d585b909b21acc6c043cd8d9e1f049728d7d0b7e18ec3318d8280b70ab400181eb03da07546ae8caf1a92016c87183cc8d47102404042ad81060ab430acd730bf7032c68c44ff809e117c85b43cd89fe360215cc7570c861ec486d42ad81061c941cb819900061b3c366817d055a00bc15c858b079a166c30a8425152a2a9441e883b075a16043a785ab0b7e17042ec8aa30c9617ec6e386a30de118561e6859b05720ab406e80830e4a0664001817d0d5a1854a2746ad81ba1b3c36685070a2213546cf878f096a1d5455888430c0616042ec8aae879b0ae4156802f01ba020c39281990006141c28883cd0b4a135435685b10ea6367c25a8ab1153e180c8834753a27e1e9c54d46ad9b3236e421284b5153d0f3615c858b055a00bc0418725072e066400186cf0d9a05f41e687531b321094552883d10760eb455185fb0b021d3c32585ab0c8636dc37890970b8e35446dd86ad21b51d4e1e682b901061c940018753084a195455147538b620ae4156808303321b3432b8a96879b0ae42c582ad005e)) (q (ReplayFast.packedGroup 6 0xf742b9856b27f6179471d443d873e0e74a0c4403873e0e742018e271c5a0f7c7194403873e0e7420183e707da3da2201c39f073a3dbc1f18f8087b70df40b6402b8a5200ac85740698a4e49e2015c069073a0f6c21e8493126a24ec9b3886b06c6100c1a4802b1a5e19b411944038a52100a21ec3db00d215e42b98947087a101449d863b1c9d10f61ed8069128e24ec213c5790ae6109a1edc5790ae6123c24a83db12c2253c2948403084f18ec3158d2687b7123c2bc856b092a18741ed839d0c1a180c44483630a52100c1a4802b0465100e1d083a30a8214521edcefd1a4a1012034c40300d20e7c68d83e107be100469140699dea100c202839f07b61004034440587420e8c2a985550a29100e1ce8ed088030f742b9856b073e100476b83f51dbd100677a840107c60f742b9856b0bd2179489781c90cde19a47728df51dc6080c10081fb0b163b047898eb30062015494a802288030f742b9856b073a3b5476783f58cde17921edc3df1db10f3602a82430f8a421a1e4c3dd0ae615ac2f243bfa63243ba1dcc3ef1c550ebe2b9857d0d650eb623e894e872301dc46f42df8a6a14cc4b742cd859a253c2418974859b11c423d89608573124498d42a7a14202c2151c2cd2235096e2c485d683df051474d41eb9c76078470141dd9d4e077c6fb41ad86ba46fa0ccc52925bd04de09b8df7016e39ba09bc0c50172378207dc3570c0a147436b40b386ba4b6a038c427234501a67768ee107ca3b62026c58903c245ea025c43d0b3a0ee426284c10cda17cc2a98496808f17c4861861c808b00c41d74023844a077483f4003808a365c0cc80690e6201a4001804d232e3414015915f0546358c8ce85ab0332415c201840107ea125465b8da71b12011c09b802303de012c6d480710b060b7c3d9943b0bae171c3248daa80d3000c015915d00d2000c02691971a0a00ac8af82a31ac646742d5819920ae100c20083f5196e369c6c48137004607bc025807105be1ecc24e86470bae160c6d4866d1b6501a61a4833d087e10f411b404d800600ac2d385070a22013441584d1077e50b42fb84910dce36ca026cd630056013420094511b4d0136001802b067a169c8ae8349254e0f6a022c0690056467405980fb0b9e020c015919d01f6173c2e385cd009a01140cc8d89286a36aa07dc069287602ce07d804d0056169c00185070a220e4405940fb80d217540268003005645742d3839d0d9e1b3427783bf0bee03ec84b865b22a206b412d8aa8835b00ac2d380fb0d9e0e7436690971b5600ac2d3804d09de07ac0d6425b9b5607ae22e8d88835b01a401585a7009a13bc2fb919d01f6173c367839d0d9a425c286851109ce196c001915d077e17548a88c8322be06b40dd8c050d5e36c20d6d30f16f6096c8d68c3281f700ac2fb83bf00d21754001915d06920d0c07d865b049e45440d68aa914d207a63198daa835b01a40cbc1d51a9d03ee01585f70b4e01342778069008a4674001915d0a1a14442e384e71b52353c6d8861b0cb607543538ab4810707540f58d4680d301340158069080a369a034c0450056000c8ae90571b4e17ac30d8da8809b0324026404f817e3352026c045000632ec95180c319410116237802b233a169c001817d0bf203240cb804519721954027804d1961013e65c8349068608b42e48cab0ce632f412781d50ba501360158199233a03240cb8045197219542c185ab0786013465580fb03aa171c2eb8cc105721eb2026c1970192011465c8655000600ac8ae85f906920cf411b846f233a169c1ce86cf0d9a425c2e78673197a330422e8aa903d241dc1534045832e000c015915d0bf20d2419e8237233a06641e680690b960f241e38647008a33ac6c58d4b0b060132022c069000600ac8ae85f906920cf411b83c9078e191c8ce85cb032e16ac0cc804508be33c402785830bae1eb43219430808b00ac8ce80690b8e172c001915d0bf20d2419e8237032e01141e480cb035a456c04141ad86860d24126834705c206b405d8ce519c20aec67c41ad968a097453f4069800600ac8ae85f906920cf411b819708de0d0c0348673075a0f2412981ad16f6097455443c9800600ac8af8045073a0d1c288817d07910f36001802b07f2395a1d6c02b075a0fe46c443c980ae022c03e905b223e4d2406d4197800600ac064919d0b5601140cc850d0686065c2df85c50cb203ec202808113521b720d6c45f08ba33d207dccb1197a32ac2f7845d048643ac84f40b390561342041cd171a561b0c69140698caa192c6db405b82ea505a015c02b0192020a015c08308de1c94015819900061b3c366817d00d2166c0cb8d71196200dc9ac80b301f6363421283cd1b1e0f2402d81ac879b1b3c36685bf0b0225843318d9481f700ac0cb808308de1c9402386691b2902ce0158069032e020c23787250c8e19640238d8c80d300ac0348cb1010600ac6b88d8b079a3634212803708de1c940cc8003067a141c0be80b3199e03ec6a581d50fa620f4675805708b506b62308cea81f700ac00180831ae2362c1e68d8d084a11bc392833d068603ec6af81eb0ac2346a07dc02b035902ce32a85870e0a02cc07d8d8f0fce33aa1e6c02b1ae2020c23787250332000c9518047199e191c83287510f5e02cc67580fb0fce363c88781eb035a357a07dcd4b255a) (ReplayFast.packedGroup 6 0x18ec0e880231f6607bc4a58979080e18ac1df83cd018a109c1e443cd997a10121dfcf0105d7031472341ef8af215ac175861d1f660744011802b03de24ec4a784070c060efc20280c51c890efe30180c5197507be29485410af215ac175861d1f6615cc31d83a10746156428a81ef00060d243158dbf04660802175cfb30ae607442b5848f0bc907ae03d85e683a30bac0e881ea85d70efc0e885790ad60e7c1ce840f0812123c30e82eb04e224344978603122615e42b9863b0c563f346df840485d7249c4ba89611346148c1ce83a326ce00ac4448171103e477c908925f00f614a41b188fd1306238c425815f05d609dc6d143c9880a3c021dfc1d103d60e7c1ce8495081107ae011856b073e0e842be83a3120e252c01581710a8220247f9940324be14a4477855f1282233434b85150d561a346e641d183a23fd40e88087004607ac1d4c5270e6242ba100c20112c2183444442018c06181443741eb83a207ac0f78389068610120f7c33d080907ae2bc856b0c3a008c1cf857d073a10244a3894b126a180c8578525127e1a543458fd30cb63f2a0e8c39f003e0054006839d03a2103c0f5807d0622506c0f7853f280507ae0a2941a83a3008c2b9856b002a00340f5831d06320c4c41c81a3038a15041bb8fad03a107ae0118573002a15f44048201075220e403681eb235a071447786b50d52384472141eb804620241d4883900da15ac00681a303d50ea62b5857d062e14a41ae815f0d2e116a100c015001a01fa0fdc35b203d062e1ba908e82a7504c82540518b1a50a2011c403073e0e742a981c900a2008c26081fb02a63c940c58fa30c8e3dbc26086630cd2120c7bc845d0bde0f320c5c051073a008c1e484c082a70e74028802309820f742b9856b0bca01441ef802302a63e6c1ce84c1073e19a47d1415380a2008c2018553073a13040fd83df1e5216f402a82010aaa072400a801b0316054c38a90ed1d01008e1d485530806008c1008f1900a20efc02a83a90aa6008c22081c9073a3dfc7df818b0e2a190c8438fc30cca09f21dfc3a90806154c01181fb1e610ea601183dd0ae615ac1fa418b844a4aca0a9c22502a5008e22080510aa60724201839d03160efc32384a11eee3a0c7da858b0962199c7db85b50bde119412292e5079a127c3df8f2d07521c5c0fb81f31eae008c78a44b19f7612861ce805107c2062c73f839d01723b421dfc55d00a20f7425083e10b35062e1df818b094315741ee858f1f750efe00a801b016201441f0818b073a0efc13e8f7a877f08f4220839d00a20f847bc85b1031600341ee8015080601fc2a981c90c9217bc1df8f2500aa06ac39187c10c6a0f144c8845f86fa49b21dfc39d1ef207dc0f981b11e7a3c3447e822511124bac1ad835f124e0b94471418b801a0f7400a840300fe1104028855303920e7400d864708be108424980b1047a0efc1f08f790b0612843388f7b098a07dc0f98f3d1e1a089425887bd0dee1cbc0c582fb04e513161be824f0676407c37544a18cce3dfa1dfc4410036005422f80b10c8e0efc3338fba877f0e747bb837d084200341ee8015080601fc2a981c90ad63edc1df9173205a45640d243bf9f6a162c78a84c5077e4aca24fcfb50bde07241e686351e5a1efc0f987b7098a43ba22fc3dd0aba15842028498879b16d41e6442b845210aa220c3dd0882110c22f44418b0a1104335866d1f7511061d084a108820e8c2d2851507ba150424f45a58af215ac19e8349000608c430f4585873e0e742c28e628b370e7424f84051efd161602883e1073a030476844a187ba117e22f84a10cda15867dd805107c20e747bf455d873e0e7431e8da6894315e42b5861c88bf15ac33587d9094101461ee839f0806154c0288f2703f63e241ce8f6907d63e0422f859a89431284202855c88bf0e7c1ce8f690806154c0288f2703f63e241f58f8103e63c3c2c9803103ee3d140e4800d0036117c8c981790046399410f85a688bf0e7c7c9839f08060e747b4855300a23c9c0f98f0f03f63e241ee83eb1f021c643dc85931b12199c33684051f1a3e2c112856080a30e7c1ce8f690aa6100c1ee8015001a161478785a50b7e3d141018f8907d63e0403f839f073a3da40e481451d3a01447c986670cda3e3422f8f8a8b7f16942c2855305c60e7c78781a7073a3da40e482070b7e0e0c76c45bf8c8e164c0188ed901963e04332866b1f1a3e2c12182252512008a2d2c39f073a3da41ee85730ad616947c083eb0bca3e222d3c0a708863e2a2c2c585073e0e747b48553080608047c483eb1f0216961ee859b873e36247c9858f880a127a2c2c39f073a3da42a9840304023e241f58f8103fa07241ee8015001a01fc2b5800d0b0a06941cf8d891f2610148ac84988b0b0e7c3238f451f123b641c1839d1ed2161c6c4821f1f26199c33684051f1a3e2c12182730e561edc2b0c4b1084212622aac39f073a1f6c7894553801a00548808402898b3c541128fb4885710ac43744c189823dbc1f08f9889830f941ef8f7689073e741ef8f7a88bf089460f908688b7007c006839d0746120c07e443da22212e2201c39d073e10f49fb83dd0ae615ac2f2839d073e10f420193f70cde506221ec40308b610f4337845e892f0f1448944838a5a1332230c9890d2223a222fc39f073a4fe222dc39d073e))) (q (q (ReplayFast.packedGroup 6 0x122449a46119e9e3cec1f08f4288c314dc23080270b4e11bc314861124ee102c31ac36b06de23b2308c53708c2009c2d3846f0b9f151c24bc6290f321e6c7f390350dc21b6c199836b121a246c48984172576119a230c46106b218d2230c629004e11bc230827d0cce18442d3906b06ca40da230c611004e169c23786290b9e118424b85370a9a1e647f387970aaa246a24bc629004e11bc30884968b9f184423780270a9e1e6c7f485cf121a232c28d874b125d1846308863b2619118623088068c770d7431ac27d0cce15e42b991bf0c89184613e86670c2215ac2be86971f8e4b8c202461188de009c2d38177119624bc29b85fda3d21d2a260c39d074603bc26045cf82ea11bc0138629092f169ca024461901a146c29b836b081707bc370440186de41aa0f9c5790ae61912013c461084209f432385790ae60e7c1d0839d0b9e14bc20093dd089e197c7ba8f871f4e102c2d885870bee3c4c95181c922ee009c71c81f30c8a3cac11e942a880309f41e684610af215cc33384910cc2191420081ad06fa15ac1cf800d02ee4c34432915924da069424b8f95044a3c42200c27d0cce15cc2bc8645035a09f433386290bfa1474835836b0802241a2fec401129517de2c3803103c245da230c3a1073a11bc9ee827d0bf2186c32f90d10bee163c28e84610dad17de13e865f21a21f5c7f386290a6e1b841b5839088c30d441ab8864880b101423042018402268c447860712cd17ce35488f68bdf000c119440b873e0e747ba8f8707c23e9a204c00306920cf411941eb873e0e7420585730ad60e7c1ce81eb081117b61d0839d08de113416645e5918a20cc0c3885e87eb122c1fa4497892e246a200c39d08023b5224bc497120d174e1f48e248b9f0e841ce86650cba4f722e2c76b0f3d170607c84d4886f10dc1c245bfa3a21e6a2d3c51d0a36259a2d2c0ab2781166e78f81cb1e6d163e23e8978896314bc803438d86160e321c8c47d12250a6623e8810829b12c4490858f25c625fc4ce868b072215741ae814d0ae615f48a788f90d6a1aa474980c501da39240a382988b1f26742c2897f0d1614840a6858f0fae1f747f3877f200a12ec4c684fb24ee46dc47c458f8962248440d8377133a16144bf868b0a4215742b98015001a15f43a588df235a3f8c47c86b5109201f4354806d1c9116162ae85618a5a41022aec56b0afa154e34b92f70d2912c62a984b111be0dfc1c8814d0ad615f40b892f7103603b437586951d29154e2a9899c8aab0e7c2a1811124ee4ffa2a9c4b111be4bdc2ae44b1850e0e442b5857d073a0e8c0b8881b096203bc2a944b192fe26743498521029a0bec96091f70fba09dc3bf88f9200a49dc4c644a18d2240121c8c4a107210f361d0839d0c360f32250c4b1133a12844908351029a007c00a800d00361a3417d8bf112ae148c3a591f70fc60cc497e44b1910612862bc85730ad615f4250858f0b364d142b0855506ba4b8c8a784b08aab21241ae8573002a003440d807d00da329c0e5825d1bde22dc2aa81c48ac315ac00685610b1e068c42480150b4a4b8c2c2881a8b4b237c4ce856b0afa25fc34e86931d59166e2c782631091163e2b084a111be26742b9856b0afa0c4435a86971e0623e22c2c07d00da37b2250c56111be0d741c4837309420ba447c4561a5ee46b4258c8f912fe26742b9856b0afa1a54258455d8d1625fa2aac21305451316373838e896b037489a414d829a206c25a80df098a25fa25ac015029a12d4006807d1036237c1c892d302e22482262c0dd0ad615f41ce83a30a5a135426280770d2d12d60a6881b01ba15ac2be839d074612d4099839100ee037c4bf85538a5a1a5c26a44b5896a21240a6881b01ba0e741d185530aa9127e1b5849e8aab053440d856b0afa237c1c8813502e24bdc490899d12fe1a5418b868b1c3d12d60a6881b01ba0e741d184b50aa70a1c06f897f0a5a135426ec56b0afa1a5a262c14d103603740b8815f06ba248225ac14d103601b446f92f70ad615f41ce897f1c4e12d434a8e3c898314b426a44b18d6a1a2c2f644a1850e15ac2be899d0d2e1a34764449f869a4ee49dd445d8dde088214cc99d0ad615f446f86970d1a0ba47b0414d81ba15ac2be839d029a128449083190d2e134c24f897e829b0e7c1d1829901ba15ac2be839d242205344bf869508b9128617180dd073a0e8c250921112fd12864ce839f07460a644c6856b0afa12bc34592c10d2a1f7437d845d2456043c7c784dd1d410a662a18298893f0c4c970845c89071a5c269445d91f215cc2be839d131a1ae43558fc51d2212d47be445b84f20c3c8f944058d16101222ac35126fd11069098900884f09e4185837305ad10061cf8edf08020f8477c44079b66401a202c68d11b1100e7788ec3051a3a9a1fac47d12e90f3629780a508a90f263cd8fe923c10efe242854c85d71b7c0f7d0690a8d074624a90ae805714a485785290056074433792de805707bc4d1802b12ea008c4a385790ae618ec0e8839f073a0efc20582eb091e18cc4b088bd26ce22241e4881f02e2249c1be941b204207e481643c98a520e7c1d18ffb208e238c4c191e10fae3f9c2a0829923be26448dd88fc877f07bc011894703a2101c7d942eb83de268c0158023128e15e42b9863b073e0e7420582eb018a0f320f7c5790ae6) (ReplayFast.packedGroup 6 0xac0a6801b079a169c29b80870a9a1e6c7f487991fce1d2c00d802b029a007c2b9921311ea23147fc889906ee084c7f19332810f006c015814d17e20eb200dc585010e00ac011814d0342006c0e3c56b0afa1a54404894b127e1a2c0b98ef080370ddc2c2835d010e071c00a800d0036124405393250e52140498b91bf0cde1aec94741f58dce43420d2c82f0d1a21420d0c40721a102d63538fc0810f021c2b9857d25c202d435981a4816b4b842b9857d016a1acc0f240b5a5c200342b58087034200ac05a92e303ea053214cd213040341a491a41f58be615cc2be86bd05be007c1cf8f591f823c5c7978f911b5e073441f88451066210c90984630a3211fa05ad2e10be615cc2be86bd03ea00342b5808703420c6405a82010d3610147e24201863212bc1cf8015073a006c0118f171e5e3e447be82010b26051c0228e3f0e9e073c8a942018ad615f41ce8482816b003487f915b1c7e02d474241f5a5c200342b580870342071c237802b029a15cc2be86b3034a07942f98eaf1d76072c41992170a9d0796189810f05b906961bb8573002a0714189810f08c9021e92781c7005615cc2b5800d003607940539247034a021c24e41e5a49e071c2b9856b001a45640d281e5010f0c7492680870cde40320f2c35d063a00ac37381e483d714742fe41c7853208040f5820105320ebc015814d03ea071c2b5800d073a0e8c297835d096248447fd815f034a49341538f13074217921d7c39f073a178c03d840c874315cc2be86b50ad61a7420290c8854f11f446a847d12d6037423e85190b1e48a42a184a312dd0a660fa82990fee16d4015814d07420e74447851d0a6e4f742fc854b0c161e6c42f8fe90e96420c42d86830d1609e418586b710f10a660fa83af005605341d0839d0a6e16d414c88250a3a0d5c9ee85f9054d16d6015817302990fd64088ff90ff50ebe0fa83a1073a0ebc297844e875f080413583af03ea0e841ce93dd038e12c41ee801f0ae60e7c00a857d0a861acc1bb855d21a22ed4334840d271a07dc0e48311263e17cc77f8edd22aa3ba21d7c1f5038e12c42a1802b029a0fd44c883af0d4e3ba2232d3ab229d0806011820085731be436b4201805605340fa83a1073a21ac4a5851d06ae4f742fc86d70fae1f847f387770056053428e8537236e23bc926880902e6152a0fac02b029a0ae431d82b90ae615ac0fa85e9073a08042328f73073e3e140fa82b90ae615f42bc8203062238dc35a83e322763ef22bcc35d0c6d11962bc856b0c4907d62bc856b08ca07d4310446584020ae400f839f073a3e147d48f731f4a0f840fa929c8403080415c802b029a15cc2b585a70bd2119444785370a8e1e643cd8fe71fd246dc3a5885f22f2216a232c02b029a0ae42b585730bd2169c23289670a6e151c3cc879b1fce3fa48db874b11e245e446844658ad60ae42b985e90c1a00ac0a685a70a6e151c3cc8fe724262404215c311247908060fa8200880f00ac37342b98572003400d80a71ba90ae615c83dd0af215ac312801f073e0e747b78f811f363e742c587050bda119473390c71d010ae601583ad029907d600f85790ad6189433941c78af215ac0fa86251b5200ac0a681c7085607d600f802b029a071c203802306860cf4283839d0742113415c893b129614742fc886b06ae1b5c3eb8fe71ff2228c1a4825308fa07d215cc2b90cd20e3a203c5070af215ac30f92790b9d071e0e3802b067a0d0c26241c7802a006c20380b106920cf428683430a0e007c2b98015001a093c1c481c70aba057c8cc904102861aea203c3490686007c129840708de008c327866d0b6a18d432a82b90bda1ab4343825911851ab643788550d47105c34fc3710c6602ac18146878c1a0964453465590d60964451464f873e007c011864f127633ec6ca84651b91193e00f84070af215ac15c86250b6a33ec6e48dc308ca17b2324c0031a71101e324802b0dce143428384068c930cf41a1866f071d18d600f83490686094c6df8cf308ca091445545b5873e36341cf80031a6e33ac00f8d8f06920d0c1298225048a2152153d2a90a8d07d61cf8d85003e36742da839d1ae6000c78985790ad6141c1d0844d0c3e191c210833d0ae615f400d82a7237e19a46cc81f50bed10ae006801b014e000c1ce85ed08fa3c4c6b9842b19a117be00182251e2517b64bc894f0c1a21d22e7c5790ad6189428385ed0402366a260c3490bdd09f61f283f11c4501a68129230803f007c0a685290982401c203801f029a14a419e816100060d2413e800d0036199c32f823300d2029a260c01f0a82053224bc5210946037c914446186f605aa0f9c1df039607847064027800608c200fc01f004e07cc230851b0c9e2432230c027003e07cc3148649261a14dca02906b0a9a243431a8799092e4e9c81a80a92782244a0f9c1f30aba13020f9c555004e254c00f86490a6e009c2e7401f804e007c32a827d0cbe07cc1ba8461001a006c1ae8bb5050a029c39481471ba919560d681f2803f15e42b9864504fa0ddc013801f001a006c1ae90d1176a197c14280a7264a1ca428085070a5a05b407e824905350a161bb856b003e00342be8409042608cc1a59307050a068a327c649004e18a429b836b0dc21fbc3bb92cb101a146c2a3464b86264082324c027075b12141d6463b890a)) (q (ReplayFast.packedGroup 6 0xd24289833d0a0e196c2fd83eb00a601c432f894503d20e76227929683d307a41e382a5801a00cc1a38511011642f403f41e980ae0f1a038c0710196349a038c6490b5a0fac32d86cf0a1a0d0c0f080710bee096c21087af0e2e4acc10f86250b3a0e742c380310e2e063c3a880450d22336a029cdb3035600bc2fd83eb0cb61b3c02980c903d2421465e41e9800632a40f080310b0e1b3c2d6910f0bee1ebc21087510e2e0114959818f043e18942ce8691197d014e001820900a60324655405387d6196c1a4834303aa2a6432f824f14ba090c029402f8c2a141c289844d0356000c0f4802f0b520a946cb800d0746195c00186cf0d9a10941f58c4b073e24c43398d410b02171c35f8d42874700340018349067a08cc36786cd1a76366411284250cb22c04589886d07be19cc8678580854b00342838513089a000c1a4833d04661b3c36685ab0b020a9469d8d99044a109443642a582fe16cc8cf8d4d084a24c2017c1ab03d2141c289844d00060d2419e8233054a00bc2d785b3233e0e842128b01044a350c0d78d30874336840d78d4c854b000c1a4833d046606ac28683431a76366411284250cb22c0458983df0ce610a46c5402f8a0e144c226800306920cf4119919f0cae162c001839f1e26109458082630006175c8bb87af005e1d4467e83ab054a12bc2b4439f8cae162c018822522c107a60018d9b1a7a36d432d80310b2607841f581e9073e41cc3d787510e2e01140c784af25690e7e2d785b31f7a06bc6a941e9801a36d400186cf0d9a16a46e081e90b5616cc2c0817f1aa507a60018d3d0b2600c483987af0ea21c5c0228691031d06ae2868343035607e40b541df844e331a0d5cdb30d9e0d241a181ab03d2077c1fd848c83d3170c88e866320f5077e2e1839f25320fdc3e483490686093c001833d046607a46d581df1b2e0fb465b41df8742192411281df0e22354a1d0ca4b03be19221cfc0030d9e0d2419e850d0686141c10183ad049e08cc6d583a100063c4c6a68d9b044a090c326839e8743000c32980c9195632a465d8243044a0e7e56688530bc24eb20f4cd73019232ba0efc1cb03be32aa0d5cdb30d9e0e8c6d9839f03560e84101850d069236ac1a1824f0a22139c17181e90dd20ebc1df91a9062e0c741de43bf877e18cc3158b86877f2ddc3168c82877b0f141de82431a9d0ef64e98b45277e2cd21d7ca1116ce2d820f4c00d0d9e1b3433785db0bc21c4c2c0893703d2227a1d0c5110a1a139c0018349067a0d0c2f586630cd2093c1198d4f07420ebc1de824314ba29841e28a64877b000c69f82251b7d0ebe00183ae8743000c1d083af839634e21d0ca4d14960f1452841ab873e000c1a4833d068634dc6a58d930b760e840018d370d9e0d2419e850d0a0e07241018cb1004a01241d68d8d0b1a089483f87150c8606ac843823d1b1e198c31f43ad8b2a19a4373861f0c3a08c422185568747198c85343a18bd6198c33481cb049e363c1198d8d04860894521439f89ca0b4c11d439da2ae05b20a0c03500b2050403f439188fa3f521c5c163099e134401f85a308720ef216fc34506760aa2166ce151c360f9470b4285850a26ac17d89a6850b0c041838a6e83cb07946fc81d31d6d07960f681d51bdd0536076920e805712242a7400d8b0a003200fc37b021e0c3c8c1400d803e00ac2aa800d029a007c2b9856b0afa1acc37586951e0e3c142f9845b08090536015814c83431a9c8f6414d829a05dc0d041c78efe1da20d0c00d003e0e741d1802b029a48440d089170aaa246c48981c58d4e070e29d84a30a32151c3cc8fe70f061b7c36d84df06660e2a00fc01f005605320a9c68b0a421f9200fc55d001a007c0e1892f0a3a4b543cd8fe90e96232c2a286eb02a64d1c48b4153873a0e8c29685c0803f070ca0b81c5003e50844c4401f8f323f9c00f844104ce097c136888f02a6230a0e2c1c3282e2094183858f0a9e4bdc1b5801f0f321e947f386ff24260e14133825f04da0d3442d8893118a406441741c3801a4c320d0c00d0721054e80c885080370d3417c8384802b140498b400d80360054006802b02a606843738fc88037006c015814d038605cc5f8802b029a003440f801f1022127437383928387003400d802b029a2fc416681a5893a1b9c77541538d424b840f285f2802b006c1ad801f0ae600541ba821324a6192c9994015803615cc00a8152834315cc2be92e10d65008e1ba902c801b006c1ad85730ad60054006857d004606940e186b520960ddc970901f202617cc26e81a30342411c20241c38046504c00d41a58046006c1ad801f0ae600541ba902d034a453c0e241a58036008c1ad92528343006c323821f06fe007c1cf8f971fa23cd478e81cb0e3d021e29b83be804700ac0a680870a6e008c00a800d0342006c1ad837307120c4403e91ad0ad6068c1e685a70a9a1e6c7f481dd10a21d2c4174023802a00340d0801b06b60dcc1c4831100fa46b426e93bd0056053493b83cd05be169c01180870a8e1e643ce8fe70df60694336828502e60fd20d2c00d0ad6068c171801b06b615cc1cf8015073a103478985d50cd21b2c14281a503863822011c14d004615840e341a18056053400d83cd0b4e0684412890102e6182a0d0c02b029a021c29b801b079a169c0d0817310020a9e0f792128343) (ReplayFast.packedGroup 6 0xbeca0a4347811600ec00642b982da0cdc0b042ad80c60f52152c5190a950a7e1a891cd1ffa1152148c4a30a661382006c00d1fd502ce00680b2851f00347ad428d801a500212dc00d1e1108ee006867a84730034885422d801a4d02114c00d26b50886006931c8417003488f41ff801a256a0f6c00d239107a6006934a83c300348a441df801a4ae20ecc00d25b506d600691ea835f003490141ab801a488a0bcc00d25d102fe006927c810700343094081801a4112038c00d2151016600685808043003401040538b66096a027c6e70441012e45c82711135012628e85370571010e25180258a4248a2000c02500a6000402186cd0a1a14443e8943a80873fbc012c0530baa00046d980030106013c10580810092353c6b18025196e000c1a48513067a143428383470a220fbc69c8dad1aee168c021804b0f420aa46828da904724b3c14582291489009600185d5041632dc0018347067a1a0c155808307d234e46c4802500e2461402c87150faa190c0ec8d0e8103014c0008003009e36cc19e8343068e50ec20c80bf0102427205fc043055242e2040c003196e34e46a78d770b660e7c0648da90cda365a027cd210002000c02985d5040e08ec87c8343067a0e2404180bf009e0e0c6b1404f80060d1c19e82a90686141c2888a7b14de0b64040804e817f0cf4001834700020aa41a1838902f202fc537417985de358a05fc04f0d9a141c28886970ad2168c26740818ad242e426740719ac60a346d64059868e0d0c16c8d631a9e36c40e687ba80a736cc00080531b4d01561338abc80a70d0c19e83890a1a141c37486eb0cde155a027c003009e34cc6a0828f19f9013e846828d05223402026c595006319a430f4001835600040188d8b140232e42868343009a3eb402b80031a7602149be807f039207dc66a8007007235441118d790b7a01548b74031800206ac5008cb90062013667880b91a4500c628685110566173489484eb028a00c402c4001879e014c6d981ab0002013c156804d06920d0c127819700060cf46558209197a19441218a690cda08cc0f48a42809b143428883d7009a051467f404d80ba0cf4283804c80b30174826405380a636240d5823b286e18f402c81452205014e0278197000236cc286834300a601c405f80811a2a05ac02c814526fa512a05fc50d0686346c0b58059028a4df40608cce81031aa402781970ebd01c66558cb10d4e1aa48374053832e000c0298cab1952330465885890bba4a4c6b24053832e000c029808100e216242c385831a6a29b469e408180061b3428683431a6205ac02c814505a64df48138cc922723552038c0030a261434283851100e2449c2ee92930b8e34fa038c6cd0a1a0d0c038816b00b20514169937d204e333c89c8d8e80e314341a185dd252615d42e3816b02da01640a282a500fe3364003920b22e1014e00186cf0692144c19e850d0686141c6ac8d431b2601542c4816b0f5601640a28dc726fa01fc333902b046200e499f849a809f0ff4286834302d607dc0a28084809b4df40b04049996e0fc46cb40478f4619f2017c1e103963542000c0010a1a0d0c017805914e500be6d9802f000200e4023807f0a1a141c18e9446808f00e40404001805e014c0d58db3000601240ef804f00023c4c78d8d3b1a7a32a469b83f11612160c0f6917b149619cc3d682090eae13fc0388ce28003000c023870303c216245258209009a1ebc3d687170eae05e40008025196632c426590b703fe32f2026c1e1009a366c6c286570b62096a026c1e10cb6013412d86a5035e364a027c1df00a61b3c2cf829f0c3e189432f80bf1b32013c65c40bf801a02fc32380030d9a1c0c0f0886714962c0c30982090b5606d412d8ac30f5e18cc38b919319b102fe00180be83bf000c0ef829f045a02fe7898ca9017e331a116c22308b233420efc165019207a2038c6cf0b96092c3224049805e06ac6d980710092077c0f4c0031952089465d41df9b6606ac0178071009203240b2c5ef1b3501261e18003008e05947898cb303c20094024817882cb011c001805300e2032465481e10cb6059488e867314aa063e7f7820882cb011c0018053019232a40f08fef1946000c1a483430412093494f8caa8203000c08081df1a790406112822319ad012638a8643009235340bf822d0b460e72024c049020101c602980030d9e1b342cf829f0c3e189432f93f10412011c0388cb3017a3342038c3490686093c0b281d500e105960018cab1a6235549c58cc880e3000c0388165195202f4663416584461162038ca4b14860fc41218cbc808f011c6cc405380060d2419e8231053e1302023c0c91971011602e807e80630d241a1911d049e17443e3402f835600bc6cc80cb1a4500be0178db300061b3c0298f131ae600c42c981e1008e36742d6865100e2467c88785f70f5e10843a887170c4a01140c7859d095e31646cf407180063c4c0f08d730062087c0bc87170f5e467c88740479ae6000c78986cf0cbe01c465983ef008e087c0b293df26a6108411e8d9f230e1d3c321845703d1011e1f7865f00063c4c01886cf0e3605e42108715008e1874321823d0b3a115c1cecd9f03d31afc1d0407180e21b3c1a1864103d215b49408ae50c3a447410f84210f461c6a038c0030692144c19e85070739014e0178db30006))))) (q (q (q (q (ReplayFast.packedGroup 6 0xddc2b6800b0afe00642038507067a144c0188697032e05941c786e70002191c02683fd039a040411180a6839b00c4203856d0afe1a5c0cb833d071e05943738647009a0ff400085130a0e14449ce866d039a41c2111c491261507369ce84490999013600083dd0af605fc0be8d411aae088c1128cdb1b824e740268421089236e46bf85b30bed0596203833d071e065c018856d080e15ec37280010c3e0f7416b8403039a1cc44cf865902c90b5e2b6857f0d2e370413582d6839b15b42bf869702fa181416b82251a81065e018856d0afe101c34b857b111607340008dd107ba065c372861f110a3704301865910da1cc46cf419782fa00c42b6857f080e1a5c0e68d4102fe355c0e5882711163744000885710fe1b9c28e85370bc61d2c9e187d706223f9c8db885c80633f8c203833d071210941858197080e15fc2ba86b50ada179c0bf817d0062356c0e58d44806315ec2b6817f030205f43318031049e10a469f8d311a86090c3548894885305fc0e58d591aa61aa4112885c832f0c2c0cb4425885210942034429862e4f0a212c02f235a15d42bf86b510621aa40cb943b1b75065e17192f7084900be0bf817d032e00bc69d4425909e2104413883106ae458a202c17f02fa166a201c403133e181c4b144038c1a18144ae43ff844a3c7a1fec4410d1a1092189c1d51c090b660c0818306b60d2a16bc8e10d1a267a09cc1391c3204d46f24139827204cc74642ab867a057a145c541002600647f8816b06fa02c20ebc363014d073e07f9386835315ec2b68bf106c618749fe418d84ce09c4442407d86d601468f08ffd003500b60b88029805a00a40c1817f05b249dc88c402980fa00a4341802d02fa0dcca04805080fb00a4341802d02fa100a029ce6b01763aca014c0290ada15fc2a94029805a00a400581810026060c0be80191cb23b246948ead0832096c1bd834b02aa3a2c145805180fa215a016c053039200a42b6857f056a0c3418881a9031a1a5c93b837b02fa3ab40058019030234a40c1834b02aa3a2c01680a700a24ea49da405182fe3ae40be8ead084215ec2ba856d0302004c127903d1db6436c39087510e2e014477d84490886187c32e8ed31dce41d477b418d80a60c3418881cd00fa0c440c641a98ada15fc34b8e590352073642b868d111506a62b6857f0d2e396403e818d8d1a099c49541898ffa1a34410407d84ce231a029c02900fa0624413805304da21820c4c82703120ff40058019014e209c0bf801302fa075c91e938d10c2456417b885680fb098c03e923d27d506260bf817d1ca2394c0e68e5480fb098c9f580538ada05fc0058181002615fc0c1817d06e60d74189830b069601f46898d15194e1a5c0e78d29105a1a34427402980a600a404c809703120cdc12c92bd114906260298029031a06242838406831b025c7ec818984ce096444d405386f200a40bf818102fa113412793cf0cc2030c94d4029880a209c014830d0622215c4309277093e21ea014c37b031a214c0bf82ab1d6205f47528405104e15b40c182b505b20b5c01487150e2e190c3d790db1d7e1f5402982611109014e1ee86470bc6014c76240298052062483f82870b2242ec764418d82fa0aac752817f1d621014413857b0ada060c15a823d06f24b5c16c81a90e421c5c0c68ec70852187a0d4d0db03523afc2d980bd0faa3b141ff8df0885305fc0c093c30cba093a155c2e3085210e43fa82e3012e15b42bf818302fa113c180885706b20aa415584c902c1113e3fa830710c110e621c817d089b089c1118eaa887310e422680bd02fa088c6f6444d8af615b4005801300fe01f430f82e30bc64f0a220c8e50d22261221cc2e3085305fc0c192c4884b1a2c46b441986e6101e1ae901a880b098c04b81c902fe002c0c0801302fa3aa4136825d04de2184429888506f643c4127807d0cca37521fec17f02fa3a940e58eb087f7122c23e8a2a87ef094c9a181e88693000c1a484c10462197c0da43ef86fa42aa1d1c3ef18260e8c5f38177180a0fbc60983a317ce11f41338aed17e212743768eea87eb0df41d043ef87460fa6294854124b90f5e04b91d8875f1a443f243ada3c240c491a43a391f60efc60983af169a0eb41d18798877f0d7429491a5077e057a1d7c3d7075e303a1ebcc0506ba23ec87b80ad051e1e4c60b8bfb26ce2bb410983cd813e265c0ad43af86ba23ec1e683af182614a4a0d91a5068e057a1d7cc05075e0ef460443cd980a0ebc60492e718260ef623e81c4875f23ec1ae84c30a5a057c07b8377079e30142a08c13075a1e647f38ff9169a07a487f85510a8604940328c0f26de09421d6c37706ba23ec1d68c09079e14c41d78c05077a0f342a343cf82da34740ec43bd875a30241ae852d02be03dc7ec83bd13fa23ec04e828f02e6303c1d781e6875b0ef44fe835d11f612bc1d68bfb0f26159c1478173181e0f0e29982a4875b0f0c28c83ad0a8d0ef61ae83bc879b11c45fd43bd8aa24b846048c0f0a3214cc1e6879b077a151a1e6cfe906ba1544604837711f6305c8f08b9b1ff64564923850117f605b40b5923101162bb49cc820a878f005c008825a878714d460243bfa8360d1c97343bd88fa30121d7c51d182d0eb62388c04875715043a643a39fce3fe460243a18a8242ac006816a873f0dac964439d8d1a) (ReplayFast.packedGroup 6 0xa426a43bf83fe13dc34f43a187320e6c38343738d4e137a1a3d1e1004a1f8427d877705490d1617782f505d22782147c35125fe4dea145c541045306040b542218a3a474c909420b86e64b5c93281b1068a1a849e4824e83ff0dc423e863320d5021e28d808683d301dc5d941e1803203f404d92f08017002c1a341df80160fd20ecc00b0741075e00583ce835f002c1df400d80160032059c00b016506ae005828e80a7002c02941a9801608a20c0c00b044105fe005820a82fb002c0ff417980160782080c00b03d102fe00581de8107002c0ec4081801606aa02cc00b02f100c600580be805b002c041402980160202010c00b035d007600580588033002c01040138a0205aa005c00b04c600a2005c40302fe00c42a2800b03020074014821f0202101412c889b06fa243c1fb847d0062002c0c0801300321bac0be802d045a205c697417d925615b42bf817d0d2e10a47d883ff0cc23f3a0bfc03102fe101448e417f880600c47d9817f035204020bfc4930516075c0cc849502fe002c009817d0cde10dc104814300fd10de0bf817d040e19bc7d944298d1a231a20cc5292159101e2a084ad0cde188a202c2670051100e20180311069100e2018267104d00c60188403843e00a21c8c51d07210fae245941e87971aa477943c78d4e3bca1e0d2c105ab1f5c7f3922083af14a4005801902be075c790402d86c200b20cac19525d508ee87d82d48337066c11d43bb841a00dc10343b9a26205aa1c7c27f24ad0e0e28e868d0f9e1d2a1c0c48f1c010d26004800502490b6611a915f08a10b2629b921e851b0fac1dc424585ce4efa120c009078d02260a18088845f0ba48e342059a3a131a0f6c379059107868ac81ec8313003c63241838a76470a029c3610519013697b83ba8097012c548826714a9012e138826b1491011e10993e4805f10dc2a54029809a012c014805306c6002c00e93fd008e00bc0c181e10ff205cc45986e521a1060e22092e3112a10a445688bf0ada15fc448869d23c21a4c3eb8fe7040a46cc2028828808f4ff42fc8047117e226c0b881770ff222cc8ef852924be22540af889101ba1a3412040478ada15fc02388170a52060c34b81891256231c346822e831315b42bf869702e206241174183902e002c00e818306fa15047ff83490ab1011e0c0817d27fa186c32385750ada05fc0058013003a411c1e0837d24da406c127903d069235146ad8d83079619840238d950b2650ac6de422f86fa08ba120c3810da61f7439a8294845f002c00e901b069237420f0d1bf06ea0d2416c40f38dca434a029c1a900510136025802900a608f42bd857502fe004c00c80b10c8a0132029c05301e60d8c9fe866d1f661baa079c23d04be1132029c35b27fa06a4065837702fe101c1c7865f0cda36741218d4c805f493420c8373071e0e243728669062200bc3f98846809700a40f08053009501360268e8704823cca029c35b27fa17e40c0817d0462025c052805301e622fc44888a506aa148c36b87df0ed648b445440f381e60dcc2bd856d048a1872079c57b0ada18742fc80f3117e2244452889506aa148c36b87d71fce4344102c6e5242622ca029c57b0ada0d6c9fe818102fa08c4052861d235a014c079c3770489014e44a85750afe1ad435483771a56101a025c02908ae07840148053045e0cdc1b2804b02fa17e40bf800b0026186c12f88bf114a0d4429186d704da1f8c41486ff070a0b8c10293c30bc60bec03f80f3112108be2fc804b0c3608bc1b18244845f060c0c088a5045e0d8c1a5404b84be012a117c00106d6097c45f83510a4609b436b88290fc6178c37f93052785014e0f080290af615b444d8459045e115449580a5121218740298245a03605fc68a8d2f0486197c20140538016004c401889b04ba20d41c1807f0a4600641b280b102fe091448e849500a609041218e750cbe39c2122c48520d6090c122804d0cda39da22ac22f012e17e449580a51212148c22a4459805206040be823106c600a222bc36327f9115622a87df0ed648b44874455830605f436b86d106aa1a0c99888c6889f0d8c118444185b210240bf80230cbe06b21c1c17f02fa08242f1866b0cd2240c03784811c710786014857b0aea15b40bf81810afe060c0be836327fa08c4052861d06fa093c0f0865f1a5d05969b68742805b0c6c0794029806211040188861275200a4016885d070600c4430837d02e205dc3fa887f24be49b4145885710f603fc13b9386805b00c4430818327a605c43fa4029870600a4018886102ca1fd4227802d10b9113e0b28031056a0c8c2278853056a15ec2ba817f0afe1ad43548ebb0486191477f444f856a15d40058181002615fc00c86b50d520df4695822c82cb0c6c018886127520df40b240298aea15fc01486b51d9621721c1c03110c20e0c177802910b90a56172827705290b661ba82d8889b226c130892288834fb4136826310c110e60628e4888530c640794425a42a1d02201c1810306349c1a540f3830605f407942a98a421a2ca0a40f3855203cc9a643fda062079a028c05106624f3216bc2772799088e28e937a839b3fa492c41978a3a152a0c6cfe70a6e1b820b2c17f03024ea4133824f10ae18a4438834d0a7a0dac80a93ba82030634491826b10c1029e28e939a809b09141218e788063)) (q (ReplayFast.packedGroup 6 0x24b223fc0451336146c2998485072a0e6423f8729125a05dc2a4879b0ece10bc04c888d06c6056a23fc0451336146c2998485072a0e6c1cb8399012e10bc3b287670f061e6c270854901fe05dc230892c88ef011428e852312b1116614888dc88830e541cc847e887f183421a83d98ed21dfc220439d82fe11821b9c12907b24b8c1b9839d125a15440bb873d24ce0ce404e80e502fe25dc197847d077e23021cec3730a3a0e72063d2e3008a0e541cb85510e7a499c19c8337013a03940bf801902ce018c02b86eb1eda38c423b843f018e3e1a1ecc52f07b22fc439e887704ce245489a8fd901c202740bf832f04b222ba1ecc3730a66116428e85330a5e0e541cd839707322fc48ac873d09120a4446491351fb2037404e83d911a5122628e84c704ce216222cc98717e2223422c82671259116639e85190a5e0e541cd8397073244d47ec80dd013a25dc1ecc4b902fe11f43bd90ff206a02a42344373808a266c022915911ba0a444be92e306e50cbe1be810102cd0a4629084c6825304a40228819073a1474411412d87360e642a584590f320cbc3c6412987b20a442998129025a12c4496851d090705cc23bc39b0732118e68f914c87fb14741fe874a88b30e6c1cc802f06664532216c42d0a8d10de1bb8012825b03fc299812d21fd10b62e2842e825b0e5c1cc80a9025a02cc0b9896908fa11642a7412d80c6015c1cb842d025a3b62216c3971c590f66148817305220e5c1cd853309c21e1c3ce854b0a9e14741ec43f98d4e11da1ecc47d12ed0a460948045052225f21d0c02921e50a46022829113350dce258891e8523011497b88dd05221f2c3538482852314ec1cd839706e509a61ae837703ad04a6022839b072e14ec1488129133614842318959085a10dc28083d902e2247c1bb816b01fe1384134878907f21d8c1d0894288c714bc216c0451336148429d84d9072a0e6c1cb843707b205c448f913501ba12e43bd8783085a13841fc80ff21fe0ab46c34437808a0e541cd8d1f00ee10b446e877b01be12e21b9c78306e504a60228291086e04a4290899a825314ec1ca839b085a09a43bd84b902523b4221bc3951ae90f661ca839b072e04b4099846309c10a461ca84371aea10dc25784d9072e12246c383d9196a0a4468f4489886e146429d839707f20a442a5839507360e5c3cc879b0f061df4270812b09710a4628c839507360e5c096813308c60a421fccd8707f232d221bc519086d0f6602e83d909dd11861bb8013226911663b7846887e70fcc152444d808a113448f43f38f361df422041c7872a0e6c1cc81c6808b06bc022439d886e0ccc2444045873a01141cd839712320fcc402853b23be23ac1b786af091910b61cd83990a761e321f9c045085a241423087890ec611641f94461873a011448c853b07360e5c27080ff020a150423044838602492223bc3010d8d118623088ea886f0e6c1cb83990a7610da0e3c51f085e071c25c4441872a0e6c2204459808a10b448284791221115e29384930aad0e760d7839d008a242c21689050a7e14a42ab846f0732244429e869f08ae22721cec53f0a4e155c1ce804517e206bc1358862873b124c02281af124909a61cd8397090501161ce8269008a11dc25f4269808a12fc5f8845904d221ca022c045099211341ce842d06d612247d984cb092625444aa904323ea499c2d187a089970dfc37484cb13010116264844d073a0114405881d1026124c1b590bf09122052022c4bf085a0112265d23b131d13262648bf10996099c44344cb8a52124c1b58489215a264a264c39d12c912fe216839d075224ca25ec5270e62155a23bc94d08b311dc22c448f8a4e124c85744598a7a0e5c1cc8458808b049c02244818de6465494143a189020fca1cec541097a10b4311846f097e12f42a0862308de0e844bb92f70962148c469896d073a49dc35488f287430e6429e869f08ae2304258852311620e8493b87e9091d115e2a0839b072e0df41f7816b015203fc22b87710ee61d843c383f309c20e84291882324da264a1d0c767072a0e641d0842f0182347a25fc399129224e49b3869f10d222841b1837d03ad12f621684bf097a14a42a089870732155c237896926ce1a7c43b88af03bf0d8c824809b02be027c0ef44bd8a8212f47f9844d11fe25dc92f86a90a7a47b447344c7872a0e6c8f08693211112f621684bd008b0e541cb806f02e237dc76880451db113063488ef087e70e541cb806f07e512fe4a4844d127912f62268822856b0ad49ca404580720112247d1b9112d10b67d9846f091e1254216895f12e626842a083990d3e4d9c45d888706fa0fbc25b816a885b09c421644b78a520d8c824800b02bd0ede1db927a89630dac244449b81ba037c97788e689130e6c1cb8488891b4a2c8fc44898d4e47e429d928a89070e843c284e088ff48c430684658fbe1dac21a44638f0a1df425c445b8dca4ef2216cfb308de123c24a8395072e0e640d7892d1216244449285230c0618ac29e842d2012119a22ccc770c56477222bc397073211cc2344455892a42b2226c39507361a2c2909089258110de383843688831a2c29084b6886f1e141b944298a8647ba202c06d05fa04fa201c4bd09ea12fa1ffc10102dd0fd613c830d0fe2437c00c427f84260ce413f8233202e00f400c43cf8a5a) (ReplayFast.packedGroup 6 0x10a45f882a3095f11f42428c628547084c8688377176a0d742578d211dc219b4333823300460a8c0f88324896b0d7429684c31bf6057c0f081012482062a257d0d106ee2ed414e8fdf0cda3b82214c35d02e61474257847d090a2c5c63185370c160d5c81487930732300404e8181085231ea257c35d02e614742a787990f363f9c7f4874b096a12bc56d853523720d5c9b38399172e2eec5e584bfa0521e4c261809d03020cba25ad0d10a9e1e6c7f4851d235a157c7708ef30cde40449cd860b15d11006314840083ff11dc0ff89d7096a12e623e8a26896b147425889e90e961f5c7f38ff9144d12c629b92f7145e48d43cc8fe7236e46b44fc41ff83fe1b9c231c1731de907fe0b981ff08fa121423185370a3a152c3cd8fe9095d118e28e92f708c62c5c5f8849ba35a126a231c53706ae09641cc8b7e83ff14dc0b9851d06ee15343cd8fe908c64ef40ff817306ee46b47f18ee10cde3bb4258806d03aa37dc9878eb48963182c540449b8c162fda231c51d0a6e15343cd8fe9093607fe23181ff0a3a12be3a58bc289370ddc7f18458891b0d54a134477947605cc1bb8489176a153c3cc879d1fce1c3c9098c11235a0c4423b8ab70a5a12d475e448988fa3212241cc8508ff11f41df447797aa15a42608c8e88eb09c464c446d84ce4d42234c263156511961ba84c4814f409405344638e962ce222cc4591592098c532445984b20974528444da37203fc9d287ea88830df41f7816b087b041c08044358a5246940af803b086910de1b091a50a524bbc07a8435264606247f8443586f60a2c04590aa845f46dc354822e88631cfc7ee442d810209fa214c4c3065d0fce319847123b50ede8e6902524250e6e183802e8733473481882a4872f11eca0f43958dca06b21b9c55f07950d0e10c818085730ddc2a1837321ed05560aa80f7011e002c041806308510a462a1803102dd05960b2801a832f0d34a0e4143813a028400c41218a5a04840188029076d04b6346828e8253154419b926c81f30b9414740c78116052c21880330031023e2a184a50a5a05a40b682b900620d0c04740458252065c07c80c7025a011428e85370a860e54402837721ee09a468e80a910260a443ff817d101612142a38799206a050c40743958a6e0e6c1cc848c808b147429b804507360e64970926d066e15441ca817708d10e5628e83950732245414888c9248e456404b8397085a242a1cbc485121504b628e85370905031e28e8537018e255409688db052225ec1cb83d98b7e152a1cbc39702e620521cbc51d208e0e5c933412d8a6e031c4aa812d25ee25ec28e839507320fcc21a85470f361d9c3be842f07b211921f9c17712310e5e04b844110f904b629b83f325ee25ea063c51d07360e64063881502e6118a063c51d22b2236c14880c712f503e60948993086e065c411817301f2065c29b854308b209a406e843d130d03e621b81970a6e24b4411817501f2259428d812c81f305d41b58537089a261c1cb80dd01f2239c00d82f90e821d147f3870f281604ec35080ff17990e5e2978175072a0e5c9b0894912ee11d42a7879f0ec64caa226c52f02ea126c21e412d860e04b221bc4370252264c970892c886f0dfc226843688d345343758d2c887b0e541cd8519087a0a92226c177032d10d6238896c832f04a402283970732262c2268435103249b4938837d015222d44b8853d032d10fe37e87ed1ff110d602283950732266c0b8891f06ba11a4440854321ee0ddc134816b12fa148421a815f0e5214bc04b843f12b110d62908045072a0e6406e800b08ca40a43c089590ed6183404c843488d301140b8891f133601142a190f706ee09a40b5897d02362fc423b804512b20e6426388dd273204044b888b508e61a7a226c045089a262a232c3950736148425c444d808a11344be899b0a42131c03b88dc88b30e5487b8729011606ac01f8ed0889b150c022844d04d2247a226c37f086f01149c243d9812e48e21b9c00b02d5088e255811b01ce44ca0cbc6331ff21dd42364143872e0e6429a8468825304a41b9843702860f64226853308ee0e541cc8197121612142a3906d0f36218c3b3836324b610ba0cbc53307360e5c0bb8197025a1e643cd87831fd24c4c3608222889b0f640a1843708ee01144ac8045123e11344be852d08b211943069047110111961ca839908ca13e222cc045012e02640b1836311010f660a1843708ee01141ca83990e52025c22c895907b211fc21743d9808a4b8c1ec897c88b3050c39492e3086e11dc22c8477091212bc23e894c895f44d42808397073211841bb816d01fe02a4937894c891314cc3948097072a0e6425744598a66025c1ca839b072e0e644a88485085e1d943c184e1038f03fc2304143886e11dc1ca839901ba03bc07684590286025c0e3853309122544257c485085912260e3853308ee0e541cd84b90efa1e6c2638547090a233a0e3c04512fa25640e3847f88e625c222cc0ed01de011422c80ef01da11fc06e847707360e642998489122a12360bb8462891314cc1ca839b09721df43cd84850a8d11fe4a88291119d116622c897c82873f64280837702d6050c5da4437808a0e541cd839712ca266c24285330a3611fc06e80ef130e12e40e3877b0efa025c04c87830f362234270854906c603fc0bb8161086e))) (q (q (ReplayFast.packedGroup 6 0x4ca410a80e70031014602880bf01e6053c593825917120dd41319251156d053e05f805101e606fc5c4825d03f62ada079c0bf1882097c5c48267164e06fc02840bf80a202fc079814f03fe0e5402880bf01e6053c0ff837524a2147a0ffc45909ca0c747fa414fa3be497c0a781ff04ce2b6c57484c10a820df40b5844d162d07fe21e814e836b0de491b414f88da07fa079c0bf00a20a64079837508b64084922821306b6453c97191a7237a10dc27f856901c2051c0da814f018a32fc288414f9a521442079c0bf00a20a6407984dd063a0d6c8a7925f25c6008427f856900e60aec05c80c51bc612dc0a742bb8abe3bcc24482610d52303a14cc29903be02fa14cc0bf00a2477c14c925f208e008427f8569021a01cc2af8ff100c20dcc0628de91c92383c24482bb04be2f8a1b9c3cb06e50a6614c8a8d04be299214cc26d04ba2d6205fc051017e11a4289837505322c8c131925115650a6602880bf08d2144c1ba924d20264b8c26684cf095e0a6228fc51f14a209ac55a451f84de098c592451388b20d7480f44e589ca2e1c1358ac889cb098412c8b2489bb1374532826f170d1376130825d156911a62348c8100a213740df8b8489bb2fc421f8c7088d301440df8051017e2fc492692e309ba133c2728b4904422ce2153c0cb1f5d08e629b82a683ff2b2412f8af8817f01440ff80bf04ce098c61e8c2f151a4d9c613915904722e9c1108be2817f01440ff81bf017e2c8c0bb9416837f0df4109836309a20ee4197810102fe06fc0b643b9820e03841dc40bf987a02fc57c41ff80a211b40ff835104be2e145648177208e11a45bf41ff88da2d640ff8af88403121410045118aee326a21ec54106fa05b40b5843d185e077c39e8af926ce309a277c33726bd0dce8ef837317c50a6614c835726ce13ba27fc68d0d162f2a27bc32f0a12038489644d186c64b6205fcc2f08fa14d405f904709a22e9a277cc6b076e2fda14ccb1d15d214dc14c44eb828640a2272c47d0a6a3fe421f87ef18d61ddc91a44e1a04a478226ec43709ab491c076839d81360e72268c3ad186d133e5e182211801068e10986670cda4ccc11985650345133629790290e7a44d404e80e102fe0cba265c51d0a9a40c491844c18d522ba2244c6a9286511a629b8398886f03ac04f8728819f4024916405180a2033c620805b04ce097c59381df1711033e0d7805a80a3014402d822f08d2033c5f88a1c819f033c9b38a26819f271406781df13ad033e21f8a2680a3016c06784c1091208bc133836b0a8205c40bc874d07de2b6c05480ad162e0be4028801b163a1d1c7fb83a10e122c1c04b806f08f20332067c4c1091208bc02d80cf06fa05c41a88437086a0cec133826d15b62c5c52882f90a7a06c49d886808993125431140cf86fa15043a6816b024a06240678f20898f14f434044c58d9a418a260c05b0912077e29481de8913016c244822e808b011430044b9808a166225ac0450ac5129e02286f089131224133825f159112260b883cb84be0d8c21a855f07962d22243c363086908be02d822f035e2822241c603090d11de1be861b06be084c976916b16521024051805926d20fda23ad1950de63c82117c05b0a5215040d7822f06fa0eac1f7816b015a30bc25b805315f22e9c23b853d035e4d9c613849308ea1a348f28be30516028479080351ba911de0d78c3f035e0fbc2a0837d02d612dc1358af8845f016c0d78b59035e08bc12c8af888eb06bc17a830117c62e9c120c361086908be0d781ff97e2309c21f8c2e80b707fc02d8a37045e30f464b845d0482099c591424182e2320403b8bd305f20144646837d06a20d8c10980471bf631c42918473082e47ec1b581650d02006c2fc86290e86405c1fb87671fd2025c04d8011094e10bc9bd83a50d060f3a117c47700b707fc117851d00b628240bb835104e228e412f89d7144e14d423e83910f321e947f386ff048211a613389c484830df40bb825313d20dac83583850dbe09b431482e305ca1a844d6912113f1016e117805b045e07fc0b98c2f08fa120c1208af907221e647f38469187e084c29a8fed065640eca1385f925f6309a234c17304822be41c8879b1fd214741298474880318c436d85b908cd094e109836306fa4bb459482b700b2094c1fb80af015a11a49b442418a3a05cc1c8879b1fd211d428e853502e60d5c1c8879b1fd21b5434187991fce4d9c613847d0482098c546425b82021072120c51d04820c348db8be284833dc41208101083a0fd412d8be3080206ca241cc2f02e611fc5ac44758e962e9a117c1ff188211d46208a3b045e2e24244837d06d605c41338b270426011c63a851b010e50143d286290dfe40b4129801b00c202b45ea82b7045a11a62838052845f05c424141ff83fe013c0ff84b9146e325c1bb835d176a0b8c117821308d22f4c25a868d191a15a49e68dad24a911a610981ff06ba28dc64b837725ee4bb48b28b29191a1a5455992270d1601b471e422fa3f632041bb8bb516464d9c63884c117a608bc2348c0c845f1a3411744c186ba45940be9227015e04da234c31108d112e60ff8477970a11dc5f88c71087e3202258c5691de110fe21f8c9088ef096459144298a6a289a0ffc47703fe14dc28e84b9096217f44f441ff83fe07d2041c0af010507fe0b981ff08ee) (ReplayFast.packedGroup 6 0xf457983cd0a9e1e6c7f48c2b083f0d5c92c91cd17424bdc61243b7899e0692100c03d0402162c0b98201007a158c93b847d0ab90d1e0e6879a8403080493b854303c200f41348173144626fc4fa8a1b06ae0eda100c54304020dd401e85370ac649dc134854d02d62ed43cc80ff05c63f9c1a391b713e90d1e29b854d0f3a1c3c3cd8fe9007a080409e806d27c6459411c838717fa0d1c5ca403d890a00f211ac41f140908960bb89ba807b49dc0f0803d0a36089411a844c883f4d9c50742358a364d9c2d04225847226e201ec485007a099c01e851b040207841128175046a0d4411c8aee844b146c133836b0a6e4e9c056817504da0c1c1cd857514ae088c1fa403d82e6121493b820103c2150c20f81e10a3614dc2a6879b1fd213fc28d85370a9a1e74387879b0ece1e647f384cb0a860df41348bb5087a05ac28f82e3022a03fc20b813b013203747ee87950e520894259803d1a221e3220fc51b0a6e15343cd8fe9083e13fe11c8580883f146c29b854d0f3a1c3c3cc8fe706fa09a45da816b05c603fc09d813d00da107c8b291b7148d107e28d85370a9a1e647f3841f01be08e4568441f8a6e147c2cd8ad8843713fc10d841e84170c44105423586d60efa0f8c54523e1008e810835b04260a742a98c5f046a0c9430e81f10be2008a2d0c23913fd167e13389ca8b3b0de484c421b8436093a17ec00308590a1614282fd0c4d0f2e1ba83cb206d166e28d83d88b3311c411c444d938228b4034844c8b2b14dc0f786da8b270dc498445638a8609a499c455d8c162fd2287cb4f04c610ac53542018a86080487a90d906ee15841ae81e103ae4d7c98b93230e52024428380fd05370a6c5da44e9948a48c453c44e789d2139a05fc363017d0fce1b883f285770dbc15d44838a46120a1c5c50f071504e609c855c8a6b0d8c2b1414d863605321cbc535072d0a2e1bd828a856b136415a438187620e02272c17509c916460f080508b1f015c9c6458d842646aa282c3170ad10a76810821306ea0d6c14e438b8a0a0e2a2c4c409260d0fde1be83f6873714741cd45878a3a0d44017439b86a20e6a100c58903c2161c10082671619080623e82008b1711f450c4589890a08022c3c3cd040116162a687a50dfe0da22c0cbe924622b8a2bec6a9258d0efe18393ca840308042be9277077d00c6018816a8afb05dc2be457f8ad23d8c346868b13cd102e1b88633081515f60f08173139e15ee12c89ba877f15f41df857b0fde09643bb808716a515f61b5826704be2b1455f86a90a364b1a2bdcaf508fe2b022bbc0bd1be115d61a7802e8ae7081c106803700fd10b6109842c83a73ad40e98df68adb415c96e82328ad701e41dac3b50819078610081e121a5113690989f6885b06e4216834a83c30804970927703c10b760dd82dc83c3078410083cb04a610f48108193064910b614081bb085907860f0820106b615ac9ea90d90a860ddc9af8565089a0e2414ec29d046104c60988e9e8ad743dc100456586ee4b8493b8325071102de73d80b71c2d0786100835b03c218da2b1c4c301e503362a7870b01990b7635882dc89d3417c274438f88fa12145db411d823a0e3a1c3cbb90e9631ba0f0c201062e0c741c3854303c1158600b800927aa0a4211bd363046d075677681d51d6915767448df6846b46bc11a41f380da07ca2aac51d0a36288a189ca6314d6478452c41f383e60c4c6ff4553846e168411842158a3a146c5b94095842a02522a4c27104be09b4534451fa426302a266c36b005d0efe23683bf09990b6629b935c8147028c64382d886d30da49d0407186460d147614041846e08d402080708a23097c13889da89ff17d4049841e868b14441a284fe8a2705647e34511868a0c1c17d89de89ff27c41808b9082b305645d6868b17490bd617a8a7a842f0d8c1a5821704261912272c36b0035137634584ba899f122c23e848518cd13369098b3e898338d414685d31ecd12de1b58371282112be04d84ae87ff0df41ff434781be0d1a257c09f0061064e1098363032511b69098bde822b484c603410b822a042a079c09b01e5052e08a84e900ba052a234c47d08b7121450c4201840211662a29384889b0d0468e8070887b150c1be816d02d6046c08043cd88fa121461143cb8a8a1b9a085c10b00310e5629a8471246908062a1836304020df4109816d02d602b41e6803083c305ac08d81e121ed0806100854306ee05ac08d90f725c207841ca857883c30ddc68e836301624d7c00381e10e510e562a1837702d6046c68e939900e24d7c7ec87290a0e0a6a1b9c43f14550cfe511843f14590c8613b82e523ed0b7e0aa815e812b026c04a85051fad0b5e17382d6840305dc100817317e2280c16f89ce861b280c16fc43f14090b060318018840349c4936833f022204a493b817705be0b04186927702520802186d271022249dc160832085bf05dc186831b17e20b8c0bb853705be14dc35492130fd61fbc37d877706e60564363437397422e942429234861b0534100cbf10a8a1bac2b4853704020b7e5ee8be117222fa424283ac840314dc16f9213174208045d242df82b23252160c22301da031c923414d86c6053215dc6a90582484a14cc011000a03f20ffc035195907ee34886ca829f11f42a740f3813e006205fc30d032209e486b82df21be)) (q (ReplayFast.packedGroup 6 0x4d943f7877708b6151a14dd2f700a20dc45f8852f25de037414d825908fa270c1e981c2853728940a98a2c8403138c10040b586b20ddc09e8bf102fa14bc89a816109c63474028850d00be157c2418633016a451c14d448380a205cc353848280bf0ddc185805f1f05120e931851d090513d60b9847e89c714bc89a82b902c103ee07d89fc87370bbc271417582ea0e6a244cbbf008a27ba23ac55f09123bca214c5f900910b262998428842b097c10a817704ce2af42c882c90fde1ddc23a854e842b097c27a859102ee085227ac17704ce13d210ac36b0d4e505c96482150a324bcc5c144f5a82e2b3a274c47d178d138e35582a889bb079c9db8798897743641d942d3a3ae0b4a25cc6eb0339120e28c848289371abc963416981da491c977809f013614040bf8169240a0522241d2f718fd11d623e8b3488c71a3436387cb0f9a1e0c7f484e285b718bc31884b88213042416d443581ba43ca219c339226d10b619c80da8687503c719421184221e2c5eb42118a760d0a0c1c3530422060a1ebc5930fd10dce2af8f651de508fe17d823e86b71a9c8e39364830718cc0c140f1861e09e48cd40e381c603c400c423f860a29d2011c023035e08fa16fc53b0d4e400c81791cc855b128c26e423f804608fc50183d7140a10fc0ef89ce80d301a48fc423f855a008c11f825f04ce27440ef89be847f0d6c11f92f70a4a0dac1b987d71fce47e40288401136a41241b182de8803129429285410e9a0fbc056843d00521bd41d043738a461d2c1b989e503be10fc4e6435b84be100211fc4330a520d6c02892771f661254216849508ea14a42a089b50e9a0fbc05680530ad20d14191857f0cda08fc13389c2847f1a2c79f8f5f074e08fa216c36303be057c06e842d13aa10fc512442d8a461a2c96087d70fba3f9c3bf840309760e9c27d91b708590d6e1e0835b03be097c4ea4433945a10fc200c9dd03be167a1b9c52324621d2c4db435b86d647e43f48fe9258248c44e142ad86b60ab4510435b80460d6c200837286b70d6c2198a2113924d9c515443384e20f5e11a89ba86b729041388a0e853b1a2c2519232845709ac4dd4023943e008c1158377147e148c21a835b071210cc4ec82131452105c23981c113f646e43f487671fd21d2c4f5829d07ae162221aca3f143e10d44e3422b8046287c51f822b086a271c50589fb0dd62664354825f04da27644d7825303260c8c21e819c845710d44e381c108c500c62a18030804708ac22e8a1f147a28a451f826113b2105c1ad826f135e459490c89eb00464f1404b87df0ed6120a1e9c6a71389086619d82192649094612883d288c710cc4ec4435a6ce28a212ac255243910ce21f8a28845708ac51e440183be1002216c43513e50ab61388a0284a30ab4128441f84e226aa128c5c91fde0942200c2610a22273a0ebc36303ad08d611a8a02876f47f400c437383be0dcc4ed438784da26c2169c51d09f104fe29b836f0d5e04fc27a92c8827b05cc09e42b58d4e165209ec13d0a8a0eda0e3c47d18c104f60b9803d008a04f428e8c752672071c15a8c2a827f46ec082813e856b127c97b8bbe838f04f428e8045267200f463a851706ba44d47ec84c3007631a415a86a717fa3bcc23f8b7321460b4c197413d827a011401e8175038e505c63a413d82e604f4022803d070e079c3cc879b1fce3fa42008c2b083e4d94579825316a5100601e91ad078d0e1e24d8c26827b05cc01e80450802079c3cc8fe723761e6c7f48537027a2e845df8b9506ba47e435393650f2e0cac7798b330c520e640e090a3070e0b442a9413d807a011420081e70f323f9c8dd813d07fa2ff209ec045007a10040f3879d0e1e0ff41808c2b027a10ac0368aa4880314dc63a83d917750e361ac838c86870414357900285471a4c9f341c186f60d8c10981c08277037407b80e9027603fc1ff427f84321672013c35f0426009c7ff424d8686435a0f2d01914f1071e353839e838307042628619010201649aa41c184260dec1b190170812026c216834b049a02bc13f4045808a06962a286eb08c501160b98044827f1abc90d4045807a01440d284850a3614dc2a587991fce46ec3ce870f06ba070485182e3027a01b4037804522ca46b452384cb15090116242851b0a6e152c3cc8fe723761e7437d879b1fd21d9c81a813f008a10ac1e34045890a14dc28d84e91556295c42686a7082e100404c86c70d9210cc3448044827f132c09f842b07fa2b4209fc3fd09d104f609e813e83830ddc242851b0a6e152c3cc8fe72376071c26581c1235a3f8c55f825d148d071e28d85370a961e647f391bb038e143c56741c78a3611320e0c51b0a6e152c3cc8fe709964d941fe8abc834b12142a281c1054606920e0c03d00a20f1c1bb8bb505c6146c29b80510a961e7438787991fce10ac0e0936514d601b409e8ebc838310ac8d68377176a0b8c242851b0a6e01442a5879d0df61134353842307fa3bcc3648b3703820b4c2ea8dfb21fe296474c81e4827b04f406e81c68aa7094429693228a3f1e6427fcfe726c9136e921832b23f10cce20b862b20463fb423384db06661c1a259c6af03850f1e2af83c6889b1a9c931403d807a08042268a0303c2099c4df445988fa31a2226c201089a05d422c4425884a50721dfc175077d11360b981e10402) (ReplayFast.packedGroup 6 0x1484151436588d2008a1a3c35d09c50ce62aa8022866b016c59d430d824e0a42022c421008904f6093813c8577061c17f8f0a85130d5c91891cd177109fe29b84cc84b70f0c63041cd803e071e1388ade82ff0f241e14169893e0142094c60b172103961a3854c818f18342189230804b0094063812900a1031e01292670aa20ce4072833701de031c01292e30a8a1bac26c855f27d1031e08780c702cd041e2998b4516862d3c23885fc806f0ba413b82ba805f071c9b24025804a00bc02d80370a6e05a4083933901c617f463f4169804a00bc01b8ac716da2e0c9b38b74820f10fc12c8b0e813b2b1c1338b56806f00bc02d8025006e2dd463f8371044249645ff87d724ee3f9c8fc8050806f14dc39e802f00b6009423e8037205202740bf90ff0152041c5c181690bf900de01b817704ce12ca0e3c1cd0fd1041e7fc8633061a1fba01bcb5704b22bda017c025003e038429b9339005e00dc2fe80e3890a071a01bc02501c24ce422f80510a6e31fc23e86a70472151c6058799021e13dc7f380eb2816118461d402f95b22f045dc936717a10096012802f00b600dc02892e124ee1514375801f0ad2038c8f086930fae1f847828dcf1fce1ddc0bb83d7072a11b2071c01f0ad2146427c80e2814f029c8f087d71fce46ec9b28b42814f2dcc13f8bfc806f016c01b848508fa2dac63484e126c900de29b85190a8e0eb43cc84ff051100be012845f00a200bc0838037079a121423e835d24a631a454e86a709cd00de29b85190a8e0eb43ce86fb006e0d7492986a703862aac34882ff0d8d00de0e28c34805f14dc28c801f071e151c3cc879b1fce3fa435391f903860cac8e68bc8804b038402d802525c249b493b83650a8a1bac00f85690a3200bc205815908fa029c61a402f8a6e007c1a78177073e00dc017402581c2016c297851900a2128c12d913501ba00941d78289877a2df212dc107003e15a42a2840b0dd6056402f825b08fa373c1b8936506b60a2457a83350fd1102e29b8519075a0ee65af840b1869096e29b85190d2212843f2877d06e21e6c02f9234820f14dc0d040e18e7a0384083825b02fd03861be832f02d603841dc8509085913e634881771e0913de7f9810f09ed139e17f838286b31a441ac44b3958e11fc58a4197a3763f6c0cb43af86e20eba1ebcc2317ba2bcc5a983d71ff10e3693b805086b30ba49eb430f9ff24834645427f8d220ba41ad40db8632428a00fc0db04fe007c178803d00a204f423492f702ee28140e28a0685e34bdc143805b09f6088c0578f8300a205dc0b98a0513e2281c23e84b284ff3fec28080db050e016c1be926d1fe601442af85450dd64fa206dc28704fe016c8b283590a8a0804913805101b6157c00f86a7055f031471f40fb8f321e6c7f38fe909ce46ec07d89fe84ff0d6414383192146016a0eac68b03a71f3c9cd40e397d230ac2cc8c3481b70dd418580db0719007e143801f00b500661b0831b0032000c8a5401986360d8413c91cf04fe0bc43f88018814f2bd4053846c81b74e8c37540378d823c1200fc37d0522074c13c810f003e0c3c1789067037649b47f992730a1202b4071814901b60cbc01b90dd055d074e1be829124da13e20e5ceb503aa074c0e591a11d4d13ee297856700a513e622d805089eb0f9c7c444e986fa379c0b344e7a37626e2148cef5052215148d686ea85230a4422dc4d9078d108e7f7857285230a1c02d8051007a088e1be82231ee2040420e8290835306a40ad41ef8a66122c0f7938287a711f451642df941a26ec1f58a0e856b40e4273429d827a282210ac51d0a3231fa0b4c51d0a322e0a05ac51b09b9017e23e8b5480b7085405a805b00be2cbc0b48b3517e22ccc24292e3166e4b840e28b3882d3085405a805b00be2cbc9708b3925c62cdc28c8abd167a0d5c16f91cd01fe1f74230877f0539017e636915916a6121428d82b504722cfc187816880b702d41e9805b139a04f405a89cd02e62fc41ae820100a22af409f8b2d04c610ac52c405b80b600f409e89d113ae121497b89d50846277202dc54509d2016c02f86a725ee275422d89d280bf13a40be805f02e611d2274c35909c50f4e05a8215165e273c1e980510d4e4bdc5ab8b5508b711f40e143d382e607845608b5f0a6e0d5c1cc92f716ad089e11380cc828f15c490440b5828e07841e980b500a22fc4823838f267214cc2058bc90a66102c5db84231781025621b809502fe43fa0a3c45b07a602d42bc831d04ba13a20a2c145028e1182274c2591489116e05a8215089b096456943d3816a0f4c0f080510a6611345f8936513c615543f7848523cd11365f8813c87a702d41e9817304b226da1e9c215016a0f4c1ae820100a2116c22689ee88b7085405a83d306ba0804028845b089b147422644458cfe0a6422243d387a62782241c48b09d1078e0f190fe88b713d45e443d389ea2e8a175c60d183102d605a821518da0baa186c7770eda3f942a342eba2b24e2429b8371056a078402883cd0d4e0baa15ac0ed25de14047f99159248e14dc9c483cd097649c402885470f321e6c7f38fe9237616045ee40b5842a02d20d2c537007a280c028851b090a07bc9b240b5816a06941868bf10af5069605a81a4853703740a940b586b202d41008051053615541e9863308fa0ad21e9c5550a6e)))) (q (q (q (ReplayFast.packedGroup 6 0x1d243bb802b0a6e1d047f3921d0d42021c09e813b032e127c0288121029e31520cbc0e5008a139417c834d0e921ddc13f854f08fa0852090c5430242432a09dc0ad083903461ae852f226a15e43c984c301ba0b8c2b7832e808b0f64022820100a20f1c0728045010e04f41198045010e03441ae80e500a204f4023852f061a049c89a842b03fe067c0ee84691561034606881970089034604380d101ca04f4119804481a301141ae808706ea039409e852f061a049c1008bf1226a40a43c9805101fa19fc12280d121fe05ac286871d048e15e409d83a306220b8434c92270d4237dc0ee80c91552070c557413b81ca04f42bc820100a22fc4135826f027611a4573413b862211a4527411380de11f411340fb89b20f1472091291f2501c60728597027901161ec808701ca04f407d804715fe24a403885370a5e1514375830106fa30d423e854f0f321e747f390350e1e484c5f4804518824e9c2a180a9015e04ec131903f023a2a4c0008143036241640b1841506764ec4235404581ca11f42a7879d0df61c3c3cc8fe70602191c09e8127008a1a9c1fc87970d921a2434786290c5e18c42ea82db094e1ebc3da860f1f7e044c21a8301231e10142eb4113888619d2038c11301ca049c18680708227021c072813d01f6011c3238537061a049c022854518762bfc06f82a506a61e6c3ce87330efa1c3c37d8405152606c437581590ad23cdc201830103f6463c2d985f7052d03ee07d8c470916153c3cc8fe70d4e408c61a40fb8b22311c1358afe81cb06ec14880e513de03eca0b89e081f703940dd829101f611f44f240fb8376039414880fb13be0dbc4f7851d0af903ee0dd829101ca27bc04380fb0226278c02389b706ae14dc1cc81578466279a089c0fb010e06ec14880e513de14dc24284cb136e055c0e089de81cb0394a0b80e5022606ec4ff834d0849039608980e508fa06dc0dd822113ed039607281b78376283c089819788b6096a0abc36f01f606ec0438591008e1abc19c92c68227044c0ab94170376167a0abc19700a208040dd815708fa28120abc15701cb147429b80e4832f0ff40abc1130376283c12d81bb07a606ec1ae86a70522153c3ce86fb0af210ac77982e325f226cc16890810d91044e04381c101f706ec0db80fb03e2055c0cb85910225055e13889fc81f706ec0f383fb0376290428e81570a6e0b7c0db854d01f6096a0f3c1bb091614dc0ab82df03ce096e100805083cf06dc0dd815701f6153a0abc1b703760a442c881570916079c4f789df0a3a0dbc24d41578b2206dc0dd8a4113fa14741b786af258e2fc40ab41e78b2206ec2458bf10a6e0ce42a687991fce46ec4ff848d13e906de0dd81b703ce044a0f8c29104e227b20dbc1e7072e06ec1fd81bb0a6e079c16f81b7010e07c452082010466138c028423386ba12fa0f8c1bb0a6e079c16f85450dce12cc1ae93af04c9079e5f881b78376021c19c8157036e501431481e72032044a0dbc1bb067214dc0ab854d0f363fa43cc8fe7007a014414881b7091227b426d89e2836f1514373803d00a206ec0ab83390a6e0f5c86881b683cf09c41c341bb810e05fe0df802482131e643cd8fe7206a0cca040c21306f2131402c821306f2131481681bb05fa020411940b583e20092043c08700b6079c05a813d00b60a1c0848127088a0d74261852f1fb2050c100808708ea3e0c0548097019a01b421583d914d50426084805b06d6021c0bf81e788fa0f645be417f80b60d341df80b48213016c04383d916bd02d604380b50946275c1008087016a128c4e78591136902d626c80b50212021c216805a8213021c9268474816b1364043805b016a138420540b5816a021c02d8287004a2fc41b193f300be065c0bf8b8316ea2d1c071839106f63fcc16c879b0a0209b43508fe902c20424189417f80b6065c1a6802506c6021c0bf8b4f073e09fc1bd8ff30d420bdc2808a6b0212058202fc05f16be0eb45ab40b580b60fcc043c0b5010e04f41a38bf100a211fc28f81e70a3a096458d40b580b6097c23f83d91869021e02d847f04b608040288087077a10c2043c25b0402014423f8371010e02d450c40878402014423f92e30a3e021a12dc47f04b60ef450294171459096e23f853700b6096c25083651432146c2c2425b807a014423f805b09c2021c3d286ff06d21372043c08704b5137601e805106e24fd426e4201a5c20802222c3770a5e0d7481491350f2611121ecc51d0a6e0f620bac17517910eb629983ac89c714cc0bf89c307d628ca270d04700490c560b98a0e846b04f411a8224836f04f4501848d141d044e13882671391042618a810901e6044c0db403d807a078401244cd88fa0efa1cbc025003e27bc4db89ed072e27921e4c3c900a112ce28e80e484cb272c13289b28947164401243d78a660f5a0cfc699033e058a22cc48508b1057634c819f02b90f561ea806700c6059a250ca05008a308a233c4fd08cd11c62b4851288db0c041ad44698a660a9428c869122224f9a218c3fd145910b64eb83fd13b9102e4eb83f3893e273a1ebc5fd14810f2629985fc878731bc1f98b82877b2fc401242f185e20a4214ec03d053907ee18081fa855b148415643af8a42481a00cc0ed00310e5697b84fa805705cc015420186ba08021c7c53b24c1075e2a081d68547) (ReplayFast.packedGroup 6 0xf0459b904700a9031e04381af04be0334017808723be14a492f84b7018d033612f8087005e497c5d640c7889a0d8c823815f05362e9205ad3910da9021e00f802f010e0cd49238ffb25ee2e342808b811fe62d2c1cd92bf16b5021e01780c706ee404c00f92e3016a13641b9855f006e2ae42b48086818f097c02340b5803e3fcc28085311ff62f1435383710c661b8c3f686fd04b2324431c8adc813b007c99e4095803e097c5d4404f803e3112024c01f00ed00be0178095009214a40d791df009e02d405380ef013902d61b18bf1208e057c5b68b57168e0374291868d0641025612f84d90092477c0d78095050e157c353802f014e03bc2b4815917c22bdc6168dcb030501a657b8069184900be024804f005e029e29485411e4213bc0af4095809206bc8ef8287208e097c26c855f0ad205643538fc48093007c027809500922d6c0538b4b2376099c3f48acb1fd2411c8f08b80814f007c04a804916b64cb400f8ff30a62012404a8b5b208e06845c04049803e025402792e31702012456580a716961abc290869305d2074a053c01f012a4b8c5c0804f021e00bc2304049803e02549718b81009e10dc02480dd249a2d2c1b7815280cb007c0324099803e0964575409584be007c14384d9008e4b8c2b48ab9249a157c1b98037010f15e40a28438808f007c023404f810e06bc0278b5f0a7606841338b83208e2b3a043c01f171a013e12f804f035e477c35384b70a7630d431986e30fda1bf412c85a515fe2fc46154065980610fc5fc40479fc2007c5f88046809f097c027405f803e1172027c01f050e31149718ab906b60b8c2bc4047985210fc618403d803e013a01bc01f1ec900be06e80428057007c80040259862007e0158177004a00dc015802f007a05cc28e8047003e017c100805113ca1a9c23e82390386055c4ef405f86ba428c171820100a21a9c1c14047879614740438365008e094c0e0823913bd016e032818a808f007c4db89e313ca0264063403d805605cc012803d05e22784502847d0a6e07ac01b403d804a00bc0158a0508fa011c1be8037007a08d414e83630382084c12989e1075a281c2618dfb065e04940809310808f0094506804717e208aa023c025140a283423d8545006e1bb4501849d0c063eac1c9402f804a00dc02f802b02e6147402d8201059200bc02389d2805f016c100802f00a1021e28e803d05920d942fe405f804a017c015808702e600ac01280b4810f00945f8813d0349017e0158173139d011e23e85fc804b011c01b802503c2014482384d117e205fc02d804901ba010c071851d004a07841e44049873a1ca2023c037004a06fc0128bf1208e0784028805b079a017c1d68c2d087e309201bc047005605cc024831506ba0804028808713ba428c51683d3038a28d429692f7098609a489a89ef0a1a03dc197810101fe00dc4ff81c1046608640f64049804a411c5f881e100a203349268095015205fc22c93390a6e016c02480a70a8e1e647f38115237610fc08340cd804a2fc482393390a6e30ac0bf8485077102d612c8224808f00ac0b98047062a0d7404389dd0a8a1192043c02b02e6021c5f882591395021e0158173067d011e29b8025208e2fc40f0933900a2011c05a84cf0a8e1e640438fe7061e2e3a043c5370a8e07bc5be810916e501261e18c7e808f00940f0805117e2411c99c8c4702fe07bc5af404587f21f2c3e68fe70e6648bc36f402784260d7c013819b046100ae02480e5061a021c09e8045008e00aa038c26715c100ae1a7836b0a6e00ac266817480930334072813d010e0114023802b061a01c4028820115a62e8c23e854f0f363fa45d68fa10a3a4e6c024868326422e7c08980a9274e04a2038c0cd01ca04f404384d900e208cc1e3407181ca0c340158045174611f42a286eb00e22e7c03780fa819b14dc072813d010e0114023802b061a034402882010199034604380e5027a0114023864706fa00ac297830d024e08f409f80d106ba44d43c985690cfe03f47788d211d2e059c38e81030492091c7778eb5039605ec2db90870e461c9c396827301d20d5c02486090bfe1a1425a40e9973a10ac53c40d181ca14dc09e8087008a011c015830d019b2e945d68fa10731011606680450056099c0e64045819a0dac022802b01ca0c342c8813f01a209c45cd40d19bf6021c072813d1ce603a4080813b0052084c1be802b061a06e424182570a9e18a40c68798819b14dc01580e5061a03342c88051040204845d540cd808a00ac072830d027a021c06684830a9e1e7438780d0819b039409f853700560c345d58b91019a048656983eb1759033602280e5061a00ac5d5848b0a9e1e647f38087027a04ec2a280a51ce637ec5d680e903022e8c1ff8fed0a160cac2148452808b033401580e5061a099c02281e1038d011629b80cd06d601143cc8fe70dc218a413380e504da1e6c7f4802b061a014409f812115be31dc56b412180560394186813d010e0d8c10980a505a607945ce40cd81ca0c34015808706fa14dc09e852f024e01143cc8fe702420d741008bf1226a120c814879300a2025c33f813f02ce02a4066806d029e09ac5cd820b14ed053e568820b14890486072830d0a8a1bb423840458056039418682a50a9e122c5e7402b81ca011417c853706d6161c02280e509ca)) (q (ReplayFast.packedGroup 6 0x148c346874b23620fe206ec173029e10fc0c340c7835e0144017808d21fe0ddc0b585011fb2022c0588061084e118429880dd022e089c0e58225018e068208bc259066a088410a83530d4e0c043468044818f1a3423640b3835e07d2046c051005e0ddc1ae811f016643d4280850d1fb244d401d8181011a0d2c1658388816701440178119023e13ac00f81af0166031c39480f3218e04e418580d5047215a471e81331d1d031e028802f023e06bc059835d243246b426b801581aa08e42b480c68027056c0b0905d002500361bb800f002a003c1a481ab03024adc00685011fb2002c09b400d86ee43d4006816a802b005489a40d5847212c2066c37706ba033487a816b01aa00341a58507226903361bb835d0a02143438e913480bb0174066822b046a0bbc039802f00a2026422f8200819b017409782e3019a08c400f82fb038a09e486f8394819b03ac171802f01da4a94028405d825e0b8c0e88135019a05ec17981ef04f200bc07683612336491c8238ffb00a2047433c85030a02045c07984f100ba052209ac12f03a204d4039802a826b04bc0e8845f00d20762097c127046a0c1c18081c3009204bc09a809d24ee07641c787850efa0ab402741f783ee45f212bc36303be41240af84af01360a640588ff0804706bc087401f803e008a11fc01f06e507a600f81e88473007c55c4235803e26620dec01f037908ce00f82be8463007c161422b803e4d5a113c01f138d089600f8aca8443007c4ec4215803e2e32105c01f18f1080600f8b4a83ff007c5cc41fb803e2fe20f8c01f17dd07be00f8be483db007c60a41eb803e315a0f3c01f1461079600f8c3883c3007c5c041dd803e316a0ecc01f1879074e00f8c9683a3007c50541cf803e30a20e6c01f1839072e00f8adc838f007c5de41c5803e27aa0e1c01f175106ee00f8bd88373007c51b41b7803e27ea0d6c01f147d069600f8a148347007c57541a1803e2caa0cfc01f1631066e00f8b10832f007c57d4195803e2c7a0c6c01f135d062e00f8a74830f007c5334183803e294a0bfc01f150505ee00f8a8e82ef007c55d4175803e2ab20b9c01f1541059e00f8c8882af007c63e4153803e300a0a7c01f154d053600f8b6e828b007c5c2413f803e2de209ec01f16b504b600f8bc48253007c62e4125803e3142090c01f1765044e00f8b64810300bc02840598102406402c836302250456056828a80b3020480c837925a2045402c81070502085a08ac6190a5502062c6808b06c6048408a81950101048621581df00bd045630c80808227084c9ed9016821f14a47fd80ee821714e437187eb0fda1e1c37e846709bd04262a090ab24fe0762083c6cd0d9e0072081c5771ca9033e0678c9080cb007c0328b4a80e7021c017831b029a03b4028827b248e134404d80f3021601cc0a440fb8a524bba07bc01f04b22e32078c01f191237f45e240ef810e00bc02880eb0a7e14a42ac927124da1ba419b8457264503ae0178051010e117c06d40e9803e2bec9ba8c4481cb007c99a40e38686038c7cc83ed1eed038e1f8883681b7007c85840d1803e4d3a066c01f047e2ea417f8a8e816f02dc05d80c91bb902d600f8c1d04be2d92043c021005e4b8402840779de2032c7cf4071803e1cea010c1bf00e20d8c294815f01ba00bc028853f0ab22fc42a88021215a01dc22a866f0902477c043806300ae41e4a0682e3016a097c5b18b3116820ebc5b440c7818a38f205acc1b16a210fc60c4087805e49c4028407780e214a401780510a7e4972038c1bf003e0d8c2a88569157200bc02886eb1e0a49c49ea80c1018a39a4725805701e5010e291812c805f010c1b0802f01b601a600f804324be00bc26c80c722b2491c1be8ffb003214040b690c700ee00dc2af80558dd6310a00cc01901e1010e02a81af005e038402180550a5200bc26c80b5010e03347d0853b00e20df41f780690d4e03ac90e8f210fd2431c01f8fe9239a07441ea80d1080e134ca06868315aa1b645d740d185122b62066c08700862eb45d08ba326ce2b4a043c05503be00ba034c5410881010e02181af00a9010e021808705f601a4346853b06d61a9c91f4069805e015429d81a10d4e48743f5873904ce0334823855100d22bba066c1bf164101a619b87910a824bd2021c02f00aa02d404386a709b2157c066804300d203842a8833724ce411c01784d9280e15041f7816b095a101c7d981010992431c033866d007e50347de82eb15e101a65f081bf01c20dbc03440cd805e01540438be904ee0ba42a0837d039e05aa05ac3e900a9010e1aa8529005e010c8e680dd0fba057c37d836306b22b8c0708bdd26ce2f7a043d1df00ab0154017801f037e038456e8bbd178a4d9c5ec4055803e00bc26c805506ba4b8c929808721462ae42b4855f006e0b8c06680b501c64be406881871e39038e00f8055005e00f497183750ad22ae426c808706ba157c01b81ad06e6494c21b81a3054d033600f84d9006e033460a40b5803e0d5454180b51559034600f835515d62c7c05ac6930a4202d2066c53b23c5021e9268055805e038402a868d010e01540638267003e0d54588852305aa1b52063c1bf005d021e00f8055005e06fc57d808701c230a2043c01f2675015600f802f037e4ddc622402f810e06bc017808724be031c5978b3d24be) (ReplayFast.packedGroup 6 0x15048ef84bd02bb05c400f4129825207741e081ea82b30dfc0ac80b582b600bc028845f0169056635482ef02b2497c97b8171142e0aa4509415986fe03bc0ac415b82e206920acc171003e2fc40abc267137905365788ad5093e2c1a0a5cb3114e2016456a41498a761a9c18380608043497c0104145828a00345ed4145828a0ea40f8414597e605141bf8beb06d605242918351201e0e145f6874325ee3fa43a58b92828b0dfc0b8814513e505263808145821e07c209ad397189d005e00b8361072a501c0d440eb9e963d041ef8f54813b02741108287001a03aa04ec3550602003409e80d302e24f1c24f900f0e8605140f08fe90a861d2c09f84f3272e018410086a10246432a04cc43709aa021a046c5291e42057c9be80572165005602492f7011a0df404c8171002a079c2a183c1037102660f7809103a2027497780f5087a04d2046c04925ee023400f817103de027404c8135a3aa08ba046c04917e204d4046411983a204461338bf1044d03de3508037022213b2034c125039a4e5c0f8405b823206b40a4805b037603dc03481a08293052408c81ad063a418410a807304b206820a4c177023206b40a4814b06324e8c12e8214829704640d6808702ee098c0d0414982ee09b402740f7a2b206fc1058167087e0852034c06903a6117c07b41478386099c0e5413b887e0092055c025015604f2072c1ef04ce068a068c0e501a104d60b8802a8267150c1ed4119801a07b402782ed02e201240dd834d02ce14f402786a900c10376077805f0386074406e927703b204640f2802506fa07040748133026a07341ea83c5026f1bac7c94135836204ec24885e300f208246ea82c5132901e603a8079005206041db413381ba07040e18197012205740bd83290dd60aea08cc497009d03760e180dd03a207bc12281d881bb10f4003800501ba0e846fd80a101d1037606e81d081db105c239842e81231404281809101de046403480ed03b245a4099814b01e504ce29780e8812314bc296805f03a2024404cc1cf01d249dc06e802504a610fc09e409183a214b40f2852f0a0e140402781d923aa125c0f781c306c203a41bd90d7273205b40b58091030102269c78089013238b2097d04f20a5047e0a390dc823b037c2024019842a013c08e81ad02e200640dd82f9069a099c13681a102ee046c80c411d81de006602f804f009205c40d681c10031046e31484c702cd046692380ee822f15a47608f5102e20562082cf3b1e860f8c70b40f185da0be40ff40dd8386013c0f282d703dd034e1b58371027903360d2812105f20732063c6eb0472489204ac095066902ce0e7825f029900560248171002a007a04cc3e51c7502261f884f480ef0c1c17a407187ce4dc2032c06509820a3413e4065898201941f683df1c5d019671483e71ed501861b5825480b70a1c07740138602004a020c4a5095603f200acd1d0729004e29d86a708c5003e1c0850b1fed00361bb800d0a8609a468e90f725c20d740099393001e06ac04586bb02b5004e0098579002a0ddc006854302d609a487b834701124dac3944015a1a2003405985790a8609a40d780150cde010418b8505047201da020c00d21ee0d1c00990d1016600543378dd507660ae433183770a8605ac2bc81f9035e016c0208e0b02ed016e7058182808300341ae8013068e43dc99185650a2e49dc1bb81af21b2093c158868327361f5c3ef8fe70ed6010498191b903f50106131814e802b004c1ae800d068e43dc99185030af20b8c28b92e1003e0ddc2a1816b04d249dc0d78015047601040f98174802b15e41ae800d068e43dc00993230a0e140c93b81af062e00540d181fb03da4d9c0a94041847607cc038818303aa05da00ac36f0af20b8c1bb800d0a8605ac07f826921ee49dc97081af06ba0c9410481a7056a091c1a58275057a1cdc7f480f10a7a1aa41634013801a0ddc2a1816b023634741a381af06ba12bc0ad90d11baa0104336849c801f00d40198728801b06bc028802f00b60034046837700b60144017801500c2003c98b853101fe06bc04c80650026080204cc37700b60144017801500c2003c98b853101fe06bc0a986af048a46ec09687eb25ee1e1c801815680cb003400a8051035e18cc12c81a3048a08440e592f700c901860d78051005e016c006808d002a018404c8200811b088412c822680c30184028810506ee05ac298800d035e1abc12291bb0fd61e1c801806525ee09640e5406584b20652030c051020a0ddc0b5853100b606bc009c6af048a46ec19a87eb25ee1e1c80181e0801b0ddc1ae838900a200bc5f8801f00b600541bb81af06ba004c00681e3047e00dc2af8065020a03146f5400d802a0144017800d00b700541bb835d00c240841098013013e026c066832f01e6040402d4061802a01440178377035e0d742bc801300c2023401d9227256e07dc10181fd21fe0cbc05680af076608fc01b855f019a4df421080d3043a0f747978fc11e2e3ee47be85b70ca217da009c1610026140468e408d802a06bc11f80370abe0aba030c01500a200bc89a84610a5e062200ac051005e0ddc0d7835d011a43fc230816b0a023f6401d8061010604049d9922701ce0052030c051005e023487f837702d614047ec808b035e02c40308427018e029421580dd003e097419a814d042a))) (q (q (ReplayFast.packedGroup 6 0x7c03280170072008c1934039814a37c200bc023064e038c00b80378096077c01c40178132008c001801f00ca02046f880b91bba02dc00b83b3007600da00bc0e30a82020404c80230006007c0328df1016e02e46ee808b03be492c98b80b11c0e0cdc1a080630ada385470980171c36199433582371c3a4bdc03e40e38932000e0018bf101a1029606280cb1c2d000e01183270006012c04c8081014a040c05bc0c50182375a013c045004e0c7a001c023064e02dc9978081092602640018044816f0204249809900460c9c05280448133008c03b408180460212029c0531bb602e40658dde80a701ac029407d8486020403e8b5304da297a039d24d005f00bc02ac07300aa03ba040c0b704be09b453140238046020201cc5490071020604080e3013201cc11940eb801e0cd2071c081001a036a025c04b04da09bc1318afc81c300746f9408188be0202017c02f021e014422f8232810f07ec02482ef06ce0d440e3868d010e0e1407c87430a2e1ccc1b191c10529021e043815c81af14a401791b500a1030e2ac86670aad00e6061803904c2296a061c039152102de5ab825d151501568ac8054803711e400d401787c2006a008c011002d028610982188113049c142407f822a0fba03dc093043501c6078811880df027419a403380663d32032c06f003501560178051248e49c422f84ba80a703146ed4045808a4fba01fc1cf04ce066a01cc26d04de09745ae403782a204e400f4033826238ca016c0e30826006a00ec3c50035003e04e82148007003400780030a820154070805b002a0c8a001c003089600e400d8491215e000c007843b08960df4016800f001a000c2248039003612441be801d24ea3eb402a402d82da05ac102800b0555003e001843b089600e400d8543001e17641e88032801f185c01b802c80070034029803f000600e400d84910756003a029c03f01c201540298326803b0044002810d07fd003e89e832d2079000e01f80030072006c1be80a101c201c400680550a82149c855800f0abe05ac080858f00160df40b580d70072006c248817902be15a419e8283040a111c20d80650bb2177c00e407181c2000c006832680ab0174089403f814210f2019c039003600cc24883b5087900ce019843c800700e400d84910bc6000c2b5843c806f041c25440038072006c2488071006e0fbc01c801b092201c401b85270ab6191c2f1867300aa01442af823d015e02b412582490776081c001803f068a1a9c7de8f5d1e46160ca158f48807f0df411640378c8e006c2f186730abe08f401f80371ea63d247ae8fbd0176160c73e942b04963c8a038c039003612442f1805300ab01ec04440538072006c24885e30cee003419190cd0a8205e201cc48f001a014c1ee825106fa00e4936807080a7014c01c80b7015e0df4006817d064603dc03f80551de501fe9e8832280a700e41ee837d0186014c03f855e81870df4128807f8a863eb4006807184460c8a029c039016e02bc00686eb02fa0c8c07b8fc88073038401c80b7015a02bc01f85270926156c0298344807f003402e403981c200fc03880b7015e0f74042807f26fa00e42288105018619a407540c38c22030c72f83e51cb5041682a8422817b39840618f52808b032405e8e5c807f01c405b80af07ba042401f8105223a41540228674807f02b41be8dd5007e00c40068112821301c429390ae808b02bc1ee837d008a0f54097854306760e2422b86ea80e301c4249800d0dd501c624980b7015e0f74038810908be43f49be912a80e33b347104045859a01c40228f42822700dc25c40b781c200341be80b72156017205bc37d016e0c8c855801500b502de09983dd06fa044c2a0849302de02dc1a4907c822704cc089407780ee0c2418282f313e101de03b81da820b04149358e1307ce3ce208cc1b705ca0712044c4110112006a089c6eb046a042601b819c81ff072c24f819681fb1454049816e80cb1034032801a819b0dec0508228816b503400d408f8232007a03ec3a7003501a62528dfb0a5a150c0e0837b02464e9c27885150ac2024c160404587e20f9c7a3402186021a9c29d80448037003400d81cd07520082020c0ff0025008600d800d1832008460d801b087e2d42010c00d0042006c02081df15e10106006801b1832306c9b38c208043006c00681cc8037008412f82671586008400d804102520dfc294810f137a0eac1f780ad00a62b5403e8b0508020532020c02104ce2c2a010c02100362fc462681df16d210fc62a402197e2008400d837f03be2a1a010c01b039201040108241028900860e4804100360dfc010801f05da0d4409492f7053e04d2020c01b06fe008400f8351008204a4034814505da4e5c5d840698082087c12f814a8083006c1bf810f025205a4143801b008214a412b40418002006c2a082870a4a129428a83631bf60e2c261808f0a52150407e8041021212f40aa833720924c8a00dc37f016a0dac1bf804901de03340d281e9069a006c3a08fe7093e04840ee812500d23fe429e8123274e044c36f82dd05661a84276412185c60dfc0ab812101de0ca4191834d02b6127c9e381dd0e823f9c1bd8123024a14f42638ff900c218a408986a1036244920abc049025305640a2837b06fe04a497b80ef02b6075c0b88156825305640a292770252) (ReplayFast.packedGroup 6 0xc0d880070002003c005852d00ba0dec012853d0036005c252854302464e9c28a80fd015202bc20a807b005203340b1804f067610cc34681b50d421b1c31491ff0f95005e00a80db004a001c0288251003a04da00ac0070002017c00581c101a6005409e80ab004a18cc00d801700a21a9c01140178a7a14b4252854300d2145435084152395005602f81c1001e097c04e8018800f017c007801100ba002c003817104ce097c00980510a86048c86586a1069a018429e813f0382067a007c00b25ee003c0a3401384ce00440b8800b25ee017c24f80ff001f070404a40078026002c97b81c30006017c2f186eb009e1a3400380791c96003c08f939f00a1001e02f800500060174005800706f64e9c0288017027a06c48824007811602b4049813d20e2001a009c00b25ee000c02f801100ca178c03581c3009e009c346800f00a2004c0958020801f1bac02f80050016150c09190cb005a42e41d8800f1f610046008807303a1004600592f701de044400f400b801a017c0068009818e000c1b08055002207440f2804f0122002c290816101ea039c04b800917e20644129809b039e04f41fa801500a200c40128033259900560f791d503c9002600180550022013c00a800300aa074400580e701ea0d84004802a80230124001805502e2007c5f881ad0ace00441fa8014804f0d341aa804e800700340014023803a042a00bc68d06b5003e0e78473004900261bd8101065e05b4286824c800f04ec0e74005801a11bc24a8491002e001401180070006009c04a80b30012097c0074027836a49a419d808301a9008e0038023003e05c40e780dd0011001e011801f009205c400380e9017e0dec04893811fae14349af400589221254011801f08de00140b88027001a073c01280e9082e094c34f813c804f124424a8027000900ce2fc80ce804f008c00f817108de009c00680dc804f008c00f8171001a073c00f817100130094351813c800b125402d8049004e097c0378495004e0dfc02d8491000a021c01f4005804e002424a837f000a178c02d83510092008c03880170a4600cc0a3812d06c6084c0c980370cda4ac41478409202e1d0c341809701361d9c07683a506fa06cc1fb834b01b20f3c11c403786a219c42fc9300806712540248023004e01c4004804300b5002624a802706fe0124011807100b6124400f81fb01ca0024291836300664bac0c2868d06a21b543ee87e30e6a1bfc1498331070900ce1bf800900b617e41b58164804f003424a80490386016c34680230922007c0f782e7039e148c04880e924020d8c8e04017801a124424a846f002e18a4011801f004e02cc069803702e2097c0248335027e0d3401c40278046007c01381710065009e024805d0c52009c0dd804f069a046a013c03306a2009a019c0e900b2000a013c26704da131c0a78059033d005e3148491092a008c00f805b004e005c1aa803302a607bc0b8803985f2131a019c46f092a12440138023003e005c01982e706464de201bc0250156476a019c023003e18a405c817101ba073c012813d082e0db4181401780b6005c0044027892a001433084910046007c024800b02e203d4073809106c20584013802b03223f7c20492c301e60d0403a9425042d009e129832f087a062200bc629038604b40b882ed06a2131a005c04902e20244977400983de07fc0b880488007000c003800b0012005c013826d04c600cc57f824115a649dc028811d0e1a0a8a019c0390011005e0048017004600cc00480170046026400f8493000609b413189bb0c3611dc051807e8013034400b80090005002e00b80030016005c0ef802704c609b400b800700060dec011804b15ee26ec0368541080213241ea8051010a038457a4027804e2a4c013826714ae00dc01cc1df002d00de0bb8027802e008c013818d006726ac13381df1349009e001838d004e05ec2a0800306f60904537804102d5009e1a880070291005e00b8002800f000c00380178466121c99740078006001c005c0d10013070402f40078006032c06080c500460eac03f8009000e007c04c84930286376426b912a800f001c00185410196031401182410016021419480891c31002e24a84c90652022408b400783be012a001c003000e001424a8036800b001c017823301a2002c01c800480172fc400f849d02e2094c06e4005801608cc057800b005e06f402480051d32040c6f880d1000e000c00b801f00da14d40bf818b02ea037c1d7805a802f124402f400581a200bc0de800506c6027c9c98102801708cc068821309d1001e005823301a2084c274800b04660344109802f000e0c7c15b8016800f00bc003858f0101005e01780070b1e002c0688233063e00e406280cb06fa04046599368800f00bc00581bd01a208cc0038e99008a471401c4007842606f40038005004e3934227400b805e002c20c8017271a00ea00bc02f064e002c02b841900a200bc03b807c801700bc031832700a6005c019813900163752031c0630a7e00bc00f84570131018e017832700c5026604c826d04de2832031c01700a200bc03b80628133107c4d8408180ee005c0528ec080fb157c3538e7d01763d4a031c55f0d4e3d4a01dc02f00ee0c9c028855f0d4e02f201cc02300920c7a00bc0230192032c03b8df08007008c04080990006)) (q (ReplayFast.packedGroup 3 0xb3c00490570411006e00680030016006c00e80a1036a0c8a00fc323009a0a840c78008800f083c003820c802f007c01a81412136005a008c021002200ba011c6e90031000606180008043035c000401f811a000200ec0fb0001006e05380008033066400040179fe2000200acfb30001004e2a0800080231b94000400f89260002005c5290001002620780b480030034000802f00120c8c005805d26f205c406e804701d5002601e92f70011002e006808e800f3fbc82b80b480030034001801100ba017c1bd800f002a036c0d8800102e2099c009834d033e014429e84c70246018431486a12249000600a80db00be) (ReplayFast.packedGroup 1 0x68023002a004c00780050022002c001800d002e0064000866f000e006c00f800700260dec93b816b00ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29541 : (runProg 6 (evenMask 217) (s29541,get4 s29541 0) p29541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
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
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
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
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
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
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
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
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h60 h63 h64 h78 h79 h80 h88 h103 h108 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s29541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4076,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1031,Z5002,Z1031,Z1031⟩,⟨Z1856,(R Z5681 u103 103),Z1856,Z1856⟩,⟨Z2744,Z6795,Z2744,Z2744⟩⟩,⟨⟨(R Z190 u72 72),Z4351,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u93 Z1293 93),Z5357,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2043 8),(R Z5823 u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2942,(R (R Z7145 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z515,(R Z4508 u126 126),Z515,Z515⟩,⟨(R u60 Z1429 60),Z5464,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2313 109),Z6192,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,(R (R Z7485 u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4659,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u24 Z1620 24),Z5567,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u113 Z2521 113),Z6564,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3712,(R (R Z7769 u44 44) u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4114 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1102,Z5025,Z1102,Z1102⟩,⟨Z1924,(R Z5715 u126 126),Z1924,Z1924⟩,⟨Z2783,(R Z6838 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u78 Z291 78),Z4383,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1347,Z5385,Z1347,Z1347⟩,⟨(R Z2082 u72 72),Z5956,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2999,(R (R Z7380 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z556 79),Z4536,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1461 u124 124),(R Z5492 u126 126),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2335 45),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3500,(R (R Z7581 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z932,(R Z4715 u126 126),Z932,Z932⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5599,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6624,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3762,(R (R Z7801 u44 44) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4286,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1154 24),(R Z5052 u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1964,(R Z5741 u126 126),Z1964,Z1964⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R (R Z6868 u44 44) u64 64) u108 108),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u24 (R u8 Z367 8) 24),(R Z4415 u126 126),(R u24 (R u8 Z367 8) 24),(R u24 (R u8 Z367 8) 24)⟩,⟨Z1383,Z5420,Z1383,Z1383⟩,⟨Z2170,Z6024,Z2170,Z2170⟩,⟨(R u60 Z3056 60),(R Z7436 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z593,Z4568,Z593,Z593⟩,⟨(R u93 Z1490 93),Z5522,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6392,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3614,(R Z7696 u64 64),Z3614,Z3614⟩⟩,⟨⟨Z984,(R Z4958 u103 103),Z984,Z984⟩,⟨Z1763,(R Z5625 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2603 113),Z6680,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3821,(R (R Z7828 u44 44) u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4326,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R Z5332 u103 103),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1987,(R Z5789 u103 103),Z1987,Z1987⟩,⟨Z2869,Z6990,Z2869,Z2869⟩⟩,⟨⟨(R u78 Z486 78),Z4454,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1412,(R Z5441 u126 126),Z1412,Z1412⟩,⟨(R Z2211 u44 44),Z6108,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7461 u44 44) u80 80) u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4608,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5543 u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2491 49),Z6504,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3654,Z7730,Z3654,Z3654⟩⟩,⟨⟨(R u24 Z1002 24),Z4980,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1821,Z5656,Z1821,Z1821⟩,⟨Z2667,(R (R Z6741 u44 44) u108 108),Z2667,Z2667⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4084,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1038 u88 88),Z5006,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1865 u108 108),Z5689,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2752,Z6810,Z2752,Z2752⟩⟩,⟨⟨Z218,Z4356,Z218,Z218⟩,⟨Z1310,Z5364,Z1310,Z1310⟩,⟨(R u8 Z2048 8),(R (R Z5830 u103 103) u126 126),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u60 Z2950 60),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z541,Z4518,Z541,Z541⟩,⟨(R u60 Z1433 60),Z5469,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2318 109),Z6224,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3395,(R (R Z7494 u44 44) u108 108),Z3395,Z3395⟩⟩,⟨⟨Z904,(R Z4668 u126 126),Z904,Z904⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5575 u126 126),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),(R (R Z6576 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3721,(R (R Z7776 u44 44) u108 108),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4258,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R Z5031 u103 103),Z1114,Z1114⟩,⟨Z1940,Z5720,Z1940,Z1940⟩,⟨Z2787,Z6842,Z2787,Z2787⟩⟩,⟨⟨Z300,(R Z4390 u103 103),Z300,Z300⟩,⟨Z1354,(R Z5393 u103 103),Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z5976,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7405 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z566,(R Z4545 u126 126),Z566,Z566⟩,⟨(R Z1465 u124 124),Z5499,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6340 u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3545,(R (R Z7605 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨Z958,Z4940,Z958,Z958⟩,⟨Z1725,Z5603,Z1725,Z1725⟩,⟨Z2574,(R (R Z6636 u44 44) u108 108),Z2574,Z2574⟩,⟨Z3767,Z7808,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4296,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1190,Z5316,Z1190,Z1190⟩,⟨Z1969,(R Z5753 u103 103),Z1969,Z1969⟩,⟨Z2841,Z6881,Z2841,Z2841⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4427,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1388,Z5425,Z1388,Z1388⟩,⟨Z2181,Z6052,Z2181,Z2181⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7441 u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4583 u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1497 93),Z5526,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2457 u44 44),Z6412,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3618,Z7703,Z3618,Z3618⟩⟩,⟨⟨Z989,Z4962,Z989,Z989⟩,⟨Z1787,(R (R Z5630 u103 103) u126 126),Z1787,Z1787⟩,⟨(R u113 Z2613 113),(R Z6700 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3854,(R (R (R Z7832 u44 44) u64 64) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4331,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1216 24),Z5336,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1999,(R (R Z5794 u103 103) u126 126),Z1999,Z1999⟩,⟨Z2877,(R Z7035 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z492 78),(R Z4464 u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u60 Z1417 60),Z5448,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2237 u108 108),Z6132,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7466 u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R Z4623 u103 103),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u29 Z1555 29),(R Z5549 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z6520,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3674,(R (R Z7734 u44 44) u108 108),Z3674,Z3674⟩⟩,⟨⟨(R u24 Z1006 24),Z4985,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1828,(R Z5661 u126 126),Z1828,Z1828⟩,⟨(R Z2678 u124 124),Z6776,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4092 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z5012,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1869 u108 108),(R Z5696 u126 126),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2757,Z6816,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z232 65),Z4370,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,Z5369,Z1327,Z1327⟩,⟨Z2068,Z5843,Z2068,Z2068⟩,⟨(R u60 Z2962 60),(R (R Z7276 u44 44) u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4523 u103 103),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1444,Z5476,Z1444,Z1444⟩,⟨(R u109 Z2323 109),(R Z6293 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3437,(R Z7538 u64 64),Z3437,Z3437⟩⟩,⟨⟨Z920,Z4680,Z920,Z920⟩,⟨(R (R Z1657 u80 80) u88 88),Z5587,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z6592,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3737,(R (R Z7780 u44 44) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4266,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),Z5037,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1947,(R Z5727 u103 103),Z1947,Z1947⟩,⟨(R u63 Z2804 63),(R Z6855 u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4399,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1358,(R Z5401 u126 126),Z1358,Z1358⟩,⟨Z2144,Z5996,Z2144,Z2144⟩,⟨Z3045,(R Z7412 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z573,Z4554,Z573,Z573⟩,⟨(R u29 Z1473 29),Z5511,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,Z6352,Z2382,Z2382⟩,⟨Z3563,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3563,Z3563⟩⟩,⟨⟨Z967,Z4948,Z967,Z967⟩,⟨Z1749,(R Z5609 u103 103),Z1749,Z1749⟩,⟨(R u49 Z2578 49),(R (R Z6648 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3795,(R Z7816 u64 64),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4308 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1197 u88 88),Z5321,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1973,(R Z5763 u103 103),Z1973,Z1973⟩,⟨(R u24 Z2847 24),(R Z6932 u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u65 Z440 65),Z4436,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,Z5431,Z1395,Z1395⟩,⟨(R Z2185 u108 108),Z6072,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R (R Z7446 u44 44) u80 80) u108 108),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4595,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1504 29),Z5532,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2461 u44 44) u64 64),Z6428,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3633,Z7709,Z3633,Z3633⟩⟩,⟨⟨Z993,Z4970,Z993,Z993⟩,⟨Z1799,(R Z5636 u126 126),Z1799,Z1799⟩,⟨(R u113 Z2617 113),(R Z6708 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3861,Z7849,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z165,(R Z4338 u103 103),Z165,Z165⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5342,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2032,Z5802,Z2032,Z2032⟩,⟨(R Z2888 u88 88),(R Z7078 u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z499,Z4480,Z499,Z499⟩,⟨Z1421,Z5454,Z1421,Z1421⟩,⟨Z2241,Z6148,Z2241,Z2241⟩,⟨Z3318,(R (R (R Z7471 u44 44) u80 80) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u8 Z794 8),(R Z4631 u103 103),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5555,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2512 113),Z6536,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3682,Z7742,Z3682,Z3682⟩⟩,⟨⟨Z1017,Z4991,Z1017,Z1017⟩,⟨Z1837,Z5668,Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R Z6782 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4103,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),(R Z5021 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1879 45),Z5708,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2773,(R (R Z6832 u44 44) u108 108),Z2773,Z2773⟩⟩,⟨⟨(R u8 Z263 8),Z4376,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1335,Z5378,Z1335,Z1335⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5858 u126 126),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7305 u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z550 79),Z4531,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1451,(R Z5483 u103 103),Z1451,Z1451⟩,⟨(R u45 Z2330 45),(R Z6312 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3491,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z924,(R Z4702 u126 126),Z924,Z924⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5593,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z6608,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3758,(R (R Z7797 u44 44) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4276,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1146,Z5043,Z1146,Z1146⟩,⟨Z1957,Z5733,Z1957,Z1957⟩,⟨Z2820,(R Z6862 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u24 (R u8 Z361 8) 24),Z4406,(R u24 (R u8 Z361 8) 24),(R u24 (R u8 Z361 8) 24)⟩,⟨Z1369,Z5408,Z1369,Z1369⟩,⟨(R Z2158 u44 44),Z6008,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3049 u124 124),(R Z7420 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z582,(R Z4559 u103 103),Z582,Z582⟩,⟨(R u93 Z1485 93),Z5515,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2393 45),(R (R Z6376 u44 44) u108 108),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3575,Z7688,Z3575,Z3575⟩⟩,⟨⟨Z979,Z4954,Z979,Z979⟩,⟨Z1759,Z5618,Z1759,Z1759⟩,⟨(R u49 Z2589 49),Z6664,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3813,(R (R Z7821 u44 44) u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4319,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5327,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1978,(R Z5772 u126 126),Z1978,Z1978⟩,⟨(R u24 Z2856 24),(R Z6943 u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u65 Z452 65),Z4444,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1408,Z5436,Z1408,Z1408⟩,⟨Z2189,Z6088,Z2189,Z2189⟩,⟨(R Z3183 u61 61),(R (R (R Z7454 u44 44) u80 80) u108 108),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u78 Z717 78),Z4603,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u93 Z1527 93),Z5536,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6444,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3644,(R (R Z7716 u44 44) u108 108),Z3644,Z3644⟩⟩,⟨⟨Z998,Z4974,Z998,Z998⟩,⟨Z1815,(R Z5645 u126 126),Z1815,Z1815⟩,⟨Z2660,Z6723,Z2660,Z2660⟩,Z3874⟩⟩,⟨⟨⟨Z183,Z4344,Z183,Z183⟩,⟨(R u93 Z1281 93),(R Z5350 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2037 8),(R Z5809 u126 126),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u113 Z2921 113),(R Z7106 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z504 78),Z4496,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1425,Z5458,Z1425,Z1425⟩,⟨(R u45 Z2301 45),Z6164,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3331,(R (R Z7478 u64 64) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4644 u103 103) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5561 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),Z6548,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3690,(R (R Z7749 u44 44) u108 108),Z3690,Z3690⟩⟩,⟨⟨Z1024,Z4996,Z1024,Z1024⟩,⟨Z1848,Z5675,Z1848,Z1848⟩,⟨Z2734,(R Z6787 u80 80),Z2734,Z2734⟩,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4078,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1035,Z5003,Z1035,Z1035⟩,⟨Z1857,(R Z5682 u103 103),Z1857,Z1857⟩,⟨Z2748,(R (R Z6799 u44 44) u108 108),Z2748,Z2748⟩⟩,⟨⟨Z191,Z4352,Z191,Z191⟩,⟨(R u93 Z1299 93),Z5358,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2044,(R Z5824 u103 103),Z2044,Z2044⟩,⟨Z2946,(R (R Z7152 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z521,Z4514,Z521,Z521⟩,⟨Z1430,(R Z5465 u103 103),Z1430,Z1430⟩,⟨(R u109 Z2314 109),Z6204,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,(R Z7486 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4660,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u24 Z1623 24),(R Z5570 u126 126),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2523 49),(R Z6568 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3716,Z7770,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4115 u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1107 24),(R Z5027 u126 126),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1930,(R Z5717 u103 103),Z1930,Z1930⟩,⟨(R Z2784 u126 126),Z6839,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z292,Z4384,Z292,Z292⟩,⟨Z1348,Z5386,Z1348,Z1348⟩,⟨(R u45 Z2084 45),Z5960,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7398 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4538,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1462 u124 124),Z5494,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2337 45),(R Z6328 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3501,Z7586,Z3501,Z3501⟩⟩,⟨⟨Z933,(R Z4716 u126 126),Z933,Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5600 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6625 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3763,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4288,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1155 24),Z5313,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1966,Z5743,Z1966,Z1966⟩,⟨(R (R Z2838 u103 103) u127 127),Z6872,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z4416 u126 126),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1384,Z5421,Z1384,Z1384⟩,⟨Z2171,(R Z6028 u64 64),Z2171,Z2171⟩,⟨(R u60 Z3061 60),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z594,Z4571,Z594,Z594⟩,⟨(R u93 Z1492 93),Z5523,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6396,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3615,Z7697,Z3615,Z3615⟩⟩,⟨⟨Z985,Z4959,Z985,Z985⟩,⟨Z1765,(R Z5626 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R Z6688 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3824,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4327,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5333,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1989,(R Z5790 u103 103),Z1989,Z1989⟩,⟨Z2871,(R (R Z6994 u44 44) u108 108),Z2871,Z2871⟩⟩,⟨⟨Z488,Z4456,Z488,Z488⟩,⟨Z1413,Z5443,Z1413,Z1413⟩,⟨(R Z2212 u44 44),Z6116,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7463 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4614 u126 126),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5544,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2505 49),(R (R Z6508 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3656,(R Z7731 u64 64),Z3656,Z3656⟩⟩,⟨⟨Z1003,Z4982,Z1003,Z1003⟩,⟨Z1822,Z5657,Z1822,Z1822⟩,⟨Z2673,Z6745,Z2673,Z2673⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4087,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1039,Z5007,Z1039,Z1039⟩,⟨(R Z1866 u108 108),(R Z5691 u126 126),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2753,(R (R Z6811 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z221 65),(R Z4362 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,Z5366,Z1321,Z1321⟩,⟨(R u8 Z2050 8),(R (R Z5833 u103 103) u126 126),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u60 Z2958 60),(R Z7199 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z542,Z4519,Z542,Z542⟩,⟨Z1440,(R Z5471 u126 126),Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z6256,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3399,(R Z7521 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z905,Z4675,Z905,Z905⟩,⟨(R Z1654 u88 88),Z5577,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2528 49),Z6580,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3722,(R (R Z7777 u44 44) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4260,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1131,(R Z5032 u103 103),Z1131,Z1131⟩,⟨Z1943,(R Z5723 u126 126),Z1943,Z1943⟩,⟨(R u63 Z2795 63),Z6848,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4392 u103 103),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1355,(R (R Z5395 u103 103) u126 126),Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z5980,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3009 60),(R Z7406 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z567,(R Z4546 u126 126),Z567,Z567⟩,⟨(R u29 Z1468 29),(R Z5501 u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2360 109),(R Z6344 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3546,(R Z7611 u64 64),Z3546,Z3546⟩⟩,⟨⟨Z959,Z4941,Z959,Z959⟩,⟨Z1733,Z5604,Z1733,Z1733⟩,⟨Z2575,(R (R Z6640 u44 44) u108 108),Z2575,Z2575⟩,⟨Z3774,(R Z7811 u64 64),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4300,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1193,Z5317,Z1193,Z1193⟩,⟨Z1970,Z5757,Z1970,Z1970⟩,⟨Z2843,(R Z6882 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u24 (R u8 Z373 8) 24),Z4428,(R u24 (R u8 Z373 8) 24),(R u24 (R u8 Z373 8) 24)⟩,⟨Z1389,Z5426,Z1389,Z1389⟩,⟨Z2182,Z6060,Z2182,Z2182⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7442 u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4584 u126 126),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5527,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6416,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3619,(R Z7704 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u24 Z990 24),(R Z4964 u126 126),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1788,Z5632,Z1788,Z1788⟩,⟨(R u113 Z2614 113),Z6701,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3858,Z7834,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z141,Z4332,Z141,Z141⟩,⟨(R u24 (R u8 Z1217 8) 24),(R Z5338 u126 126),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2001,Z5796,Z2001,Z2001⟩,⟨Z2878,(R Z7069 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z496 78),Z4471,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1418,Z5449,Z1418,Z1418⟩,⟨(R Z2238 u108 108),Z6136,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7467 u64 64) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R Z4624 u103 103),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5551 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2509 113),Z6524,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3675,Z7735,Z3675,Z3675⟩⟩,⟨⟨(R u24 Z1007 24),Z4986,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1830,Z5663,Z1830,Z1830⟩,⟨(R Z2679 u124 124),Z6777,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4095,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z5014,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1870 u108 108),Z5698,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2763,Z6829,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z233 65),Z4372,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1329,(R Z5371 u126 126),Z1329,Z1329⟩,⟨Z2070,(R Z5845 u126 126),Z2070,Z2070⟩,⟨Z2965,Z7290,Z2965,Z2965⟩⟩,⟨⟨Z546,(R Z4524 u103 103),Z546,Z546⟩,⟨Z1445,Z5477,Z1445,Z1445⟩,⟨(R u109 Z2325 109),(R Z6296 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3439,(R (R Z7539 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨Z921,(R Z4687 u126 126),Z921,Z921⟩,⟨(R (R Z1658 u80 80) u88 88),Z5588,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z6596,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3739,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4268,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1143 u88 88),Z5038,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1948,(R Z5728 u103 103),Z1948,Z1948⟩,⟨(R u63 Z2807 63),(R (R Z6856 u44 44) u108 108),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4402,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1359,Z5403,Z1359,Z1359⟩,⟨Z2145,Z6000,Z2145,Z2145⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7415 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z576,Z4555,Z576,Z576⟩,⟨(R u29 Z1475 29),Z5512,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2383 45),Z6360,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3564,(R Z7629 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z968,(R Z4950 u126 126),Z968,Z968⟩,⟨Z1750,Z5612,Z1750,Z1750⟩,⟨(R u49 Z2579 49),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3799,(R Z7817 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4314,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1198 u88 88),Z5322,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1974,(R Z5764 u103 103),Z1974,Z1974⟩,⟨(R u24 Z2850 24),(R Z6933 u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4439 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,Z5432,Z1396,Z1396⟩,⟨(R Z2186 u108 108),(R (R Z6076 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7450 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4596,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1505 29),Z5533,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2469,Z6432,Z2469,Z2469⟩,⟨Z3635,Z7710,Z3635,Z3635⟩⟩,⟨⟨(R u24 Z995 24),(R Z4971 u103 103),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1812 u103 103),Z5638,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2626,(R Z6712 u64 64),Z2626,Z2626⟩,⟨Z3866,(R Z7850 u64 64),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z175,(R Z4339 u103 103),Z175,Z175⟩,⟨(R u24 Z1223 24),Z5343,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u8 Z2034 8),Z5803,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R Z2889 u88 88),(R Z7080 u80 80),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z501,(R Z4483 u103 103),Z501,Z501⟩,⟨(R u60 Z1422 60),Z5455,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2297 45),Z6152,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3319,(R (R (R Z7472 u44 44) u80 80) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u8 Z795 8),(R Z4635 u103 103),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u93 Z1580 93),(R Z5557 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),Z6540,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3683,Z7743,Z3683,Z3683⟩⟩,⟨⟨Z1018,Z4992,Z1018,Z1018⟩,⟨(R Z1840 u44 44),(R Z5670 u126 126),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2713 113),(R Z6784 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4104,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z5022,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),(R Z5709 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2776,Z6833,Z2776,Z2776⟩⟩,⟨⟨(R u78 Z281 78),Z4378,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1336,(R Z5380 u126 126),Z1336,Z1336⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5864 u126 126),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2996 u124 124),(R (R Z7306 u64 64) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4532,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1453,(R (R Z5486 u103 103) u126 126),Z1453,Z1453⟩,⟨(R u45 Z2331 45),(R Z6316 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3495,Z7552,Z3495,Z3495⟩⟩,⟨⟨Z926,(R Z4703 u126 126),Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5594,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6612,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3759,(R (R Z7798 u44 44) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4277,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1147 u88 88),(R Z5045 u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1960,(R Z5736 u126 126),Z1960,Z1960⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z6863 u44 44) u108 108),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4407,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1380,(R Z5410 u126 126),Z1380,Z1380⟩,⟨(R Z2159 u44 44),Z6012,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7421 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4560 u103 103),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1486 93),Z5516,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6380,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3591,Z7689,Z3591,Z3591⟩⟩,⟨⟨Z980,Z4955,Z980,Z980⟩,⟨Z1760,Z5619,Z1760,Z1760⟩,⟨(R u49 Z2590 49),Z6668,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3816,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4320,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1206 24),Z5329,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1982,Z5774,Z1982,Z1982⟩,⟨(R u24 Z2859 24),Z6983,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z455 u77 77),Z4447,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1409,Z5437,Z1409,Z1409⟩,⟨Z2203,Z6092,Z2203,Z2203⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7458 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4604,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1528 93),Z5537,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2485 u80 80),(R Z6448 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3645,(R (R (R Z7717 u44 44) u64 64) u108 108),Z3645,Z3645⟩⟩,⟨⟨Z999,Z4975,Z999,Z999⟩,⟨(R Z1817 u103 103),Z5653,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2661,(R Z6733 u80 80),Z2661,Z2661⟩,Z3875⟩⟩,⟨⟨⟨Z187,Z4346,Z187,Z187⟩,⟨(R u93 Z1286 93),Z5352,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2038,(R Z5817 u103 103),Z2038,Z2038⟩,⟨(R u113 Z2928 113),Z7120,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z505,Z4498,Z505,Z505⟩,⟨(R u60 Z1426 60),Z5459,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2302 45),(R Z6168 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3333,(R Z7480 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4651,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5562 u103 103),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2517 113),Z6552,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3707,(R (R Z7750 u44 44) u108 108),Z3707,Z3707⟩⟩,⟨⟨Z1025,Z4997,Z1025,Z1025⟩,⟨Z1850,Z5676,Z1850,Z1850⟩,⟨Z2736,(R Z6791 u80 80),Z2736,Z2736⟩,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4079,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1036 u88 88),(R Z5004 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1860,(R Z5683 u103 103),Z1860,Z1860⟩,⟨Z2749,Z6800,Z2749,Z2749⟩⟩,⟨⟨(R Z192 u72 72),Z4354,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1304,(R Z5361 u126 126),Z1304,Z1304⟩,⟨(R u8 Z2045 8),(R (R Z5826 u103 103) u126 126),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u60 Z2947 60),(R (R Z7156 u44 44) u108 108),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z522,Z4515,Z522,Z522⟩,⟨(R u60 Z1431 60),Z5466,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2315 109),(R (R Z6208 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,(R (R Z7487 u64 64) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z883,(R Z4666 u126 126),Z883,Z883⟩,⟨(R Z1629 u64 64),Z5572,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2524 49),Z6572,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3718,Z7771,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4116 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1108 24),(R Z5029 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1936,Z5718,Z1936,Z1936⟩,⟨(R Z2785 u126 126),Z6840,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z293 78),Z4386,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1349,(R Z5388 u126 126),Z1349,Z1349⟩,⟨(R u109 Z2110 109),Z5964,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7400 u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z562,Z4539,Z562,Z562⟩,⟨(R Z1463 u124 124),Z5495,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2356 109),(R Z6332 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3505,(R (R Z7590 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z934,Z4937,Z934,Z934⟩,⟨Z1712,Z5601,Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R Z6628 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3764,Z7803,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4292,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1158 24),Z5314,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1967,(R Z5745 u126 126),Z1967,Z1967⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6877 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u24 (R u8 Z370 8) 24),Z4424,(R u24 (R u8 Z370 8) 24),(R u24 (R u8 Z370 8) 24)⟩,⟨Z1385,Z5422,Z1385,Z1385⟩,⟨Z2179,Z6036,Z2179,Z2179⟩,⟨(R u60 Z3067 60),(R Z7438 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z599,Z4574,Z599,Z599⟩,⟨(R u93 Z1493 93),(R Z5524 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,(R Z6400 u64 64),Z2435,Z2435⟩,⟨Z3616,(R (R Z7698 u44 44) u108 108),Z3616,Z3616⟩⟩,⟨⟨Z986,Z4960,Z986,Z986⟩,⟨Z1770,(R Z5627 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2605 113),Z6692,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3825,(R (R Z7830 u44 44) u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4328,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1214 24),Z5334,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1996,(R Z5791 u103 103),Z1996,Z1996⟩,⟨Z2872,(R (R Z7002 u44 44) u108 108),Z2872,Z2872⟩⟩,⟨⟨Z489,(R Z4462 u126 126),Z489,Z489⟩,⟨Z1414,Z5444,Z1414,Z1414⟩,⟨Z2235,Z6120,Z2235,Z2235⟩,⟨Z3310,(R Z7464 u80 80),Z3310,Z3310⟩⟩,⟨⟨(R u79 Z768 79),(R Z4615 u126 126),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨Z1553,Z5546,Z1553,Z1553⟩,⟨(R u113 Z2506 113),Z6512,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3671,(R Z7732 u64 64),Z3671,Z3671⟩⟩,⟨⟨Z1004,(R Z4983 u103 103),Z1004,Z1004⟩,⟨Z1824,Z5658,Z1824,Z1824⟩,⟨(R Z2675 u124 124),(R (R Z6757 u44 44) u108 108),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4088,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1040 u88 88),Z5008,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1867,Z5693,Z1867,Z1867⟩,⟨Z2754,Z6812,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z226 65),(R Z4363 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1322,Z5367,Z1322,Z1322⟩,⟨Z2051,Z5838,Z2051,Z2051⟩,⟨(R u60 Z2959 60),(R (R Z7241 u44 44) u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u79 Z543 79),Z4520,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1441,(R Z5473 u103 103),Z1441,Z1441⟩,⟨(R u109 Z2320 109),Z6260,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3433,(R (R Z7524 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨Z906,Z4676,Z906,Z906⟩,⟨(R Z1655 u80 80),(R Z5579 u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2529 49),Z6584,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3733,(R (R Z7778 u44 44) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4262,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,(R (R Z5034 u103 103) u126 126),Z1140,Z1140⟩,⟨Z1945,(R Z5725 u103 103),Z1945,Z1945⟩,⟨(R u63 Z2796 63),(R (R Z6849 u44 44) u108 108),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4394,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1356,Z5398,Z1356,Z1356⟩,⟨(R u109 Z2128 109),Z5988,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 Z3012 63),(R Z7408 u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z570,(R Z4547 u126 126),Z570,Z570⟩,⟨(R u29 Z1469 29),Z5509,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6345 u64 64) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3547,(R (R Z7612 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z960,Z4946,Z960,Z960⟩,⟨Z1735,(R Z5606 u126 126),Z1735,Z1735⟩,⟨(R u49 Z2576 49),(R (R Z6644 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3793,(R Z7814 u64 64),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4305 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1195 u88 88),(R Z5319 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1971,(R Z5759 u126 126),Z1971,Z1971⟩,⟨(R u24 Z2844 24),(R Z6883 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u8 Z375 8),Z4432,(R u8 Z375 8),(R u8 Z375 8)⟩,⟨Z1391,Z5427,Z1391,Z1391⟩,⟨(R Z2183 u108 108),Z6064,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7443 u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4591 u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),Z5528,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2459 u64 64),Z6420,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3620,(R (R Z7705 u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z991,Z4966,Z991,Z991⟩,⟨Z1789,Z5633,Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z6704,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3859,(R Z7845 u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4334,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5340,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2003,Z5797,Z2003,Z2003⟩,⟨Z2880,(R Z7074 u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u78 Z497 78),Z4472,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1419,Z5450,Z1419,Z1419⟩,⟨(R Z2239 u108 108),Z6140,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R (R Z7468 u44 44) u80 80) u108 108),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R Z4627 u103 103),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1564 29),Z5552,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z6528,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3677,(R Z7740 u64 64),Z3677,Z3677⟩⟩,⟨⟨(R u24 Z1008 24),Z4987,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1831,Z5665,Z1831,Z1831⟩,⟨(R Z2680 u124 124),(R Z6779 u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4099,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z5016,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1871,(R Z5700 u126 126),Z1871,Z1871⟩,⟨Z2764,Z6830,Z2764,Z2764⟩⟩,⟨⟨(R Z244 u77 77),Z4374,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1330,Z5373,Z1330,Z1330⟩,⟨Z2073,Z5853,Z2073,Z2073⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7291 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z547,Z4527,Z547,Z547⟩,⟨Z1447,(R Z5481 u103 103),Z1447,Z1447⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6300 u80 80),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3488,(R (R Z7546 u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z922,Z4694,Z922,Z922⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5589,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6600 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3741,(R Z7790 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4270,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1144 u88 88),(R Z5040 u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1949,(R (R Z5730 u103 103) u126 126),Z1949,Z1949⟩,⟨Z2810,Z6857,Z2810,Z2810⟩⟩,⟨⟨(R u8 Z358 8),Z4403,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1360,Z5404,Z1360,Z1360⟩,⟨Z2156,(R (R Z6001 u44 44) u108 108),Z2156,Z2156⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7416 u44 44) u80 80) u108 108),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z577,Z4556,Z577,Z577⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5513 u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2384 45),Z6364,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3566,Z7630,Z3566,Z3566⟩⟩,⟨⟨Z969,Z4952,Z969,Z969⟩,⟨Z1751,Z5613,Z1751,Z1751⟩,⟨(R u49 Z2587 49),Z6656,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3810,(R (R Z7818 u44 44) u108 108),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4316,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1199 u88 88),Z5323,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1975,(R (R Z5766 u103 103) u126 126),Z1975,Z1975⟩,⟨Z2852,(R Z6935 u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z446 65),(R Z4440 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,Z5433,Z1406,Z1406⟩,⟨Z2187,Z6080,Z2187,Z2187⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7452 u64 64) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z714 78),Z4599,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1507 29),(R Z5534 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2475,Z6436,Z2475,Z2475⟩,⟨Z3639,(R Z7711 u64 64),Z3639,Z3639⟩⟩,⟨⟨(R u24 Z996 24),Z4972,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1813 u103 103),(R Z5641 u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2628,(R Z6716 u80 80),Z2628,Z2628⟩,Z3868⟩⟩,⟨⟨⟨Z177,(R Z4340 u103 103),Z177,Z177⟩,⟨Z1254,Z5347,Z1254,Z1254⟩,⟨Z2035,(R Z5805 u126 126),Z2035,Z2035⟩,⟨(R Z2891 u88 88),(R (R Z7081 u64 64) u80 80),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4484 u103 103),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u60 Z1423 60),(R Z5456 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2298 45),Z6156,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3320,(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z796,(R Z4636 u103 103),Z796,Z796⟩,⟨(R u93 Z1581 93),(R Z5559 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),(R (R Z6541 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3684,(R Z7747 u64 64),Z3684,Z3684⟩⟩,⟨⟨Z1019,Z4993,Z1019,Z1019⟩,⟨Z1845,(R Z5672 u103 103),Z1845,Z1845⟩,⟨(R u113 Z2719 113),(R Z6785 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4107,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,Z5023,Z1091,Z1091⟩,⟨(R u109 Z1906 109),Z5712,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2781 u126 126),Z6835,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u78 Z282 78),Z4379,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1344,(R Z5382 u103 103),Z1344,Z1344⟩,⟨(R (R Z2080 u72 72) u103 103),Z5910,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2997 u126 126),(R (R Z7363 u44 44) u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z554,Z4534,Z554,Z554⟩,⟨Z1456,Z5488,Z1456,Z1456⟩,⟨(R u45 Z2332 45),(R Z6320 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3496,Z7564,Z3496,Z3496⟩⟩,⟨⟨Z927,(R Z4704 u126 126),Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5596 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z6616,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3760,(R (R Z7799 u44 44) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4280,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,Z5047,Z1148,Z1148⟩,⟨Z1962,Z5738,Z1962,Z1962⟩,⟨(R Z2835 u127 127),(R (R Z6866 u44 44) u108 108),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4408,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1381,Z5418,Z1381,Z1381⟩,⟨(R Z2160 u44 44),Z6016,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z3051 u127 127),(R (R Z7422 u64 64) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4563,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u93 Z1488 93),(R Z5519 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6384,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3596,(R (R Z7690 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z981,Z4956,Z981,Z981⟩,⟨Z1761,Z5620,Z1761,Z1761⟩,⟨(R u49 Z2591 49),(R Z6672 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3817,(R (R Z7825 u44 44) u108 108),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4322,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5330,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1983,(R Z5781 u126 126),Z1983,Z1983⟩,⟨Z2867,Z6984,Z2867,Z2867⟩⟩,⟨⟨Z459,Z4451,Z459,Z459⟩,⟨Z1410,Z5438,Z1410,Z1410⟩,⟨Z2209,Z6096,Z2209,Z2209⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7459 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4606,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5538,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6496,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3649,Z7721,Z3649,Z3649⟩⟩,⟨⟨(R u24 Z1000 24),(R Z4977 u126 126),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1818,Z5654,Z1818,Z1818⟩,⟨Z2664,Z6737,Z2664,Z2664⟩,Z3876⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4347,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u93 Z1287 93),Z5354,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2039 8),(R Z5818 u103 103),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u113 Z2933 113),Z7126,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z509,Z4500,Z509,Z509⟩,⟨Z1427,Z5460,Z1427,Z1427⟩,⟨(R u45 Z2306 45),Z6180,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3335,(R (R Z7482 u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4655,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5564 u103 103) u126 126),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2518 113),Z6556,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3708,(R (R Z7752 u44 44) u108 108),Z3708,Z3708⟩⟩,⟨⟨Z1029,Z4998,Z1029,Z1029⟩,⟨Z1851,(R Z5678 u126 126),Z1851,Z1851⟩,⟨Z2742,(R (R Z6792 u64 64) u80 80),Z2742,Z2742⟩,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4080,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1037 u88 88),Z5005,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1863,(R (R Z5685 u103 103) u126 126),Z1863,Z1863⟩,⟨Z2750,Z6807,Z2750,Z2750⟩⟩,⟨⟨(R Z193 u72 72),Z4355,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1307,Z5363,Z1307,Z1307⟩,⟨(R u8 Z2046 8),(R Z5828 u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u60 Z2949 60),(R Z7169 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u79 Z539 79),Z4516,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u60 Z1432 60),Z5467,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2316 109),Z6216,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3368,(R (R Z7488 u64 64) u80 80),Z3368,Z3368⟩⟩,⟨⟨Z894,(R Z4667 u126 126),Z894,Z894⟩,⟨Z1639,Z5573,Z1639,Z1639⟩,⟨(R u49 Z2525 49),(R (R Z6573 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3719,(R Z7775 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4254,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1111 24),(R Z5030 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1937,Z5719,Z1937,Z1937⟩,⟨(R Z2786 u126 126),(R (R Z6841 u44 44) u108 108),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z296 u72 72),Z4388,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1353,(R Z5392 u103 103),Z1353,Z1353⟩,⟨(R u109 Z2116 109),(R Z5972 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z565,Z4540,Z565,Z565⟩,⟨(R Z1464 u124 124),(R Z5497 u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2357 109),(R Z6336 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3506,(R (R Z7598 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z936,Z4939,Z936,Z936⟩,⟨Z1723,Z5602,Z1723,Z1723⟩,⟨(R u113 Z2558 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3765,(R Z7807 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z88,Z4294,Z88,Z88⟩,⟨Z1186,Z5315,Z1186,Z1186⟩,⟨Z1968,(R Z5748 u126 126),Z1968,Z1968⟩,⟨Z2840,(R Z6880 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z371 8),Z4426,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1386,Z5424,Z1386,Z1386⟩,⟨Z2180,Z6048,Z2180,Z2180⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7439 u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z605,Z4576,Z605,Z605⟩,⟨(R u93 Z1495 93),Z5525,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6408,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3617,Z7699,Z3617,Z3617⟩⟩,⟨⟨Z988,Z4961,Z988,Z988⟩,⟨Z1786,(R Z5628 u103 103),Z1786,Z1786⟩,⟨(R u113 Z2612 113),Z6696,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3830,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4330,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5335,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1998,(R Z5792 u103 103),Z1998,Z1998⟩,⟨Z2874,(R (R Z7009 u44 44) u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u78 Z491 78),(R Z4463 u126 126),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1416,Z5447,Z1416,Z1416⟩,⟨(R Z2236 u108 108),Z6128,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z7465 u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4616 u126 126),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1554 29),Z5547,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),Z6516,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3672,Z7733,Z3672,Z3672⟩⟩,⟨⟨Z1005,Z4984,Z1005,Z1005⟩,⟨Z1825,Z5659,Z1825,Z1825⟩,⟨(R Z2676 u124 124),(R Z6764 u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4091 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1041 u88 88),(R Z5010 u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1868 u108 108),Z5694,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2755,Z6815,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z227 65),(R Z4364 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1323,Z5368,Z1323,Z1323⟩,⟨Z2067,(R Z5841 u126 126),Z2067,Z2067⟩,⟨(R u60 Z2961 60),(R (R Z7275 u44 44) u108 108),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4522 u103 103),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1442,Z5474,Z1442,Z1442⟩,⟨(R u109 Z2322 109),(R (R Z6268 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,(R (R Z7532 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z907,Z4679,Z907,Z907⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5582 u126 126),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),Z6588,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3735,(R (R Z7779 u44 44) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4264,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1141,Z5036,Z1141,Z1141⟩,⟨Z1946,(R Z5726 u103 103),Z1946,Z1946⟩,⟨(R u63 Z2801 63),Z6850,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4395,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1357,Z5399,Z1357,Z1357⟩,⟨Z2136,Z5992,Z2136,Z2136⟩,⟨(R u63 Z3018 63),(R Z7409 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z571,(R Z4548 u126 126),Z571,Z571⟩,⟨(R u29 Z1471 29),Z5510,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6348 u64 64) u80 80),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3551,(R (R Z7616 u44 44) u108 108),Z3551,Z3551⟩⟩,⟨⟨Z962,Z4947,Z962,Z962⟩,⟨Z1736,Z5608,Z1736,Z1736⟩,⟨(R u49 Z2577 49),(R (R Z6645 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3794,Z7815,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4306 u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1196 u88 88),Z5320,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1972,(R Z5761 u103 103),Z1972,Z1972⟩,⟨Z2846,(R Z6886 u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z434 65),Z4435,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R Z5429 u126 126),Z1394,Z1394⟩,⟨(R Z2184 u108 108),Z6068,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7445 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4592 u103 103),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),(R Z5530 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z6424 u44 44) u108 108),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3632,Z7706,Z3632,Z3632⟩⟩,⟨⟨Z992,Z4968,Z992,Z992⟩,⟨Z1791,Z5634,Z1791,Z1791⟩,⟨(R u113 Z2616 113),(R Z6705 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3860,(R Z7847 u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4336,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5341,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2030,(R Z5800 u126 126),Z2030,Z2030⟩,⟨Z2883,(R (R (R Z7075 u44 44) u80 80) u108 108),Z2883,Z2883⟩⟩,⟨⟨(R u78 Z498 78),Z4476,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u60 Z1420 60),(R Z5452 u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2240 u108 108),(R (R Z6144 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R (R Z7470 u44 44) u80 80) u108 108),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4628 u103 103),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5554,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2511 113),(R Z6532 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3680,(R (R Z7741 u44 44) u108 108),Z3680,Z3680⟩⟩,⟨⟨Z1009,(R Z4989 u126 126),Z1009,Z1009⟩,⟨Z1834,Z5667,Z1834,Z1834⟩,⟨(R u49 Z2682 49),(R Z6780 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4102,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),(R Z5019 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1873 45),(R Z5703 u126 126),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2772,Z6831,Z2772,Z2772⟩⟩,⟨⟨Z247,Z4375,Z247,Z247⟩,⟨Z1333,Z5375,Z1333,Z1333⟩,⟨(R Z2077 u103 103),(R Z5855 u126 126),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R Z7300 u44 44) u80 80) u108 108),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z548,Z4528,Z548,Z548⟩,⟨Z1450,(R Z5482 u103 103),Z1450,Z1450⟩,⟨Z2329,(R Z6308 u80 80),Z2329,Z2329⟩,⟨Z3489,(R (R Z7550 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z923,Z4696,Z923,Z923⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5592,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z6604 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3756,Z7794,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4272,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1145 u88 88),Z5042,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1950,Z5732,Z1950,Z1950⟩,⟨Z2817,Z6858,Z2817,Z2817⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4404,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1368,(R Z5406 u126 126),Z1368,Z1368⟩,⟨(R Z2157 u44 44),(R (R Z6004 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7417 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z579,(R Z4558 u103 103),Z579,Z579⟩,⟨(R u93 Z1484 93),Z5514,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6368,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3574,(R Z7631 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z970,Z4953,Z970,Z970⟩,⟨Z1753,(R Z5617 u103 103),Z1753,Z1753⟩,⟨(R u49 Z2588 49),Z6660,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3811,(R (R Z7819 u44 44) u108 108),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4318,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1200,(R Z5325 u126 126),Z1200,Z1200⟩,⟨Z1976,Z5769,Z1976,Z1976⟩,⟨(R u24 Z2853 24),(R Z6938 u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u65 Z447 65),Z4442,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,(R Z5435 u103 103),Z1407,Z1407⟩,⟨(R Z2188 u108 108),Z6084,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7453 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z715 78),Z4602,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u29 Z1509 29),Z5535,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6440,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3642,(R (R Z7712 u44 44) u108 108),Z3642,Z3642⟩⟩,⟨⟨Z997,Z4973,Z997,Z997⟩,⟨(R Z1814 u103 103),Z5643,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2651,Z6720,Z2651,Z2651⟩,Z3873⟩⟩,⟨⟨⟨Z181,Z4343,Z181,Z181⟩,⟨(R u29 Z1255 29),Z5348,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2036,Z5807,Z2036,Z2036⟩,⟨(R Z2892 u88 88),Z7099,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u78 Z503 78),Z4492,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1424,Z5457,Z1424,Z1424⟩,⟨(R u45 Z2299 45),Z6160,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,(R Z7476 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u8 Z797 8),(R (R Z4643 u103 103) u126 126),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5560 u103 103),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2515 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3686,(R (R Z7748 u44 44) u108 108),Z3686,Z3686⟩⟩,⟨⟨Z1023,(R Z4994 u103 103),Z1023,Z1023⟩,⟨Z1847,Z5674,Z1847,Z1847⟩,⟨(R u113 Z2720 113),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4108,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,Z5024,Z1095,Z1095⟩,⟨(R Z1920 u103 103),Z5713,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2782 u126 126),Z6836,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 Z290 78),Z4382,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1345,Z5383,Z1345,Z1345⟩,⟨(R (R Z2081 u72 72) u103 103),Z5942,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7370 u44 44) u108 108),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z555 79),Z4535,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1460,Z5489,Z1460,Z1460⟩,⟨(R u45 Z2334 45),(R (R (R Z6321 u44 44) u80 80) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3498,(R Z7565 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z930,(R Z4714 u126 126),Z930,Z930⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5598,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z6620,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3761,(R (R Z7800 u44 44) u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4284 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1149 24),(R Z5049 u126 126),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1963,Z5739,Z1963,Z1963⟩,⟨(R Z2836 u103 103),(R (R Z6867 u44 44) u108 108),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4414 u126 126),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1382,Z5419,Z1382,Z1382⟩,⟨(R Z2162 u44 44),Z6020,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z3054 60),(R Z7435 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z591 u44 44),Z4564,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1489 93),Z5521,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),Z6388,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3613,Z7694,Z3613,Z3613⟩⟩,⟨⟨Z983,Z4957,Z983,Z983⟩,⟨Z1762,(R Z5623 u126 126),Z1762,Z1762⟩,⟨(R u113 Z2602 113),Z6676,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3820,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4324,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5331,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1984,(R Z5784 u126 126),Z1984,Z1984⟩,⟨Z2868,Z6986,Z2868,Z2868⟩⟩,⟨⟨Z475,Z4452,Z475,Z475⟩,⟨Z1411,Z5439,Z1411,Z1411⟩,⟨(R Z2210 u44 44),(R Z6100 u64 64),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7460 u64 64) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4607,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1531 93),(R Z5540 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6500,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3651,Z7724,Z3651,Z3651⟩⟩,⟨⟨(R u24 Z1001 24),Z4979,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1819,(R Z5655 u103 103),Z1819,Z1819⟩,⟨Z2666,Z6740,Z2666,Z2666⟩,Z3877⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4350,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u93 Z1292 93),(R Z5355 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2040 8),(R (R Z5821 u103 103) u126 126),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u113 Z2934 113),(R (R Z7130 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,(R Z4507 u126 126),Z512,Z512⟩,⟨(R u60 Z1428 60),(R Z5462 u126 126),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6184,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3339,(R Z7484 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4656,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5566,Z1606,Z1606⟩,⟨(R u113 Z2519 113),Z6560,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3710,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3710,Z3710⟩⟩,⟨⟨Z1030,(R Z5000 u126 126),Z1030,Z1030⟩,⟨Z1854,(R Z5680 u103 103),Z1854,Z1854⟩,⟨Z2743,Z6793,Z2743,Z2743⟩,Z4071⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29541 ok29541)
