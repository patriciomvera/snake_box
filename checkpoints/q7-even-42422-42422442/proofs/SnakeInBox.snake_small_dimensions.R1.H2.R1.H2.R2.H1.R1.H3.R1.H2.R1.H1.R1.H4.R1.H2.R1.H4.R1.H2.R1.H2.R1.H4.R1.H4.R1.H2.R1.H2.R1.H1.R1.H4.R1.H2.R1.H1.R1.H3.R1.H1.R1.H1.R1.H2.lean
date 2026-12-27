import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s25861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896017195049270280216) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 1130504671069667342) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 101164599672846) (lf 1663171) (lf 1663171)) (lf 140204310323415)) (node (node (lf 84122371432583) (lf 123157382332456) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318524510375) (lf 16845930564) (lf 97318524510375) (lf 97318524510375)) (node (lf 1098999269653364932) (lf 792716003695263766) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3440925)) (node (node (lf 1543675923) (lf 100067638165556) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 138000521166896) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1925349) (lf 135255768875116) (lf 1925349) (lf 1925349)) (lf 3277175)) (node (node (lf 48932092846089) (lf 15034138710) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564851) (lf 1130538762373087342) (lf 1564851) (lf 1564851)) (node (lf 15906726059) (lf 8560181059691454447664) (lf 15906726059) (lf 15906726059)) (lf 1144031961552699427))) (node (node (node (lf 7158066364012550996100) (lf 116558433779736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 16845537300) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 6493929535256949604372) (lf 127008023060679) (lf 127008023060679)) (lf 2056435)) (node (node (lf 13624270987) (lf 1671208) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 747687708499165220) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1108007568553951382) (lf 127554355527716) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3375405)) (node (node (lf 117108257235091) (lf 1008923976355463220) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 1044936279022436408) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047258181) (lf 8707655926492527198244) (lf 7047258181) (lf 7047258181)) (lf 13691387939)) (node (node (lf 1279055281468375052) (lf 1130504670667014152) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4094074909) (lf 91268592222216) (lf 4094074909) (lf 4094074909)) (node (lf 140203773485231) (lf 891813887195267128) (lf 140203773485231) (lf 140203773485231)) (lf 100065222246440))) (node (node (node (lf 11074117765) (lf 7896017197248293535772) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 1071941933398343700) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044945627757707400) (lf 17181081620) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 141304358772929)) (node (node (lf 95118293082253) (lf 1008911881190506540) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766673) (lf 1098968479434702884) (lf 106114751766673) (lf 106114751766673)) (node (lf 1827019) (lf 129754184122416) (lf 1827019) (lf 1827019)) (lf 3522881)) (node (node (lf 7822230220957683957892) (lf 1144037462869262390) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772813337) (lf 1130538759554515012) (lf 31339772813337) (lf 31339772813337)) (node (lf 15369543845) (lf 1153051257985663012) (lf 15369543845) (lf 15369543845)) (lf 1335336)) (node (node (lf 303139) (lf 140747891343368) (lf 303139) (lf 303139)) (node (lf 516143) (lf 9002749773083725561864) (lf 516143) (lf 516143)) (node (lf 892977) (lf 8781713156148537688168) (lf 892977) (lf 892977)) (lf 12080775220))) (node (node (node (lf 11208302727) (lf 139648446742556) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 85222218203158) (lf 130303739076749) (lf 130303739076749)) (node (lf 909383) (lf 129752439291926) (lf 909383) (lf 909383)) (lf 3211529)) (node (node (lf 96216999387271) (lf 7896026214343152943150) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987297813) (lf 1044926383417786406) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832738461) (lf 127556637229126) (lf 14832738461) (lf 14832738461)) (lf 3342681)) (node (node (lf 819738705199775878) (lf 1671368) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953526453) (lf 138004279394392) (lf 12953526453) (lf 12953526453)) (node (lf 16577847527) (lf 882796792335859750) (lf 16577847527) (lf 16577847527)) (lf 1144013272338382900)) (node (node (lf 1026919682631049378) (lf 1130531059214909452) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1441187618913452080) (lf 8781478916191355863048) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 16443547829) (lf 810731499300388888)))) (node (node (node (node (lf 1106053) (lf 900819991233216536) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 85221681332238) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940565910645915652) (lf 130851414065166) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16577896681)) (node (node (lf 110510650499205) (lf 963870381587218472) (lf 110510650499205) (lf 110510650499205)) (node (lf 105015240155279) (lf 2056280) (lf 105015240155279) (lf 105015240155279)) (node (lf 9003002017000365523092) (lf 828744800714293270) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440927)) (node (node (lf 12013723795) (lf 105565196386356) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 1130533260654116912) (lf 31339772698647) (lf 31339772698647)) (node (lf 1925351) (lf 17181818990) (lf 1925351) (lf 1925351)) (lf 3219847)) (node (node (lf 101715094462613) (lf 698136016694919176) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466539) (lf 6051198663690790535176) (lf 1466539) (lf 1466539)) (node (lf 130307900154029) (lf 1062946276331159600) (lf 130307900154029) (lf 130307900154029)) (lf 83572547715096))) (node (node (node (lf 2483101701) (lf 139648178307096) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 1130494775867523092) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035945575462789314) (lf 90169885884436) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1720444884832075838)) (node (node (lf 1206980094170578948) (lf 1144031961552699432) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 35737416622125) (lf 828752501791981604) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106603545) (lf 96768163708966) (lf 48934106603545) (lf 48934106603545)) (lf 3506479)) (node (node (lf 99516339658901) (lf 139650057355316) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968418983) (lf 1130534360702631992) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852564549) (lf 828752497295687716) (lf 7852564549) (lf 7852564549)) (lf 954870333587488792)) (node (node (lf 103914386137229) (lf 1130512367248523272) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 9127526408) (lf 12953559197) (lf 12953559197)) (node (lf 131407344877742) (lf 1107986671322464312) (lf 131407344877742) (lf 131407344877742)) (lf 117657408553000))) (node (node (node (lf 13221798021) (lf 7822284264148849655836) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 1130538756333289492) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 8560081965106489327636) (lf 13758980235) (lf 13758980235)) (lf 3187075)) (node (node (lf 112710479093893) (lf 123158725492780) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995944592) (lf 140748495478820) (lf 105564995944592) (lf 105564995944592)) (node (lf 2056403) (lf 107764488110136) (lf 2056403) (lf 2056403)) (lf 3260741)) (node (node (lf 5838675991) (lf 1144024269400817728) (lf 5838675991) (lf 5838675991)) (node (lf 35737953542185) (lf 1044943975603830854) (lf 35737953542185) (lf 35737953542185)) (node (lf 7047274567) (lf 7305703377987562766374) (lf 7047274567) (lf 7047274567)) (lf 112161730093100)) (node (node (lf 1351843) (lf 698140415009931276) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 747672310840082440) (lf 12953575599) (lf 12953575599)) (lf 16577896691) (lf 12886081600))) (node (node (node (lf 13355835527) (lf 11543085096) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488486540) (lf 1098963531296833558) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449665551) (lf 6125057705276382412822) (lf 7449665551) (lf 7449665551)) (lf 3195149)) (node (node (lf 95667176464518) (lf 9371810776238875213870) (lf 95667176464518) (lf 95667176464518)) (node (lf 99517816152213) (lf 1071947981182058534) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101313244) (lf 17181491270) (lf 15101313244) (lf 15101313244)) (lf 3162467)) (node (node (lf 963870386017198214) (lf 1144031966519083094) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 516157) (lf 138005084799064) (lf 516157) (lf 516157)) (node (lf 16577781927) (lf 1153049059096592422) (lf 16577781927) (lf 16577781927)) (lf 1144014371850010678)) (node (node (lf 1368103) (lf 1098963530625744908) (lf 1368103) (lf 1368103)) (node (lf 141300197728433) (lf 8707908112678497615880) (lf 141300197728433) (lf 141300197728433)) (lf 69826975031351) (lf 963853888912687128)))) (node (node (node (node (lf 1597573) (lf 900825488791437336) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 1130533258372415502) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111478853765) (lf 8781388847497343172622) (lf 117111478853765) (lf 117111478853765)) (lf 17248985321)) (node (node (lf 7379382255801213173892) (lf 123158187737128) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131403384971431) (lf 15973179502) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106488855) (lf 8560181045397803286550) (lf 48934106488855) (lf 48934106488855)) (lf 3195173)) (node (node (lf 46731190509587) (lf 963880283500363828) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424633159703) (lf 1130538758212337712) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990891) (lf 6789149506826970382372) (lf 1990891) (lf 1990891)) (lf 3408255)) (node (node (lf 84122707067016) (lf 16845438984) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056363) (lf 82472499068936) (lf 2056363) (lf 2056363)) (node (lf 1067481769849749676) (lf 8707908134668730171440) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 109961364504600))) (node (node (node (lf 2483200005) (lf 954848888546983964) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 1130504671472320532) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575395639430) (lf 107762072190996) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 141304358887615)) (node (node (lf 95117487743115) (lf 1008901985585709100) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362477615) (lf 891802896575283236) (lf 4362477615) (lf 4362477615)) (node (lf 189121973354520) (lf 129753513033766) (lf 189121973354520) (lf 189121973354520)) (lf 3211577)) (node (node (lf 117110136316053) (lf 123158725574710) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925158) (lf 107762542116932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443580645) (lf 891802892078989348) (lf 16443580645) (lf 16443580645)) (lf 10940022812)) (node (node (lf 990895282651873428) (lf 1130531058946473992) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 864795044384964764) (lf 135249057988616) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7449976937) (lf 9076870042139403075640) (lf 7449976937) (lf 7449976937)) (lf 109962706681900))) (node (node (node (lf 2617319431) (lf 9371810766343270563868) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125925) (lf 1130493676490096662) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 90170020102166) (lf 130306960629957) (lf 130306960629957)) (lf 3285391)) (node (node (lf 7526974222789667537028) (lf 116559775957036) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16308936883) (lf 828753601303609382) (lf 16308936883) (lf 16308936883)) (node (lf 9224371956932425629850) (lf 129754720993336) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211591)) (node (node (lf 84023517546404981246148614) (lf 116561118134336) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511025036863824265240) (lf 1071965573368102982) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 7449927719) (lf 9002803832771928522790) (lf 7449927719) (lf 7449927719)) (lf 13087637548)) (node (node (lf 1351717) (lf 1130494775330652172) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 6789194527430081380360) (lf 17114325167) (lf 17114325167)) (lf 9224480056519836713138) (lf 14362476630))) (node (node (node (lf 7305658333200028598407) (lf 963865983540641832) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189316623) (lf 16845668388) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309215443) (lf 8560027923010472411158) (lf 16309215443) (lf 16309215443)) (lf 3277077)) (node (node (lf 97316511015049) (lf 954875282866208814) (lf 97316511015049) (lf 97316511015049)) (node (lf 101716973625493) (lf 1130538757541249062) (lf 101716973625493) (lf 101716973625493)) (node (lf 17181712604) (lf 16375513176) (lf 17181712604) (lf 17181712604)) (lf 3342697)) (node (node (lf 31337759301653) (lf 963886882180743252) (lf 31337759301653) (lf 31337759301653)) (node (lf 516139) (lf 1130534363923857512) (lf 516139) (lf 516139)) (node (lf 1621353597059760168) (lf 828759094365454384) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 13691846851)) (node (node (lf 88859811120682653817520134) (lf 698139315632504846) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620231151800) (lf 7231790286609372577804) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16577880247) (lf 1008900884731887640)))) (node (node (node (node (lf 1597575) (lf 105563317338136) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 1107970730014720014) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670170696942895236) (lf 9076590795872761413646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 140753999134952)) (node (node (lf 900803498022609028) (lf 117661166649384) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 131404458745999) (lf 16510050422) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609976533143) (lf 96768029491236) (lf 122609976533143) (lf 122609976533143)) (lf 3162407)) (node (node (lf 46732801187861) (lf 13691682868) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 891813891691561016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929278100447367282850) (lf 8707610890496253411364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539327)) (node (node (lf 101165338624136) (lf 1130494775062216712) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362575925) (lf 675614716802023432) (lf 4362575925) (lf 4362575925)) (node (lf 1040495) (lf 8781713125362212110384) (lf 1040495) (lf 1040495)) (lf 10470162460))) (node (node (node (lf 10000343173) (lf 918828892452913180) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 85222083985428) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 129752305074196) (lf 128106595131529) (lf 128106595131529)) (lf 9445881521099197104318)) (node (node (lf 112711552835723) (lf 7896026213243641315372) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477609) (lf 1044925283906158628) (lf 4362477609) (lf 4362477609)) (node (lf 1810635) (lf 101166881374256) (lf 1810635) (lf 1810635)) (lf 3350935)) (node (node (lf 6641530511650192507012) (lf 116560447045686) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653868811560468630) (lf 1062957274601717828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906676933) (lf 1107975676206186532) (lf 15906676933) (lf 15906676933)) (lf 100066497314856)) (node (node (lf 157234323701774) (lf 1098963530357309448) (lf 157234323701774) (lf 157234323701774)) (node (lf 8523358271) (lf 6789140484234552836104) (lf 8523358271) (lf 8523358271)) (node (lf 7449944113) (lf 1153052359779008582) (lf 7449944113) (lf 7449944113)) (lf 109962840899630))) (node (node (node (lf 4764917767) (lf 7896161312436369653788) (lf 4764917767) (lf 4764917767)) (node (lf 103915728511117) (lf 828747553654112278) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062962225558880396) (lf 107762206408726) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3482023)) (node (node (lf 7527046286980976582788) (lf 15033794604) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1482805) (lf 891803996086911014) (lf 1482805) (lf 1482805)) (node (lf 15101305037) (lf 130855037943876) (lf 15101305037) (lf 15101305037)) (lf 3490135)) (node (node (lf 118207768879239) (lf 15033958464) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719513) (lf 1107994370387132486) (lf 106115288719513) (lf 106115288719513)) (node (lf 16040927463) (lf 828753596807315494) (lf 16040927463) (lf 16040927463)) (lf 112161864310830)) (node (node (lf 88255274414894044026257412) (lf 882790748511567884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779568176) (lf 9076590792574226530312) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1675403389523623988) (lf 7084252369413516525592))) (node (node (node (lf 1188972292462395396) (lf 109963242799144) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 91277957943850287122169894) (lf 16845766704) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972254741) (lf 7231871356900223533078) (lf 48933972254741) (lf 48933972254741)) (lf 3408153)) (node (node (lf 792713258540826760) (lf 15033810990) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134702322458773) (lf 882802294390292528) (lf 134702322458773) (lf 134702322458773)) (node (lf 942183) (lf 130857453863016) (lf 942183) (lf 942183)) (lf 3195253)) (node (node (lf 48932092846103) (lf 117661971955796) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548467) (lf 1130534364192292972) (lf 1548467) (lf 1548467)) (node (lf 1925227) (lf 9002839867066505691184) (lf 1925227) (lf 1925227)) (lf 1671363)) (node (node (lf 819750800901554310) (lf 1130493675953225742) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 565315) (lf 6493929531958414721038) (lf 565315) (lf 565315)) (lf 16577781975) (lf 1008901984243531800))))) (node (node (node (node (node (lf 90119) (lf 1008905282778464280) (lf 90119) (lf 90119)) (node (lf 26940786663461) (lf 882790748645785614) (lf 26940786663461) (lf 26940786663461)) (node (lf 1613893) (lf 108861181181966) (lf 1613893) (lf 1613893)) (lf 140204310192311)) (node (node (lf 110510650499207) (lf 12080021544) (lf 110510650499207) (lf 110510650499207)) (node (lf 105015240155303) (lf 13288824902) (lf 105015240155303) (lf 105015240155303)) (node (lf 990909030104334484) (lf 9076590800270807924758) (lf 990909030104334484) (lf 990909030104334484)) (lf 3490077)) (node (node (lf 10134659219) (lf 7822284277342989189172) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 1044931880975925296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1990885) (lf 17181802604) (lf 1990885) (lf 1990885)) (lf 3309943)) (node (node (lf 10330428896601853558792) (lf 139652339056726) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564843) (lf 1130538762775740532) (lf 1564843) (lf 1564843)) (node (lf 16040943819) (lf 9076689893756261417008) (lf 16040943819) (lf 16040943819)) (lf 1835171))) (node (node (node (lf 1089541) (lf 1008923974476415000) (lf 1089541) (lf 1089541)) (node (lf 31339370061833) (lf 738675560972320788) (lf 31339370061833) (lf 31339370061833)) (node (lf 118210990497927) (lf 6789077440436839301140) (lf 118210990497927) (lf 118210990497927)) (lf 2056427)) (node (node (lf 7453250302387237781643) (lf 1144030862041055272) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 1130494776941264932) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108003719927611542) (lf 130852890460196) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3391789)) (node (node (lf 99516339626131) (lf 117659824472116) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669479) (lf 1130531062167699512) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047258149) (lf 8781442902787499622436) (lf 7047258149) (lf 7047258149)) (lf 1335440)) (node (node (lf 1279072875734867988) (lf 882790748243132424) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 4094009373) (lf 96766150443016) (lf 4094009373) (lf 4094009373)) (node (lf 140203773452463) (lf 8560181064089500958776) (lf 140203773452463) (lf 140203773452463)) (lf 105562780467240))) (node (node (node (lf 13221601413) (lf 1008905283046899740) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651620) (lf 1098963531162615828) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127556839325832) (lf 7305658332095684329492) (lf 127556839325832) (lf 127556839325832)) (lf 17248821441)) (node (node (lf 112710479126669) (lf 105564659515436) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995961004) (lf 1130537657895387172) (lf 105564995961004) (lf 105564995961004)) (node (lf 2056415) (lf 130853695766576) (lf 2056415) (lf 2056415)) (lf 3178821)) (node (node (lf 7822230220957885309060) (lf 139650191573046) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558569) (lf 140750642962500) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892455) (lf 1153052357497307172) (lf 1892455) (lf 1892455)) (lf 139648916504616)) (node (node (lf 319523) (lf 698136016963354636) (lf 319523) (lf 319523)) (node (lf 8523341871) (lf 1153011673687425032) (lf 8523341871) (lf 8523341871)) (lf 860209) (lf 864791193677463606))) (node (node (node (lf 13355786375) (lf 109962705862696) (lf 13355786375) (lf 13355786375)) (node (lf 6936768500368374268044) (lf 1044920335768289302) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 581647) (lf 130851950936086) (lf 581647) (lf 581647)) (lf 3260681)) (node (node (lf 79174434898054) (lf 7896071250339426730030) (lf 79174434898054) (lf 79174434898054)) (node (lf 93089501971846011145191444) (lf 1130531060959739942) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101321431) (lf 129755660517446) (lf 15101321431) (lf 15101321431)) (lf 3359067)) (node (node (lf 963853893275631750) (lf 963886881912307796) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622745) (lf 130852286480472) (lf 12416622745) (lf 12416622745)) (node (lf 16040911047) (lf 8560181054193896308774) (lf 16040911047) (lf 16040911047)) (lf 963870386754863158)) (node (node (lf 1026915284114751620) (lf 1062934733606715404) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691389105) (lf 9076626821371245559816) (lf 106115691389105) (lf 106115691389105)) (lf 16443416757) (lf 819738698689347608)))) (node (node (node (node (lf 1138821) (lf 7822239225953552613400) (lf 1138821) (lf 1138821)) (node (lf 31339370061863) (lf 1044920335231418382) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747322053) (lf 135249460641806) (lf 117111747322053) (lf 117111747322053)) (lf 17249001705)) (node (node (lf 110511187370117) (lf 123157516566568) (lf 110511187370117) (lf 110511187370117)) (node (lf 131404458762415) (lf 15570526312) (lf 131404458762415) (lf 131404458762415)) (node (lf 1098999269653250196) (lf 8560117995003019984918) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3473695)) (node (node (lf 14161207443) (lf 9371810779537410097204) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 1071953478740197424) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990887) (lf 135256305746036) (lf 1990887) (lf 1990887)) (lf 3416479)) (node (node (lf 101715094462601) (lf 698139315229851656) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466523) (lf 6493920521460625080328) (lf 1466523) (lf 1466523)) (node (lf 130307497500845) (lf 1071953475720118320) (lf 130307497500845) (lf 130307497500845)) (lf 783709907710230552))) (node (node (node (lf 4630585349) (lf 810733698323644444) (lf 4630585349) (lf 4630585349)) (node (lf 3154485291) (lf 792718756500865044) (lf 3154485291) (lf 3154485291)) (node (lf 963880284776317062) (lf 91269397528596) (lf 963880284776317062) (lf 963880284776317062)) (lf 14093884496544902529086)) (node (node (lf 1206988890263601156) (lf 1835048) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3288719405) (lf 1130504672546062372) (lf 3288719405) (lf 3288719405)) (node (lf 189121973370964) (lf 101166210285606) (lf 189121973370964) (lf 189121973370964)) (lf 3391797)) (node (node (lf 117108525703317) (lf 7896071254737473241142) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642742935) (lf 1130537659237564472) (lf 105015642742935) (lf 105015642742935)) (node (lf 7852564517) (lf 8560118002699601379364) (lf 7852564517) (lf 7852564517)) (lf 10939990040)) (node (node (lf 121506572181645) (lf 85221278679048) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 127552476479496) (lf 12685058221) (lf 12685058221)) (node (lf 139654017663150) (lf 140749837107256) (lf 139654017663150) (lf 139654017663150)) (lf 1179688))) (node (node (node (lf 1105927) (lf 7896071240443822080028) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 10403102742) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772246155) (lf 8707655917696434176020) (lf 15772246155) (lf 15772246155)) (lf 3195139)) (node (node (lf 112711552835717) (lf 13423181868) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 792724804284579878) (lf 3691421747) (lf 3691421747)) (node (lf 1728667) (lf 108863999754296) (lf 1728667) (lf 1728667)) (lf 3293509)) (node (node (lf 47832447000599) (lf 123158994092096) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953542169) (lf 1130531063107223622) (lf 35737953542169) (lf 35737953542169)) (node (lf 7047274535) (lf 792724799788285990) (lf 7047274535) (lf 7047274535)) (lf 112163273670700)) (node (node (lf 1368227) (lf 10403020812) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 8560036922513145774088) (lf 17114341567) (lf 17114341567)) (lf 16443662515) (lf 116561923932244))) (node (node (node (lf 11208417415) (lf 864786790262095912) (lf 11208417415) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 1130537656955863062) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 6789140491931134230550) (lf 5839167571) (lf 5839167571)) (lf 3244301)) (node (node (lf 95667109314694) (lf 112163609231406) (lf 95667109314694) (lf 95667109314694)) (node (lf 103916265447589) (lf 1130534359494672422) (lf 103916265447589) (lf 103916265447589)) (node (lf 140752589668572) (lf 15570108504) (lf 140752589668572) (lf 140752589668572)) (lf 3178857)) (node (node (lf 963870385950048390) (lf 1835208) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499763) (lf 138005219033176) (lf 499763) (lf 499763)) (node (lf 15503777959) (lf 1153051258119880742) (lf 15503777959) (lf 15503777959)) (lf 12886237248)) (node (node (lf 30239724216359) (lf 1130537656284774412) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197695665) (lf 1153049057083326472) (lf 141300197695665) (lf 141300197695665)) (lf 13798700558169410289718) (lf 123155503185944)))) (node (node (node (node (lf 1138823) (lf 7822284261949826400280) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 1071941932995690510) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747289221) (lf 6494001589552452780046) (lf 117111747289221) (lf 117111747289221)) (lf 17248985273)) (node (node (lf 900799099506311300) (lf 12885426216) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015105872015) (lf 16846274670) (lf 105015105872015) (lf 105015105872015)) (node (lf 65426915254295) (lf 140747555405846) (lf 65426915254295) (lf 65426915254295)) (lf 3227941)) (node (node (lf 29139004497941) (lf 123158725558324) (lf 29139004497941) (lf 29139004497941)) (node (lf 93694038668630720082395158) (lf 140749300785200) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1925315) (lf 7305658340891777351716) (lf 1925315) (lf 1925315)) (lf 3441023)) (node (node (lf 101165338640532) (lf 738675560167014408) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056347) (lf 6051207670890045292552) (lf 2056347) (lf 2056347)) (node (lf 130307833036972) (lf 8781695110963702595632) (lf 130307833036972) (lf 130307833036972)) (lf 954846693550620696))) (node (node (node (lf 4630683653) (lf 963856087935942684) (lf 4630683653) (lf 4630683653)) (node (lf 11745452171) (lf 882790749048438804) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 108861583835156) (lf 128106595147973) (lf 128106595147973)) (lf 9445881521099734106334)) (node (node (lf 112709673787531) (lf 95669054717996) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416605737) (lf 1130512369127571492) (lf 35737416605737) (lf 35737416605737)) (node (lf 1558312547454173258) (lf 130853024677926) (lf 1558312547454173258) (lf 1558312547454173258)) (lf 3277113)) (node (node (lf 99516339626117) (lf 13423263798) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 138001863344196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15638241477) (lf 8560181053094384680996) (lf 15638241477) (lf 15638241477)) (lf 94568939094056)) (node (node (lf 990895282651873420) (lf 1130533257969762312) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592311) (lf 17180983304) (lf 4362592311) (lf 4362592311)) (node (lf 909421) (lf 1044943972181147718) (lf 909421) (lf 909421)) (lf 112161729937452))) (node (node (node (lf 4764803079) (lf 112163609083932) (lf 4764803079) (lf 4764803079)) (node (lf 103915728511141) (lf 747682760361295894) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886822541) (lf 91269531746326) (lf 130305886822541) (lf 130305886822541)) (lf 3318163)) (node (node (lf 7527046280383705464964) (lf 1008923975818592300) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 1130504672680280102) (lf 12282388627) (lf 12282388627)) (node (lf 1810525) (lf 130854232637496) (lf 1810525) (lf 1810525)) (lf 3260743)) (node (node (lf 100615582834835) (lf 9371900858127027437632) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719541) (lf 1130534361642156102) (lf 106115288719541) (lf 106115288719541)) (node (lf 7986798663) (lf 9076590809066900946982) (lf 7986798663) (lf 7986798663)) (lf 1144008874291871788)) (node (node (lf 29140078370853) (lf 792718755963994124) (lf 29140078370853) (lf 29140078370853)) (node (lf 1144019871287656622) (lf 7305703361494888349704) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 2007157) (lf 1835152))) (node (node (node (lf 1122313) (lf 123156979630120) (lf 1122313) (lf 1122313)) (node (lf 61026184060967) (lf 11141341222) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134419) (lf 9076536757075279380502) (lf 14430134419) (lf 14430134419)) (lf 3162391)) (node (node (lf 97316510998665) (lf 963882482120966190) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702591025317) (lf 140748629696550) (lf 134702591025317) (lf 134702591025317)) (node (lf 843877) (lf 16509747288) (lf 843877) (lf 843877)) (lf 3285391)) (node (node (lf 48929945346069) (lf 14228750420) (lf 48929945346069) (lf 48929945346069)) (node (lf 417835) (lf 1130537662458789992) (lf 417835) (lf 417835)) (node (lf 15638257865) (lf 8560118009296671146032) (lf 15638257865) (lf 15638257865)) (lf 139651399835774)) (node (node (lf 88859811120685952352403462) (lf 698140415144149006) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231151792) (lf 130851279847436) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 17114783975) (lf 94568200896536)))) (node (node (node (node (lf 1204363) (lf 123158725328920) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 140747891392526) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172895966150788) (lf 9076626824669780443150) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 135256306679992)) (node (node (lf 1138699) (lf 1638440) (lf 1138699) (lf 1138699)) (node (lf 7010555477762724118670) (lf 16509788278) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804116066455) (lf 101166076067876) (lf 135804116066455) (lf 135804116066455)) (lf 3211559)) (node (node (lf 83418980840614172431630340) (lf 7896161325630509187124) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957927) (lf 1130512370469748792) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876069) (lf 1153012775078117412) (lf 1876069) (lf 1876069)) (lf 13087408168)) (node (node (lf 1286299) (lf 792718755695558664) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 8559964864919107715080) (lf 4362575917) (lf 4362575917)) (node (lf 8523735087) (lf 9003083061446384140336) (lf 8523735087) (lf 8523735087)) (lf 94567664025640))) (node (node (node (lf 11074084997) (lf 94568469331996) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 137998642118676) (lf 26941055082509) (lf 26941055082509)) (node (lf 127556839325892) (lf 130851816718356) (lf 127556839325892) (lf 127556839325892)) (lf 9408965512754617893054)) (node (node (lf 86321394720901) (lf 1008906383632285740) (lf 86321394720901) (lf 86321394720901)) (node (lf 106114751783085) (lf 1062939682415673380) (lf 106114751783085) (lf 106114751783085)) (node (lf 2056413) (lf 108863462883376) (lf 2056413) (lf 2056413)) (lf 3375425)) (node (node (lf 7822122132367603810436) (lf 1008923976489680950) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515577) (lf 1071964473856475204) (lf 1515577) (lf 1515577)) (node (lf 15906676901) (lf 8707908128071660404772) (lf 15906676901) (lf 15906676901)) (lf 13422321704)) (node (node (lf 19193643030) (lf 1130537656016338952) (lf 19193643030) (lf 19193643030)) (node (lf 4228309039) (lf 738665111585325064) (lf 4228309039) (lf 4228309039)) (node (lf 909361) (lf 1062977062656868440) (lf 909361) (lf 909361)) (lf 112161864155182))) (node (node (node (lf 4765048839) (lf 1008922875233206300) (lf 4765048839) (lf 4765048839)) (node (lf 130304812916909) (lf 1130504671606538262) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062970472097464460) (lf 108861718052886) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3514795)) (node (node (lf 1171471) (lf 1144037462198173740) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 1130512369261789222) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101304989) (lf 134153572876356) (lf 15101304989) (lf 15101304989)) (lf 3211609)) (node (node (lf 118209782161559) (lf 1144037463540351040) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526455) (lf 1130538759688732742) (lf 12953526455) (lf 12953526455)) (node (lf 16577798375) (lf 8560118003799113007142) (lf 16577798375) (lf 16577798375)) (lf 11678277678)) (node (node (lf 99517413499013) (lf 891797947766325260) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 1153018270757289992) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443662549) (lf 7895909108658213191704))) (node (node (node (lf 9740061028098481635332) (lf 112162266054696) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 91277957880799342247591950) (lf 12349300792) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 64327403610133) (lf 8560036930209727168534) (lf 64327403610133) (lf 64327403610133)) (lf 3424537)) (node (node (lf 96766755192972) (lf 1144037462332391470) (lf 96766755192972) (lf 96766755192972)) (node (lf 6936804533563976614036) (lf 891809493645049904) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 843811) (lf 135255500439656) (lf 843811) (lf 843811)) (lf 3277173)) (node (node (lf 31337759285257) (lf 9371909876321398472788) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548459) (lf 1130537662727225452) (lf 1548459) (lf 1548459)) (node (lf 7449976939) (lf 9076626843361478115376) (lf 7449976939) (lf 7449976939)) (lf 963886874261880867)) (node (node (lf 1035927981531652258) (lf 747682759824424974) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 581699) (lf 90169483231246) (lf 581699) (lf 581699)) (lf 16577781943) (lf 6715425574329711493144))))) (node (node (node (node (node (lf 548871) (lf 98966247473176) (lf 548871) (lf 548871)) (node (lf 31338833174565) (lf 891797947900542990) (lf 31338833174565) (lf 31338833174565)) (node (lf 1459212463387459588) (lf 9530179598) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 9372058511608756486326)) (node (node (lf 110511187370119) (lf 864791188308672552) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318524477583) (lf 16845946950) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098999269653364884) (lf 1153018271696814102) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3359007)) (node (node (lf 12013707411) (lf 7896071253637961613364) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 1130531061630828592) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1876163) (lf 134156391448686) (lf 1876163) (lf 1876163)) (lf 3449251)) (node (node (lf 10330573028832560988180) (lf 17047486590) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564827) (lf 5534689829625983565832) (lf 1564827) (lf 1564827)) (node (lf 9224444023324234301610) (lf 1153030368069730352) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1835203))) (node (node (node (lf 872488965) (lf 15033630744) (lf 872488965) (lf 872488965)) (node (lf 57728186064937) (lf 1130493676355878932) (lf 57728186064937) (lf 57728186064937)) (node (lf 127007083520135) (lf 675621313871790100) (lf 127007083520135) (lf 127007083520135)) (lf 1720444884832141422)) (node (node (lf 1155085) (lf 123159664312360) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 792723704772952100) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553853078) (lf 135250937036836) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3359023)) (node (node (lf 117110136283283) (lf 15033860148) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669463) (lf 1130533261190987832) (lf 135802102669463) (lf 135802102669463)) (node (lf 7315693637) (lf 1153018272636338212) (lf 7315693637) (lf 7315693637)) (lf 1597584)) (node (node (lf 1279072875734867980) (lf 1130511267736879112) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12953559221) (lf 101164197019656) (lf 12953559221) (lf 12953559221)) (node (lf 139654017663206) (lf 9076689898154307928120) (lf 139654017663206) (lf 139654017663206)) (lf 13422952488))) (node (node (node (lf 11074183301) (lf 98966515908636) (lf 11074183301) (lf 11074183301)) (node (lf 90673421184014633310388236) (lf 1130537656821645332) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127556839309448) (lf 6789194534027151147028) (lf 127556839309448) (lf 127556839309448)) (lf 141304291655872)) (node (node (lf 112711552868493) (lf 112163609215020) (lf 112711552868493) (lf 112711552868493)) (node (lf 864788446912544912) (lf 1107975678689460260) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1826971) (lf 135251742343216) (lf 1826971) (lf 1826971)) (lf 3195205)) (node (node (lf 1237015) (lf 123158725656640) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 108862053744710) (lf 35737953558553) (lf 35737953558553)) (node (lf 7449944167) (lf 1153056755543883812) (lf 7449944167) (lf 7449944167)) (lf 783720904101576748)) (node (node (lf 352291) (lf 698139315498287116) (lf 352291) (lf 352291)) (node (lf 1040447) (lf 6494001586253917896712) (lf 1040447) (lf 1040447)) (lf 1657385143260479536) (lf 112162401026102))) (node (node (node (lf 10134610055) (lf 112161729118248) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488486564) (lf 1130533258909286422) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 909327) (lf 135249997512726) (lf 909327) (lf 909327)) (lf 3293449)) (node (node (lf 783705509597364358) (lf 1008911881324724270) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973740197) (lf 1062940781927301158) (lf 101716973740197) (lf 101716973740197)) (node (lf 17114603743) (lf 130855172161606) (lf 17114603743) (lf 17114603743)) (lf 3318163)) (node (node (lf 963870386017198226) (lf 123159665246294) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12953526425) (lf 138004682096728) (lf 12953526425) (lf 12953526425)) (node (lf 16040911015) (lf 1044926379995103270) (lf 16040911015) (lf 16040911015)) (lf 963877534855512118)) (node (node (lf 1026919682161262724) (lf 1071941932861472780) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197744817) (lf 1153022668803866632) (lf 141300197744817) (lf 141300197744817)) (lf 1103514964915290292) (lf 864774695634141208)))) (node (node (node (node (lf 1204357) (lf 7896026202248525037592) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 1130531059349127182) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907840344261) (lf 6493992582353198022670) (lf 125907840344261) (lf 125907840344261)) (lf 17249001657)) (node (node (lf 110511187435657) (lf 12214255656) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403519221903) (lf 16846225512) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 8781478923887937257494) (lf 1761367) (lf 1761367)) (lf 3490079)) (node (node (lf 7748434236364146507923) (lf 112163609280564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 1130534360165761072) (lf 65424767508503) (lf 65424767508503)) (node (lf 1892547) (lf 17181884534) (lf 1892547) (lf 1892547)) (lf 3359103)) (node (node (lf 101715094446217) (lf 698140414741495816) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056371) (lf 666607517547266056) (lf 2056371) (lf 2056371)) (node (lf 130307833233612) (lf 1107982273275953200) (lf 130307833233612) (lf 130307833233612)) (lf 810731505474502680))) (node (node (node (lf 2483134469) (lf 109961632088092) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 1130500273425743892) (lf 11745468587) (lf 11745468587)) (node (lf 1035937878814244998) (lf 96766955749396) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 141304358953199)) (node (node (lf 1206988891270258692) (lf 139653010145320) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 35737416622121) (lf 882795697320525860) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549287205854937112) (lf 108862791794726) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3424567)) (node (node (lf 99516071190661) (lf 1008911881861595190) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968320663) (lf 1130538758749208632) (lf 135801968320663) (lf 135801968320663)) (node (lf 6778560549) (lf 8707691955289546227748) (lf 6778560549) (lf 6778560549)) (lf 1144003925751349272)) (node (node (lf 846763051944411276) (lf 137997836812296) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 129751499767816) (lf 12685058205) (lf 12685058205)) (node (lf 139654017630382) (lf 8707908139066776682552) (lf 139654017630382) (lf 139654017630382)) (lf 139647641436200))) (node (node (node (lf 1006706695) (lf 1008911880116764700) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577771) (lf 16845553686) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 1153022669609173012) (lf 130305886871749) (lf 130305886871749)) (lf 3219847)) (node (node (lf 112711552966797) (lf 954875282731991084) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 792724802137096230) (lf 12282405043) (lf 12282405043)) (node (lf 2056395) (lf 12348751928) (lf 2056395) (lf 2056395)) (lf 3342661)) (node (node (lf 3691175955) (lf 13691781184) (lf 3691175955) (lf 3691175955)) (node (lf 31339638497305) (lf 1062958374113345606) (lf 31339638497305) (lf 31339638497305)) (node (lf 7986864231) (lf 8560081975002093977638) (lf 7986864231) (lf 7986864231)) (lf 963864884028997667)) (node (node (lf 1400995) (lf 738675560435449868) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 8707610875103090622472) (lf 12819292335) (lf 12819292335)) (lf 16577880275) (lf 1671312))) (node (node (node (lf 13355901063) (lf 109962840096808) (lf 13355901063) (lf 13355901063)) (node (lf 8707709976289488437388) (lf 1107970730551590934) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430150867) (lf 7305649325995941199894) (lf 14430150867) (lf 14430150867)) (lf 3178773)) (node (node (lf 79724190736521) (lf 13423198254) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916265447573) (lf 1098969578946330662) (lf 103916265447573) (lf 103916265447573)) (node (lf 140752589668572) (lf 15838576728) (lf 140752589668572) (lf 140752589668572)) (lf 3211625)) (node (node (lf 1253401) (lf 139653010751614) (lf 1253401) (lf 1253401)) (node (lf 499755) (lf 1130533264412213352) (lf 499755) (lf 499755)) (node (lf 9076870068535266164902) (lf 1153052357631524902) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1144019869408149568)) (node (node (lf 88858040197222780681601030) (lf 1107970729880502284) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 869299194305118384) (lf 1153051256106614792) (lf 869299194305118384) (lf 869299194305118384)) (lf 17114783987) (lf 10200875032)))) (node (node (node (node (lf 1204359) (lf 7896071238244798824472) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 1130534357884059662) (lf 57727112241161) (lf 57727112241161)) (node (lf 7822338331541218279556) (lf 6789194530728616263694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16443580601)) (node (node (lf 900803497552822404) (lf 1144019866924613672) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131404458746023) (lf 16375832692) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426780905495) (lf 9076843001849941131286) (lf 65426780905495) (lf 65426780905495)) (lf 3309861)) (node (node (lf 46731190542357) (lf 13423247412) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 882806692436803640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925283) (lf 747687704002871332) (lf 1925283) (lf 1925283)) (lf 3473791)) (node (node (lf 828746454143238280) (lf 1130493675550572552) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150015983770) (lf 6493929528659879837704) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 130307430383788) (lf 9003056039848619868208) (lf 130307430383788) (lf 130307430383788)) (lf 963853892805378072))) (node (node (node (lf 4630814725) (lf 123155771621404) (lf 4630814725) (lf 4630814725)) (node (lf 15772016811) (lf 891797948303196180) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 9932832788) (lf 110514274869385) (lf 110514274869385)) (lf 9445881521099734106302)) (node (node (lf 95118293049483) (lf 7822230229749414133804) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288703017) (lf 90170356072484) (lf 3288703017) (lf 3288703017)) (node (lf 1827037) (lf 135251071254566) (lf 1827037) (lf 1827037)) (lf 3359035)) (node (node (lf 117108525670533) (lf 1144024268729729078) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 1044942876092203076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15638241445) (lf 9076689887159191650340) (lf 15638241445) (lf 15638241445)) (lf 107213926793256)) (node (node (lf 8117414155484147122316) (lf 1071941932593037320) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 6125057697579801018376) (lf 4362592303) (lf 4362592303)) (node (lf 7449976881) (lf 1062958370959065158) (lf 7449976881) (lf 7449976881)) (lf 11543904300))) (node (node (node (lf 1543626759) (lf 13423050780) (lf 1543626759) (lf 1543626759)) (node (lf 97318390243469) (lf 1130494776001740822) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472097464516) (lf 96767089967126) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3326211)) (node (node (lf 7527046286980976582794) (lf 117659287601196) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16308953267) (lf 882796796832153638) (lf 16308953267) (lf 16308953267)) (node (lf 6241820701) (lf 135252279214136) (lf 6241820701) (lf 6241820701)) (lf 3293511)) (node (node (lf 118207768879251) (lf 117660629778496) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107974297) (lf 1098987171132375110) (lf 101717107974297) (lf 101717107974297)) (node (lf 7986798631) (lf 1153018272770555942) (lf 7986798631) (lf 7986798631)) (lf 864786796906020910)) (node (node (lf 88255274378863047984037892) (lf 1130500272888872972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 792708307113869320) (lf 1581121) (lf 1581121)) (lf 1675403390463148084) (lf 17046831230))) (node (node (node (lf 9740061028098481635332) (lf 11677319208) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026184060943) (lf 16845684774) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 6494001593950499291158) (lf 1744981) (lf 1744981)) (lf 3326231)) (node (node (lf 792713258540826760) (lf 117659421818926) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134702591025301) (lf 828759098861748272) (lf 134702591025301) (lf 134702591025301)) (node (lf 942181) (lf 2097240) (lf 942181) (lf 942181)) (lf 3457393)) (node (node (lf 31337759301641) (lf 1835212) (lf 31337759301641) (lf 31337759301641)) (node (lf 11585104751533025017898) (lf 1108013062084804712) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15638241481) (lf 8707691961886615994416) (lf 15638241481) (lf 15638241481)) (lf 116561924350036)) (node (node (lf 100617059360903) (lf 10403037198) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231119024) (lf 135249326424076) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 17114783959) (lf 918829991696121880)))) (node (node (node (node (lf 1335435) (lf 13691453464) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 698140415546802196) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 1153052356020912142) (lf 1630279) (lf 1630279)) (lf 1040507)) (node (node (lf 1006739467) (lf 139651399532584) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 16846340214) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108007568553951430) (lf 108862657576996) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3309863)) (node (node (lf 86321931657363) (lf 1008922876843819060) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015777091751) (lf 101165472350264) (lf 105015777091751) (lf 105015777091751)) (node (lf 7315726437) (lf 6789194542823244169252) (lf 7315726437) (lf 7315726437)) (lf 95668451541038)) (node (node (lf 1269907) (lf 1130500272620437512) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 1153003977105915912) (lf 4362575901) (lf 4362575901)) (node (lf 909359) (lf 1153052358302613552) (lf 909359) (lf 909359)) (lf 95667175669800))) (node (node (node (lf 13221568645) (lf 95667980976156) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416805) (lf 1044920335634071572) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514207752328) (lf 134150351650836) (lf 110514207752328) (lf 110514207752328)) (lf 17249067233)) (node (node (lf 95117487743109) (lf 100067101294636) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318524526737) (lf 1071946881670430756) (lf 97318524526737) (lf 97318524526737)) (node (lf 1810587) (lf 11811881008) (lf 1810587) (lf 1810587)) (lf 3408193)) (node (node (lf 7822230220957885309074) (lf 9371909859828724056118) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953558581) (lf 1098986071620747332) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443547845) (lf 8781695104366632828964) (lf 16443547845) (lf 16443547845)) (lf 13691805736)) (node (node (lf 19193643022) (lf 1107970729612066824) (lf 19193643022) (lf 19193643022)) (node (lf 516151) (lf 8560027915313891016712) (lf 516151) (lf 516151)) (node (lf 893033) (lf 1071984262045827160) (lf 893033) (lf 893033)) (lf 11678122030))) (node (node (node (lf 9597689991) (lf 117658213859356) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577741) (lf 882790749182656534) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 10067050518) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3547567)) (node (node (lf 385039) (lf 139649520484396) (lf 385039) (lf 385039)) (node (lf 64325255864357) (lf 91269867700262) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832804045) (lf 135253084520516) (lf 14832804045) (lf 14832804045)) (lf 3277145)) (node (node (lf 118209782145171) (lf 139650862661696) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639129) (lf 140750777180230) (lf 12416639129) (lf 12416639129)) (node (lf 15638257863) (lf 8781478932684030279718) (lf 15638257863) (lf 15638257863)) (lf 1144009973803499566)) (node (node (lf 125906229502117) (lf 85221547114508) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702576) (lf 828737104132898824) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16443662517) (lf 85772107743256))) (node (node (node (lf 1188972293469052934) (lf 954862082686615592) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 91277957943850287122169870) (lf 16845832248) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135043605) (lf 6789194535126662774806) (lf 64327135043605) (lf 64327135043605)) (lf 3375389)) (node (node (lf 96766755192968) (lf 139649654702126) (lf 96766755192968) (lf 96766755192968)) (node (lf 9002857885867424759972) (lf 1130512369932877872) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 106994141370981130044981282) (lf 17181769832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309941)) (node (node (lf 48929945329673) (lf 15034122324) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548443) (lf 1099009161364930670) (lf 1548443) (lf 1548443)) (node (lf 16040960235) (lf 1153022671488221232) (lf 16040960235) (lf 16040960235)) (lf 14228414548)) (node (node (lf 1035923583015338118) (lf 792718756098211854) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1614019) (lf 91268994875406) (lf 1614019) (lf 1614019)) (lf 16577650871) (lf 7084360455804573614104))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7084369463003828371480) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 1130512367651176462) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459221259480481796) (lf 127552879132686) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 17249001717)) (node (node (lf 84122371432581) (lf 109963377033256) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403519221927) (lf 1269848) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098995421161226388) (lf 7305739397988488773654) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3408159)) (node (node (lf 14161191059) (lf 1008911881727377460) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1062946279485440048) (lf 1499191) (lf 1499191)) (node (lf 1876131) (lf 135255903092846) (lf 1876131) (lf 1876131)) (lf 3187075)) (node (node (lf 84122774184073) (lf 698134917183275016) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056383) (lf 81372987424776) (lf 2056383) (lf 2056383)) (node (lf 1941613) (lf 1044931877553242160) (lf 1941613) (lf 1941613)) (lf 17046986878))) (node (node (node (lf 1409359877) (lf 1144037460855996440) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 747682760227078164) (lf 57727649128457) (lf 57727649128457)) (node (lf 127008023044231) (lf 1153003977911222292) (lf 127008023044231) (lf 127008023044231)) (lf 1720444884832141374)) (node (node (lf 24740957888523) (lf 14362001448) (lf 24740957888523) (lf 24740957888523)) (node (lf 1450033) (lf 1130500274499485732) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 17181212708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457327)) (node (node (lf 86321931657349) (lf 1144037462735044660) (lf 86321931657349) (lf 86321931657349)) (node (lf 100617327796375) (lf 1071957876786708536) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315693605) (lf 7305739405685070168100) (lf 7315693605) (lf 7315693605)) (lf 954852741401444376)) (node (node (lf 10478164998020038557708) (lf 891797947497889800) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953559213) (lf 108860778528776) (lf 12953559213) (lf 12953559213)) (node (lf 1144045712696983726) (lf 1044936275599753272) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 13691387944))) (node (node (node (lf 13221666949) (lf 7896026204447548293148) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307602444) (lf 1107970730417373204) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15772262603) (lf 792714904183635988) (lf 15772262603) (lf 15772262603)) (lf 3162371)) (node (node (lf 95118293049477) (lf 963880282963492908) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995960976) (lf 1130538757407031332) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728715) (lf 17181311024) (lf 1728715) (lf 1728715)) (lf 3227973)) (node (node (lf 3691192343) (lf 13423345728) (lf 3691192343) (lf 3691192343)) (node (lf 31339772715033) (lf 138001997561926) (lf 31339772715033) (lf 31339772715033)) (node (lf 7986815079) (lf 6789194543922755797030) (lf 7986815079) (lf 7986815079)) (lf 864785697394393132)) (node (node (lf 417827) (lf 1130484879725854732) (lf 417827) (lf 417827)) (node (lf 12953575607) (lf 6789149491433807593480) (lf 12953575607) (lf 12953575607)) (lf 7986913395) (lf 12214992950))) (node (node (node (lf 11208351879) (lf 123156845396008) (lf 11208351879) (lf 11208351879)) (node (lf 8707655931444491223180) (lf 1071941933532561430) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449698319) (lf 17181098006) (lf 7449698319) (lf 7449698319)) (lf 3326217)) (node (node (lf 95667176464522) (lf 105564793733166) (lf 95667176464522) (lf 95667176464522)) (node (lf 101716973740181) (lf 1130533259983028262) (lf 101716973740181) (lf 101716973740181)) (node (lf 17114587351) (lf 135253218738246) (lf 17114587351) (lf 17114587351)) (lf 3514795)) (node (node (lf 7896026202252887867526) (lf 14362935382) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 864792845495992472) (lf 134150821412952) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16577781959) (lf 8707908129171172032550) (lf 16577781959) (lf 16577781959)) (lf 12215148598)) (node (node (lf 8412526040113556504708) (lf 1130534357749841932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171377) (lf 140746615881736) (lf 106115557171377) (lf 106115557171377)) (lf 2023543) (lf 109961363652632)))) (node (node (node (node (lf 1335429) (lf 1008906382290108440) (lf 1335429) (lf 1335429)) (node (lf 57727649128487) (lf 1062934733740933134) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713432342661) (lf 8560027918612425900046) (lf 112713432342661) (lf 112713432342661)) (lf 16577798329)) (node (node (lf 684626317392527492) (lf 109964048203816) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 96218744414351) (lf 15838961772) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426915254343) (lf 1153022669743390742) (lf 65426915254343) (lf 65426915254343)) (lf 3178789)) (node (node (lf 1220629) (lf 954873084245606452) (lf 1220629) (lf 1220629)) (node (lf 65424633258023) (lf 1130537658700693552) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892515) (lf 6494001601647080685604) (lf 1892515) (lf 1892515)) (lf 3383707)) (node (node (lf 828746454143238280) (lf 10402988040) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1400987) (lf 1153002877594271752) (lf 1400987) (lf 1400987)) (node (lf 130307833233580) (lf 140749300236336) (lf 130307833233580) (lf 130307833233580)) (lf 864774701003046936))) (node (node (node (lf 4630618117) (lf 112160655343644) (lf 4630618117) (lf 4630618117)) (node (lf 11611234443) (lf 828747553519894548) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 101165002326036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 141304358887647)) (node (node (lf 86321394720907) (lf 17046683688) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288719401) (lf 1130511269615927332) (lf 3288719401) (lf 3288719401)) (node (lf 189121973370904) (lf 127554489745446) (lf 189121973370904) (lf 189121973370904)) (lf 3178809)) (node (node (lf 117108257235077) (lf 105565330604086) (lf 117108257235077) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 891820488761327684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15906709733) (lf 8781478931584518651940) (lf 15906709733) (lf 15906709733)) (lf 963856087935901724)) (node (node (lf 990878240020267148) (lf 1044920334828765192) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12684992669) (lf 130851011411976) (lf 12684992669) (lf 12684992669)) (node (lf 1144045712696983726) (lf 8781695115361749106744) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 864785696119324716))) (node (node (node (lf 1543577607) (lf 105563585773596) (lf 1543577607) (lf 1543577607)) (node (lf 95119232770189) (lf 738675561106538518) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 140747421188116) (lf 112713566560397) (lf 112713566560397)) (lf 3260675)) (node (node (lf 6346382602072256233604) (lf 7896161321232462676012) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170899) (lf 1130500274633703462) (lf 12148170899) (lf 12148170899)) (node (lf 1663131) (lf 127555697705016) (lf 1663131) (lf 1663131)) (lf 3162439)) (node (node (lf 5838921751) (lf 7896161332227578953792) (lf 5838921751) (lf 5838921751)) (node (lf 35737953443865) (lf 1130533262130511942) (lf 35737953443865) (lf 35737953443865)) (node (lf 7449927751) (lf 8707655927592038826022) (lf 7449927751) (lf 7449927751)) (lf 11544059948)) (node (node (lf 1466531) (lf 747682759690207244) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 1153012773199069192) (lf 17114325175) (lf 17114325175)) (lf 16309182643) (lf 14228258900))) (node (node (node (lf 13356032135) (lf 112161863352360) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 11007123492) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 738672808166719510) (lf 14295916691) (lf 14295916691)) (lf 3195157)) (node (node (lf 97316511015053) (lf 1144024268192858158) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702859493557) (lf 1130537658029604902) (lf 134702859493557) (lf 134702859493557)) (node (lf 17181712606) (lf 15972810840) (lf 17181712606) (lf 17181712606)) (lf 3309929)) (node (node (lf 13745439023113) (lf 17047289982) (lf 13745439023113) (lf 13745439023113)) (node (lf 516147) (lf 1071984265065775208) (lf 516147) (lf 516147)) (node (lf 1908841) (lf 7305739412282139934768) (lf 1908841) (lf 1908841)) (lf 13691846691)) (node (node (lf 88859811084653856798556166) (lf 140747891376140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9445602264933595545776) (lf 1153052355618258952) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16577880279) (lf 7895981166252251250712)))) (node (node (node (node (lf 1335431) (lf 1008911879848329240) (lf 1335431) (lf 1335431)) (node (lf 31339370061861) (lf 1098963530759962638) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412634141899923931268) (lf 8560081961807954444302) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17248886969)) (node (node (lf 900803498022609030) (lf 13691846696) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 131403384938639) (lf 16846323828) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104419007622332438) (lf 91270471270436) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3326245)) (node (node (lf 46732801155093) (lf 1144024268595511348) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104703966975552176150) (lf 1130511270958104632) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1990819) (lf 8560036937906308562980) (lf 1990819) (lf 1990819)) (lf 3506559)) (node (node (lf 101165338640520) (lf 747682759421771784) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548349) (lf 6789077433839769534472) (lf 1548349) (lf 1548349)) (node (lf 1957999) (lf 1153049059767681072) (lf 1957999) (lf 1957999)) (lf 10201727000))) (node (node (node (lf 9463472261) (lf 10469310492) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 1130512368053829652) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 127553281785876) (lf 128106595147913) (lf 128106595147913)) (lf 9445881521099733975230)) (node (node (lf 112710479093899) (lf 98967589650476) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362477613) (lf 137999715860516) (lf 4362477613) (lf 4362477613)) (node (lf 1810643) (lf 17181229094) (lf 1810643) (lf 1810643)) (lf 3473723)) (node (node (lf 117110136348821) (lf 13691699254) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 1130531062973005892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443613413) (lf 1044925280483475492) (lf 16443613413) (lf 16443613413)) (lf 95668450738216)) (node (node (lf 4228046863) (lf 1130534357481406472) (lf 4228046863) (lf 4228046863)) (node (lf 532543) (lf 6493992579054663139336) (lf 532543) (lf 532543)) (node (lf 909417) (lf 9076843028238220197958) (lf 909417) (lf 909417)) (lf 864786795630952494))) (node (node (node (lf 2617434119) (lf 13691486236) (lf 2617434119) (lf 2617434119)) (node (lf 130304007577765) (lf 792718756635082774) (lf 130304007577765) (lf 130304007577765)) (node (lf 990904631520952460) (lf 101165136543766) (lf 990904631520952460) (lf 990904631520952460)) (lf 3350935)) (node (node (lf 7527046286980775231620) (lf 9371909854331165917228) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308920467) (lf 1130511269750145062) (lf 16308920467) (lf 16308920467)) (node (lf 15101305045) (lf 17181376568) (lf 15101305045) (lf 15101305045)) (lf 3342663)) (node (node (lf 100615582834823) (lf 9371909865326282195008) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639157) (lf 1130537660177088582) (lf 12416639157) (lf 12416639157)) (node (lf 6912794663) (lf 7305739406784581795878) (lf 6912794663) (lf 6912794663)) (lf 109962841055278)) (node (node (lf 88255274414891845003001860) (lf 828747552983023628) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11806208975238779568176) (lf 8560081958509419560968) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 13724904574675183108148) (lf 702645107438092312))) (node (node (node (lf 1188963496369373188) (lf 819754091852234792) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 61026049777679) (lf 11812429872) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610181) (lf 6789149499130388987926) (lf 64327403610181) (lf 64327403610181)) (lf 3375385)) (node (node (lf 79724123619464) (lf 9371909855430677545006) (lf 79724123619464) (lf 79724123619464)) (node (lf 103915996881045) (lf 1130504673351368752) (lf 103915996881045) (lf 103915996881045)) (node (lf 827427) (lf 129757942218856) (lf 827427) (lf 827427)) (lf 3482023)) (node (node (lf 48929945346057) (lf 17047322750) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564861) (lf 1130538761970434152) (lf 1564861) (lf 1564861)) (node (lf 128108541542600) (lf 8781478938181588418608) (lf 128108541542600) (lf 128108541542600)) (lf 1671331)) (node (node (lf 127005875364007) (lf 738675560569667598) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620096901296) (lf 82472901722126) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 17114783927) (lf 7895990173451506008088)))) (node (node (node (node (lf 1335443) (lf 7896161310237346398232) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 10403086356) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027736550504384708614) (lf 82473304375316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2089211)) (node (node (lf 9597722763) (lf 116561923440680) (lf 9597722763) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 2097403) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 999917328870719638) (lf 11006574628) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326247)) (node (node (lf 99516071190675) (lf 116560312827956) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015777091735) (lf 138001058037816) (lf 105015777091735) (lf 105015777091735)) (node (lf 7852597349) (lf 8560081973902582349860) (lf 7852597349) (lf 7852597349)) (lf 107214061830190)) (node (node (lf 1269899) (lf 828747552714588168) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 90169080578056) (lf 4094074925) (lf 4094074925)) (node (lf 8523735087) (lf 1153056756349190192) (lf 8523735087) (lf 8523735087)) (lf 98965710602280))) (node (node (node (lf 10000375941) (lf 7084360458003596869660) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 1130533258775068692) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044945627757707400) (lf 135249863294996) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 17249067201)) (node (node (lf 112709673787525) (lf 7896071249239915102252) (lf 112709673787525) (lf 112709673787525)) (node (lf 106114751783057) (lf 1130534359360454692) (lf 106114751783057) (lf 106114751783057)) (node (lf 1827027) (lf 127555160834096) (lf 1827027) (lf 1827027)) (lf 3440961)) (node (node (lf 7822230218758660702340) (lf 15033876534) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772813353) (lf 1107993270875504708) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443547813) (lf 1153049058962374692) (lf 16443547813) (lf 16443547813)) (lf 117658683621416)) (node (node (lf 157234323701774) (lf 1130538755527983112) (lf 157234323701774) (lf 157234323701774)) (node (lf 8523341879) (lf 8707601867903835865096) (lf 8523341879) (lf 8523341879)) (node (lf 7315726385) (lf 1071986461069115480) (lf 7315726385) (lf 7315726385)) (lf 864790094165835828))) (node (node (node (lf 10134560903) (lf 15033663516) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884133) (lf 891797948437413910) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097415308) (lf 127553416003606) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3178761)) (node (node (lf 96216999387275) (lf 98967723868206) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864341) (lf 137999850078246) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832803997) (lf 13288276038) (lf 14832803997) (lf 14832803997)) (lf 3293529)) (node (node (lf 118209782145159) (lf 15034056904) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288703129) (lf 127553751547992) (lf 106115288703129) (lf 106115288703129)) (node (lf 15638257831) (lf 1153022670817132582) (lf 15638257831) (lf 15638257831)) (lf 12080930868)) (node (node (lf 810742502000967812) (lf 1044920335097200652) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1441187619047669808) (lf 8560117987306438590472) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16443547861) (lf 783709901133512728))) (node (node (node (lf 1188972293469052932) (lf 963869282075574312) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 91277957943850287122137102) (lf 13154607172) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470204565) (lf 7305703369191469744150) (lf 134704470204565) (lf 134704470204565)) (lf 3391773)) (node (node (lf 96766755176584) (lf 1008906384169156660) (lf 96766755176584) (lf 96766755176584)) (node (lf 9002857885867424759956) (lf 96767425839152) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1892581) (lf 130857722298476) (lf 1892581) (lf 1892581)) (lf 3252619)) (node (node (lf 48932092846101) (lf 139652204838996) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056381) (lf 1108016360619688046) (lf 2056381) (lf 2056381)) (node (lf 15906726091) (lf 891809489148756016) (lf 15906726091) (lf 15906726091)) (lf 14362632278)) (node (node (lf 1035927981061849222) (lf 828747553117241358) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630403) (lf 96766553096206) (lf 1630403) (lf 1630403)) (lf 140204310421687) (lf 7822230218754297856024))))))
set_option maxRecDepth 524288 in
private def p25861 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10cc2bb4f158dca1c0a365c1cb03fd194e32986ca886317f42184f139d0e01da788c09f01de039274ec5551d3901fe2be859080fb01f4000807e9e1f0c8c0ff4f0d8afa16a2785c23507293a1e74386c49e1300ac73f4f078386155418881f09e0b070c2ab81f09e07157c72c4f0184e207ba77fc26f01d53bf61fd8553091e107a77dc2871ca53be637785709da71a647694ef78a960c247698e851ddd3bd612c824b07293bce372869c9de3130422a4eef8a3a15c2776c27303dd39fe1fc852908ee1022252c3ff086a39fa251c4a3097e1292715c06f1c553bae23684a09dd3172429e85189dcf11e420446e987fa1ba2772c553092a107a771cebd00a63b863778edf80f6199637286649dbb017c04a43378ace018c2174335866a0e0419b4e6f838239ba769c1c31da53b6e13780e89db3003400481609daf00240b14ed59d1a01ea769c54b00ae07c2214c3ff08510c16034842c86030c141bc83009da3374c0dd4ecf89ae3b3627184e88dcf01bc3734ecb8256137c2424ec987320e6c45b416982d230bc0be8ccc82d305ec0c08c3482cb05a400a81649caf17dc72b4ec79d8e3b24650821d199d3b26110822919353b1e5d58ba5043e2e7a762c1c90082077a403c34d067e0d244034ec39d8630d4666817118b93b0e7618c2f02f2307a761c17f02e6315a760c10302713afe26b84e88b2b006c05b8de28b27165428085929d7b15242b84ebb845609f275cc54103cd3ade30984ee9d6b0f341974eb38206058a758c4ff0a02169a37bc27d0c3a1bda378c6b90de13abe29c8e0283ab0704016824103a93ab6081813e9d57190c2774ea98c8a1862278c3fd09ae136420d44ef89e212d42774ea7862a1c1638986ad8e0a1ab20d9c19b036503460cf819b01a13a9636886f98e121be2751c09f01c53a8617381388c5b18b42d24e9f839a08bc0104e9d861607c274dc3c907d93a6613785a88c630a2c31885a69d2f0fec02d841e8df71bcc37d4e95859a0e52749c37d071e098a748c04702753a3e0e585650a313a362d5865e9d17159403081fc9d1301e4348c6911d0f1c243304e858b561baa741c0790d9f1b3c383865e9d032cac16d8a449cff00f420c45cd8a3218842e684d09cfb070470681d8876b0ed41ec440787f2101a5f8c02d006a2fc273dc7070d9d39e673c8e7b195e080c6504e7b8436083c64b4e79993232fc1048ca89cef12f426784569ceb0c2c4434e7383820752738c3f90a42101a737c2db0a4600c40eb4e6d8a4215c234cc3510d321c1c35740d9820604ea06ac0d500160362735c4dd0816115a1fbc3bd028e06ea0a1c3c101ba06f209ec13d001a050a1fac1c9007614fc17981e481330fdc1bb83f4812f026400480969cd3017c04b4e67808e1052326c01b002a038a325c0070c9a192a732c06d1cc938de15d8dfa8cf71c1433d4005800a000471b4e6587fe126c2b384309cc70f4431d4e618a6a15da72fce350cc5397629181d49cb3072c72c4e5b839615ac0fe4e59864207fa72bc3cf0c6939562af81fe9ca7072c2af81fc9ca3137422d4e4f8bc6186a726ce3f0d611b7600d81628ca3194436e84ac8c77187c31d46b38de61aca0fcc1cb03f1392e12b85909c930ff40e480490041391e219869688a314e4228841a8dfb391c2b8466f8e1219ba329c6530df9284e50a8a1309a1391e71f86ec9c8b150402484169c871b943654e418db638fe38486909c7b12342564e3b867a1f8234bc55d1c65195e32b86968147067c0514e3985060a041ca4e37895a38242044e358de61b72050c0a101c510ae1ff842a9c670ffc2164e2b87fe38aa718c01b02d538be2cb82a09c5b15f42d24e2b8ad610b2714c56903fd08060e582009c4f04240b04e258206058232dc4db0cb506c61d781b09c47048409780208363137c0d84e2189ba120a70fc5671c3b0ffc2184e1b87fe15ac2184e118336384270cc1cb0ad6080237fc6c70cd71bfc3354e0f8336383a70bc6c90ce31bcc3384e1589b6215a709c4d908ad1c2e38486c48dcf15ac0ff46a38e161a8a36cc6e70db138462708e0f875206ca706c6cb0dca1a52705c3a71b95382636287090db51a0e27086828c6b187c31a4e078d8a1c243764e05833e038a701c57d0b1d38062b085a49bff08b414e4dfd8a1614442d246f589fe14042d246598cb21bd2312c61d0b3218926fdc3a707d937e61af8dce9bef0ce46fac389054937ce06481b29be307340e783948c5318741dc85990c520f6a6e5c22d04d1372630e8dca8c5337243144dcb8b32372a6f7c06501c537b635e867f8e1619fa6f5c39b11951aae38586aa9bd30b346f3c22d07560e526f2c3ad02520f7a6f1c1b3035e0eb409f4de182620662374c53d083116b634785ab8e0e1a62074c5ab0a1216b2073c0e7002603a2360c71907b2197632e86c08c93187431444fd8c921ba427e46f78dee18a26efc157032d1bde38a86a78dee1a9a352c70f0d49377608180209bb711b42424dd58c3a37526ecc1bd1baf1aec342c70f0d0937562cc83c50c5206f46e9c7170d1b1b9c346470d8e1e1c326e8c3790661373e1d283ec9b9b0eac1324dcb877218a41ee8dc98e1a1c3c35d46838336033432dc3af03650f8632d86828363066c09581b087bf066c0d8436987c20da41ef4dc7876e06ea6e2c44708a9370e1a283b307bd) (q (ReplayFast.packedGroup 6 0xfe408080071e853fb6030808e9fd738fc0eb4fe980c610dc0494fe780c63caa7f2c03d0872024a7f1c33b066a0c244444fcd82520eb427083de9eeb00d420481d708ea3dd27dfc54b042a07ba22fc051042a3d6a22cc4590972117a7acc5ab1e4e3c1400d8fbe9e5b00cc7e64f278aae016c2d58f2703dd34e614b8f2c98e731cc2488d388cd301647ac45eb8b8e39fc2f586690d913f861ac83ec9fbf12446354fdd878e0fba7edc2cd05f53f662b481fc9faf08d428c4fd588fe106a7e9c5090b1934d630584ee98db34d46364fd18ab23c3237fc525013a00bc11f80ab0dfe101a634c49118d13f3e031808e981f2fec2318c0e9f9b11e42024f9f85b20d9a607cf9f181e10dc64e4fcb879e0e527d5c3eb058d303e6078bfa9f1f3bf42478faa982337f43024c0f9f1e018c7e58c0f0b6e3f1c6084f2180ae3c827e5c06308ca38742b18ca29f930bd42404fc78ac638727e2c4d709053f0e26c84549f831c2c3768e6c9f7f0c1c0b34fbd824a04327ddc51f0ae139c60178e709f7314a42044fb78fce052444c4fb584e207ba7d9c37706713ec601e8533082d3ebe16682fc9f5b0ea41ef4f9f9f3e2fea69cc4951a7131ce637848f18e53eae3698e35095d31466288c9c9f5301840494fa785a604327b5cf6b1a5634441078d1c9f4b13042744fa380c23cda69ac491092634d27d0c2b71b913e7e7ce8f8e98a3327c2488c508dd311fc3744f9d80c610aa7cdc0631e013e6622480a29f2f2ac455984d09bef0f346fb4f958a5e15da7c9c05f02c534f62e185bb1a793e466e883ee9f1f118c64e4f8d879a0cc27c5c0af00413e2632180989f0f15647164f8589b60eb40d94f7f8c7a13ba7bec4db035d3dee272863d09db13642764f6b9ed6347c1058d169ed7084c1128d0e9e6f0a1c796c56503f9001e33880069e4b15ac2174f018aba10ba339c1730ce505460b981509def01747194de38336378a774c54b1ed51a6602886989dcb016c79b4ea184263bda72ec0671efd37ce01b8f7c8e1f01747bd470980a23c02383c0571e591c061fe8ee88de7016c79246e587f63b92371c1051d411b7e0e08e5c8d7313846f941d9838207620ebc1c103ad10161fc840483e7070c0f941ed838607b220fc3fb083d07be0e181ee8c57187431546278c3a189a32ac6b90ca9199e35c86668dab1b9436f46b78dca1b52259c70f096519a637987008c9f1c2433446478e0e191a259c6e309650dd635b8374800f193c00346478c8e001a32ac655000d3cd60cd8f349e0b016c782433787fe0cda182c3ff06093ae60e48eb883ab149c0ea4bf180622fc2737c21f1cdd399e1fe8e669c6f0f2471b445187fa114272cc06b1cb13e0e2af8e608cb7066c32d4e1589b23852086c19d0219174631085d0846f073411b46338c3e18ca31bc61f0c6d18e630f863883fb072c0fe41fb839607ea0d6c19b035906be0cd81ae836b066c0da41e78392079a0f2c1c903c907860e481e083c707240f1441587fa105220dc3fd083516163118584885f0ffc21741df8392077a20bc3fd082d38a60358e289ea7159c7a94f0380d63c0a794c0671e5138660378e189c8b0ff47224f8187120e0c1984e6981e239a27bfc0f101253df6079808e83e3152c0e18e8503e109b603081cb050a07f2133c26706f609b2704c4351c6512c673f8e0909613dee078808e9ef3018c70e4f778ace38ca218c3ff08613b9e0198ee69e2b158c7194e8b8a723c526f4c3cd1bd107fe03081cb1d161594148829503fd3dd616c813e9ee70184787469f8d721a7a790c2131e413dc6224845a83ff07fc7b7c31b07293db62738e629c0f00cc7368e071dcd3dae1098e9d1d0b3a142b84f69811e039600580e49c53072c1968e289ecf072c191856903f53d960e581ff03fa0c6c71c459589c21652787c1cb1e1d046e16c811a9dcf0fe42908ee68de301442b886f11eb53d8e6f683d69eb30fec7ac4f6184ba0b227afc06f1c3510261fc84089ebb070c0f84f218386152c79046e783961b9a7adc02702fa01ea7acc491083d3bb60e18eec8dcf0c843734f5780d23872787c5691e1d18b62be862c9eab15f42c646f18de2199a7a3c18d1e8d3d4e1ff806d093610ba7a8c4dd09093d3e2ae842d87fe018c2164f4d8ab215da7a5c52908fa175a34cc21106161a6474e4f49803603aa7a3c03901293d1627284ec8d6b1c3c35a83749e8704040b984790066046a7a0c17d08f612b279fcef501ed3c060e1820d1e013cf6066813a9e6f124479b407f8a5e01fa79bc3fb0422155c79b83091e091b161fc817f0d893cee1fc86c49e570ffc2ae8437085939560e586e68e0717f419a46db830e0252245c1cb1ca9121e24384b709151b1623c8033095a1b6c36f87090dca1b14381840909ea17aa370c05b1e5519d632985d682a3040423c8151095a19d435c86e09e7317f4251441987fa106279bcef3083d3cd626f81ae9e6714042d44f3187120a6a797c37b053519ce0198479020210240a886c30e0e19ca796c4f709e63c8618481f09e2b0ff40218f2085db1b5478a85ea85cf0bb417383949e573bf47798e9d83863a72794c2851ca51436286850f00413c9e13780e49e4b0fec1888ee51e0a3bce77986d49e470ffc297804308663c8622984169e3f056c0cb4f1d8afa169478dc5ed0a313c660298efc9e2f) (ReplayFast.packedGroup 6 0x264a89fc9a300762ab289ec3211db144e603e8181156944d60758a12957716d454849e3957644d44f14abb847608fc55d5137a26e09d41388ae8a26f133c26284bd099627ec1398a12960f067c075475186fa0e3c13484cf097a1d4458389d3226e116c55282410e9144de1be838f04d2283a7dacad504e2280a507c19d033e3ed23a8ca0f06fa0e3c134819d033e1d4411e823f1f6a273281cc19f01d609bc81c4fb583c6072428280208ea30df41c78269033a067c3a7875100411d2e1db83da8e9306740cf87490e96008277fcae508722d365a682030432265a5a6caa1041a264a572cae50436083c5504ae59572080c5704a0f86fa0e3c1349137033a067c4f18ae5141e00840e48abb0476080c3994b398c2218da507c37d071e09a489b8ae513c6067c1fe83ff16722d34017855700b63bfc55d823b0a5a080c7398a0f0d1d3bfe28281e2941f16ac7da81ef1dfe283a89bc4cf033a12f40cf81cb00420ff4282845d226e278c89c81e3157544ee02985490a423be403c513984761d2a89bc4bd099e0ff422e9137047a1d4289bc505226e08fc3a5513783c6273289ac23d1399194624786511df9418e2b5806f20c544ce17981e0a26314e429b8480a25f188c2c184d0a25b07340e5829aa24b0be4892512b87fa100422a5129888a10f42ae8e1c848f131c26084a0848b091c1b682449a33036c07d46b5878a1ad25dfcbbf1a76085468c51278a221792892c53f03cd0a8e2fa84e70c6d0a7e1518383053d3cd60958f34a2270eb488951239f020a7231cc4e50c7a0f4431c4de589b63792890c0c3035d447e2b481faa23b11cc08643f187920ea41b2864307e11bde1e286f69c5f0f142f48e2ea237019c0fc51198b36445e1e28648a22b0f2415f83eca22704a40d651118a76078a882c3c92209190626d8640a21f0c840358e249c5f053c31586b59ba606fa320c6411e891aa606d8e2e8d431ad4350824284fb1aa413e510d86c20fc2885c06b03f11aa634686a8a213135c8555107877e435a708c0c31c21441615f8df8a20707d475a43b586920ed27f0c3c71fc13e261b28f88a2030ebc06081ad023a049c85284b90102008474f90d301e2028a87fc4d909d143ce05e90f2a1fb0f1486b50fb86921c1287cd00b090943de26c80c5219943d61ec86bb0e1a435a879c0b1004143c6260845aa1df116c876c45721d714e420c470585720f6218ac5e9062a1c1431350e982621212873c4db0cb60f7c01f80b5023a0082872c6ad0d11438e2b281faa1c3136c1ef50df80ce0a8286ac3af21a9437627284e8a1b711bc08650d9840e353286bc5990c91435626d90a4a1a703040d6826904c6049c86750d184c6433e29d81e4a19b3e9422d50cb82620bfa864c0670041431e1b28098a18b03740df50c3879618fc1f94c118ac23042860c3c706b60fb285fc3c706b60fc285ec567085142ee2368480a1730e0c13250b78c8642da09bc13707bd42de1b08098a16b0afc1e483f2a1670f2415050b18bd2189a857c4bf090142b616586b4a157138c27550a989ae13aa853c6f51e9910b62b3842ca14b03040d950a3846216326e7c3c706a6373a850c04503bd427e1ad8f88a13b05142f38332a13714d40f04e0f89b6383a84cc4db0365425e036842a86b30f1c1ac83f0a12b01442ab807b0d9e107a849c52d204542460c38eb2a11f14d4846c03b03c5422e7cd843702b602527cdc4371f353c5e2998f16a113013403a508782f64084842c69100f9420e01a90411c1a39fa0d5c03f0282066c0d584d09bbb01946ee50818aae07ba83fce89204541f61378f4980ca3d240b5439f813e03aa1bac5230052198432f8e3f0b561b7c0eb8fbf073e08ac1ba507b830201f21bac54b00a23efc7ae82cb077609f43538374a0f301a478a50778ab2398283ac0ff0f4d3ee623e8fb89a73019c69c50738a9615c2736c54b1cd941c606e878aa0df05343254e999d3207ba836c027200d41ae1f28394a0d31aec1ee50558a824152833c2190a560b8403a869103ad412602290489eeb14b47ba506580120792831c5410092400a830c1fd1bd21b2a82fc0450a7e0be40f244998932387282ec5232045416e2a08049083541660268078a0af0bcc0f250558092106277cc6651df1414e2969006a0a3012480246e9808e1ba2827c52b20454136299902c9ddb1544776504b847602aa824c535208f0bc40f2504580de391a820c2dd2081410e0368696a08314ac0eb503f8a5a101a81ec4470b0940ee16683329c9b39341a84887866a0c24443503980f240de74681eea06b15742bb503380d64012818d02f1eca13fc0f281e305ca092471c8395063a07e2817c25305d6077a816c433082d40ae1248394a0531b3c03b502780c20252812c05d01da027c7935023805a08ec739502180660b6c0eb501f80ae0c247ae500d806a40340eb501d9fd61bb280dc2cd079a0cca80cc4b50941405e1d58dcaa02b0554086501380be062c04a501180760184802500f8a6a078a806ce3f0dda3af2805c4bf09d1402601a852d200e0b6c366865703ad401e23c8408a00b157c29a90038d9607f40f28de903c540062a081e49fff0e9c1f68ffd870609a27fdc54103c53fe612a81e29fef05cc7fac6690922194632886d29fe7017c0c5808e9fe300ec0ef4fef9cde148c37e40078066))) (q (ReplayFast.packedGroup 6 0x450489c848d145e058c0b78a5890f7193c417c9e313fe34e42308b26814f067c0ce8e49162a07240cd807910ca20bc39e866100421c2c02281db080a28bc08c887a80ff009453b8003228a1f2c3b7852f099e067425e819f047208ec48686610cbe1c2c73d80a7158a392422b807f033e06747248a0f008a2d342308b19165e28d48998fb916a92d3659d8853164e3ee48998b7c958b133c26284bd09963e5c5548053169a3c0c7878a4f0dca2b125a6c053169a41d2053c90d0cc229dc11d8239004a000c8a287cb0ede14bc1118f011e2e118405391659c062af283acaa108c6155c81c89f6814f11841fd870b04720094267819d033612f40cf8e4908ae01fc59d840709ee14a45be9125014e290278bc70b047608e4267819d033612f40cf8ab11c92115c59783f9080e13dc2948b55224a28d4053c82f014e0442780ca7704461f2c267819d097a067c0298ab11c92115c83a490d94ee08ec11c91450f961dbc486805300a2013c56c8ab114be283c7818045163228d4111817b00f924360128079056a29da429cabd164e412452047719e06299a3b7c4cf033a066c25e819f13be26bc5a4802507f6014c486823b157207247248457087e2cd4429876f0ee2029c0108045147a0444330807900ee0834111816d02de2b848b28b2082231c2c3258111080924364ef89af1692014c01284cf033a066c25e819f1e022ae40e48e4908ae10fc59a8853118a1dc4010804503b628f44868113023201dc74384049e03014c012819f0432118403c907f16de1984279864f13c6282c81c80eb052e2b823e5d14515161f2c0018f010a5e15f42b584cf097a3c5c22b858ca0f7072c8b54f018f9613142658e4720f61b9c78784a122523c0283dca7722e6391c0cf819d07fe1f2c0e5802120f616ec59d507b94ee41ec2dd8b62a0f7008c53b85bb164e088c83d86610e1640fc7968abd008a29028a6c2630b2521de30784a08f9745bc3e583ff099e067425e84cb033e45340e48e490042115c4d18045131626ac2418876a29b000c8a691750afa14bc267838f06fa12f41319169113d45d63e5917394ee16ec4da516f8f96265c8a6855d00060ffc53b84cf071e06741c284bd0996067c1058b4d133e0724724904908ae268c4c58483135611e48b5829d136a09cc478516b8a5e0e2c265857d0a32185430785d08f97453453b84cf033a12f4265819f22d608341118b4d15a23924824845715aa120c5138add08f203fc3e5516b94ee4534001852f099e12f48b789cf00a245ac22b916100f2197c2d58eed1eaa279276ac0511daa3bb28b7ca77229a000c29784cf097a45ac22b8f55004a0ffc0ce819f22de0724010804522e6014403c86610cbe1c2c2d58eed167629047968b62a2e745bc0cf819d07fe0724010804515aa289c8b886610e163cb456e517180fa05f456e516f804a45bc56a8aa12127424c706903ea2df009402880790cc2197c71f85ab1dda2af48498b3aa2db2a8411d88c4a2d7391c8a651698aba3c5a8a6d14514ee0e3c0ce837d033e277c4d78ae1004a0834028914d166a39241318ab904761e6c07c907f09e640e28a6c051041a009403c86610cbe1c2c2d5840709e61c240f7914d1415459e1118b20a2cb44f4531516395d22b6423489fa960f0a745835161804a00ac4ec515f88f219428aecfb91e1228e28adc21904462aa28acc37d0716426c507804505fd455e014802513994556297858ea24b01148924e8380a63a0c78c51538ab216928a8c60b1381453e7419140a29b09bc583514b8ac218b28a4c6370b49417610d905ca28f103c01051458b8629da8a1c0471d814506029841ea27306740cd80450275421617c81409f9315f4747472984122a92393c19d097a132c0cf8af91cfa28ac241847902e61ca439380209cfb06740cd84bd099604ec7e481389687151c2b84b3983b6098a45ac053043a22d2576c211116b060403d489f88ae1642286c19d033e14322f6c5ed1672174241cc83915f521de23c889e9073118c4fe4751861621da349d08503a9000e0018a768913100c41c823f9cfa101a001c003151d01d6027816f00e9000e3a8837d071e09a426784bd0006122411f8693007a117445a87b381121eca45ac489047e22d401e8a7e93c7027405548b5899e12f4201845d11891a4e001898e8913261c01e803b0072278c2df89df091218444f74489938a27344ec837d097a0e2c26589e90606122445a40038006272a23ec053033e03ac14b89cf041a155c81c4003800616fc54540038ea211f410c852720461a4c335823f004602ac001907e919b18445a14839833620e425e84cb0232120c4664abb8c2e2b2237fc4071d0e01e223ec6ff047e01cc1be838f04d211f45a6886888fb08fc3a8837d071e09a4267819d097a132c0cf8e49008a14d422e8abb227244cc2448869041a2b545138aed08fa233289cc23f15a208344324abb847e088c43246ff847e2aec3a8837d071e09a4267819d097a067c37f82232272392422e8864a27334e44fb809d044608fc01191391583198432780aa8fdf2b243088ac08dff2aec2ac823f06fa0e3c134819d033e34e436587ef1c92426c1ab89ff0dfe2c523f7c5590d960df41c78269098a132c5548f031e1e293c5628ab50942124c0bb835d0fdd22d623e82e1116944fe89f8049007a) (q (ReplayFast.packedGroup 6 0x131426584390ede10d424f81cb0e4e303a41cc19d033e144c28a8020894f018c0309075094e29bc393ca7304122a2a253c7330eb1029e83a8ae5014e017403080630e52129c0a284c50996127c73e8fb50406303a253c73300c601744e640a795ca41d40a284c509960254047800301da029c3948437093e39f47da8c0f04061c9c57f40a78a1a05141c7819d098a0e14265819f03963c3c0fe802105420ffc28984a7181e20e410d80a70f652b9683a8ae5012a1dbc0e58efe95cb051426284cb00ba018403187290e66183c2538c0f139a080c8b149cd939a27f2394cae50e513bfe21c8eff0e532c0c3948acaa0eb14ec82b907503c5421625e84cb090a416a83ac2610006017403190750e66231283ac00300c2227a82ec5090b1d207e50f881f14fd2ac626584bd090613140a2849f20ba41d4558881f156a08245af4ab1969208245585075955a082459a505d947a0824511505784ae44427dac4cb097a120c2628145093e2b7456c8ad5144e207e248847902e6207a78bc18b227a3fca780c53f20ad3bde23f908483db083413881750612422474681ec8b5b16b47394e89833a067c0e5806f0041396e29680351d1239ca06ac4cf033612f40cf80d5019e010c22a4b4d850a2d32721c20700f1272e781855f098a132c03789ca9a7b415c0f282f109092df613887ba96ab00240754b4d833e019c0754b0794ce2ba42448b62958b2c4c1068af294b32c2c1068ae8946b050c507cdd707b523164e688c493bf01bc72d49cd88ca118c5a849cb9c3a3c3c250490d957a08845b748c5899e131425e84cb14261184502489f94ee2a2c1078a7290f721ec565822715c121ee106821516052196267838f098a0e1425e84cb05421e7406e89fd142644dc230806f14091f2e1118ad08e67005c00c855922d516462be8565070a0e2c297907b1d1e17c4199448982ee124484a447d806a424a056c5050a0e008203fcabd08d227da001ca770b86000c05684cf097a01fc0e5876f08ae164423e8d3914ee1ccc1c7819d06fa067c59a802f0f660ffc010803b0072098c55c8a3d047614b424447b39416118c5a44733815a1644001857d099e12f403f81cb0ede115c8a289df0a5e16322c8c07f015a072c0ce819f0b2200ec01083ff0eb1164653b807f015a1ccc3e584cf097a072c3b7845700060e3c1be82630b22133c25e84570f6516460ce819f0042141428985908f9708e43e5882f8076283a3e5c82f047634f23d3c55f1f291cce1c78385015a157c03f81fd05421ccc3acca830eaf1184548473594de085c53d4733886e3bda056c86506fa0e3c39a826300fe29dc001838505361d5c39991371fa22b943a4823b0eb2417434a8e43015a39c47da40ad807a02b23acca0b04e22b823a4caa104e227da399ca770eae0e141c7829b0e920df439a826300fe1ccc287874504762ac43ac8e091ced1cce03f87330edf06740cf83fd007a0082399ca770eae0e141c7829b0e920df439a826300fe133c0ce84c5097a132c0cf84570e6600843b78ae50f9610dc3d38ad88f972b9426784c5097a132c34b916d0f4f080c7cb476f8f4e21b23abc385071e0a6c3a4873500fe29dc4ed89cf13862734101827107fe06740cf87570e6e00823abc79d011221b23a4c8650ede0e3c43284cf0f960df439a826300fe29dc25e875708ae1d2443d823b0f671ecc4624749913e1d223abc385071e0a6c0ce819f007a143401085150eae16a489b489f847621ee23189f68eaf1d5c77f873690cb0df41c7873504c601fc53b84cf097a272c432887b121a115c572889f112e1e9e04487a6913f2b9444f490d95ca00f444fca6f047602b243dc0030afa0df41c7873504c64552432c38f070a2c1a417c5c313bd1f2e1be838f0e6a098c00184cf097a0ff42828513113d1dd62318a028edf118c4e14735833e067472484cf097a115c03f8a77033e06740e4803b0042392453f84bd09961cf4539820f04162a2c53d904909062a1c50f84790ee91cce1ff8a82815b06740cf87330e6a0082053c5a50c2e18da03fc00314ee45143e5876f099e067425e819f00fe02b44c98e4908ae029c23ec52f1ea91016105899e815b0df41c781d104c601fc53b8003228a1f2c3b7852f1c06029e4d38461136901fe53b91450f961dbc03f89db14ee06740cf80a7139a39248b0846113ca118c23e89c2814f000c297838f06fa074413184611c06279203fc07f14ee029c10c837d071e0744131819d033e1ccc432873510c6451c73b40a794ee45143e5876f0006133c1c7837d098a12f426580a704c63e5c297846122c9029e53b91450f961dbc267819d097a067c7248457014e067c0ce8e49121a067c0ce8e49041a20bc56c40a7833e0674724807f004a29dc8a287cb0ede014c05386d10dae1c2c327866713c602b403c8077041a088c0b6846110f6101423a8115227228d243dcb3b10f6280a51ac853144e34e44f840a7899e12f40cf819d1c92115c03f8a77228a1f2c3b78003014e088c26784bd08ae1f2c486c43d112d21ee69c8ad4814f029c43d84c5070a1184231890d0afa156430b860f22912436267838f098a0e1425e84cb033e0a7489a487b833e0674724882f887a3e0a053c053004a029c1068ad110f6198403b890d0d8e19ac417490d82da067c0ce8e49162a101c20284f308ea) (ReplayFast.packedGroup 6 0x7444c581730a9a267c43b832f032a08141849057038a44fc2418479101515364c6898b135605cc4cb84c5070a0e2c265860f09420ce44de83110926064440641d1814e06dc4c68997135613141c2838b0996153443b860f09420ce44de85550622124c0e887270e6626d431d859912790746053860f137a26ac01180470af2268a0dbc0a7132e06dc0e888770a9b011482b41d1814e26ac0ce860f209206244de89930aaa0744183854d134639f401a800902c612342bcc6150bd626e22a6c19d0336011c1ab813883a313142658e2502ca01b424e41b7814e06dc0e28877038f185c4e041c58092415a0dbc0a7131626ac4d181b70c2a21dc82b80090c12267c4cb819d070a0e2c19889bd02d60c2c2aa848d0d8906de05389ab131600cc1fc8997038614bc4dc85291cfe1b0c36486fb036e183c4de85550b8e3d2c27e82e10af21dbc4c941b7814e0df41c5887705fe053612b909a800f2a3c053819d0a9a1ca40e8853b20ae095c02291330012008c0f082d9000e053489f89af1356262c4dc8521200e11e436486711c6a1bec7a18f4b131a171c4de832502c205ac0b68e3c829b2a2c10a8a72800f2a3c394853b04ae078416c854d2266415c0248045090e008c004804103a20a9c05384c5070a132c39a8b4d1e1e3cdc31d84a10c8e06dc0038a0913e2285c501814d1e1106de5318a5d143a29845368a690a4241b423c85c70ce9001e0268007166228e45b3816f1e264572003c00709262dd459f8a470a4241b40a6ce171e85001e0cd8007038a071c3a6872f0f020e8c0db861d0d41001e0a68a47000e27b20a6c04d0cda28f45218a33138a151c78485eb07f20274366814d0ca919b600389e913b23c242e389cc800f05dc026809d000e2cf47a08e5f00ed191e26284cb0942008c89f89ab1316261c4c68989137a0fe47a184790202027402a84930cda1dec3234729814e263c05387630e5220bc0378b4900ce2432417c54d014e1d8c39a889f0e522ae40148b5f02ee013c26284cb1e1e2dd4250882f0cbe01da417ce7b1e32386c5a44735833a1314265806b1c520c84373849d02d51ca61108a6e8a9b029c39a87290a9a20ba394c99f0e5226ba39ac0a720ae1cd40048f37169a281239ac735135e265c109899e940b28145058b2704522dba505c465141608a44ff4a1f84ae164a43bc8771326265c102899e94332b241038af2940b262440fc46513691d8e40f8763135d27363298f4a921b23844868469141608844fb48e18aca0a1c786489f94c608845274765850e1d923b7c2570b1d1cd639a876e90ef21dc10e8211154121de5688207155120be590822115511536114854c903f207c57082071571207e10a822115411dbe590821515a11d9623489b48ec7265c10489928e6b08a41088ae08e53087c11489928a9b26bc10e8ab8866f056c0c9423f830e023a0a8c53b04c2078a053c729047e029c02f819d02a2072c714855f1f461dbc54c86cb1f2a2a4453f854d060e10dc0568a871506058c848848f02da3cec50f40a7847e1ca419b80a70e6a05460a88a728e6b140401c819d06fa066c1c284bd0716132c0e580610abe1dbc36583330c120bf42408140866f029c11f8a4b02a229cc0e580610abe1dbc7ca843703260cda394c15114e601840538a77000620bc39a4151814e29ec105820502a11c9e0ce819f0ec61d94010450d8876024a11fc0a714f62a2c10f822502a329bc2808a76814f131426580a702da06340c58729047e072c787876f094205447928a4b15062a1c50f8a7f153201648af415183961dbc0c5818d033a067c045850d00421b2c1ff830714962a0c50f805914fe2a1c2488150847f029c0c584c5099608fc39388771f3508fe394823f1c0a144607680f1000508fe39480a703160e3c26283850e4e207c046808b0a1a20e411f860f0c2e0d9431b82c70b4a0a9211fc8390a1a1314265849f071e0e141c5829b0b52183c19c823f0c2e1444579481f903e021c2868f94903f14bc1c78385012600dc0018f4d054a0d941634729814e062c02e806100c61ca4393c89f0e4e14045374729898a132c24f838f070a0e2c399860f054a0ce411f91630a2314445028b5916a22d1413b831109262382288c385098a18ec548846914122864248831111c2167c49e423f93e6144452f40a7814e08fc394805d00c2018c02f8a5314ae27cc52f820f103d1ca611f80a7033a000c01b80950a1a20bc3948a4b02c6058419280ac8e531ca472c8a4f14ae086c531482f84c220ba40fca630e6614462348a66847f1404053819d1496017c0b18161064a0c84537823f0e4d140601d9056847f131426580ad094e1272056c4c5099610dc24e40a7814e008c01e803b007202b42888501103e08e45378a7f0a5a08fc50f84bd09960b641708a950906179240fc81f014d02b605380ad103f133c01e84bd006e115c2c944a78a5e40d2056c0a7015a00e401e84a68f27118c4fa44a7943e29fc25e84cb09062a1c23c81730f250cde26284cb028a127c25e84831506207c54340ad814e002401b8003007a133c25e808905820af422b80ad09fe1632056c0a7007200ec01e8009028a0df41c2838b03fa3e542c6853706060d9c19c85fd066e2ac47da40a7828a133c25e9075014e1c3c25380951be620e44e684570b1a06740cf80ac939b)))) (q (q (ReplayFast.packedGroup 6 0xe142ae8e8900da01a4816829b01f2458403c86610af20e2c4e789c9138607b44eb438b87160e1419784fb15aa294c4fd83f9013a1c8483787c489f7155427d8b7d13e515e600180170032001c547916b10c915565be89fe89f70e141c5833b06120cbc3e243fb8006005c00c8a7700222a3c304852f00e60e3c1c283fb038e15747448069053603e43dc91370afa169c2aa8518838f000c025807f14ee18240038a8f13b6172401280790cbe16ac0e343fb9cee000c025807f14ee00443048007151e10cc4ed802500f2197c2d583fb038f012c5a88eed15b2019c462407f8c12001c547805300fe009401384fb22ae271482489dd13ae060403e865f1cf63bf44f6855b08c2071c4f244fb80fe00a45378a8f002201fc015819b033e09842bc80d680ff1d5c03f8a8f0c1214bc003857d0ab216342c7823904c213ec54784530ab215f402980070b5209bc2f682971cb61dd22f6ca8f08a6001c02980791cb6197c56a85ab210113ee02980790cbe16ac23185a913ee09bc14b9081154101fe5478609002201fc1fdc003002e14bc2ac80190afa14641c584cb07f617442ee81e51d26163a1fdc0170a5e156400c8f1c80ff014c00380790cc61acc32f85ab0cc2000c1fd8a7700222a3c304852f099e0e3c2628385097a132c32382a10bda157c035866d09e613ec2a789e51426299c83f809d00fe192c0f2810103f60b64429830702ea0d42336c05300f2197c73d841f0cda299c2488b628cdb11a44f984911411191e02980790cbe39ec2d5800300ce0194323841f0cda3bb4529849115b919b6001806700ca2c1a323c54f0aae2ba22f6c41d22c644dc84045c9802e0064297857d0ab214642d28555898a0e141c584cb0bd907460038a8f0336067c067823904c22a9429681b7880e383473940118012000c01f801114560104552804315f2182400381d115ea402457f40238cea05ec76f8694802300443ac86090012000c2e48a8e802300240018609036e1574020803f0086008c007800900222a3c29786470aa9195633680788c8f0144011800700f2198432f870b0b563bb42038041151e14b455e85c98a5e15f42c680cb0b1d15560288007151e28cc5568b310c8e3d6c76a90670cbe2cec59e85ab0afa14642e48b3f0aaa1c2481c8a02836f18240048003008219540218023000e19c40db86c502fa01f4330870b1c7e1b2458a905315511b2600480030086010401186c9155a3ee43f746c9800e19d482088cd16791b165988ab5163a1a8629690868ceb14b481041b7899600242ae8011151e13140db46718c1200240018655151e00fc2ae8011098a132c51c8671145e06de781907b036e128470d46718012000c020803f1446010c5198023000e060403e866d8cc21c2c81f46558012000c020803f0086008c0038ad5144e2a8429691710cc21c2c8038adc8c8f05f4598462d839201040104609a28a2a2a2f5c05114e515e62298a7e838f18b44f74007951e001c0e385eb10f618240a8800300de071c2f5860902a2000c43d80670af2089c3d94579838e17ac43d860902a2000c033853b0012078c11c857903ca0bc4035804b13fa28ac4e98a57013a009c0b78ac100ed18263048b0304422a92304c22704322ae22f5c0a7131d15e62bc8229044e2bd22bcd1671605071e29781c70392054400180190af2156c78e80a7131e17ac3048b0b04462c9a304c0a7038e05444c785eb00061534037864700ce11a4304464795f6088c58c460993fe088c4fe45eb8c1e15e62bc80a7038e05444c7800300d601b4032854d0e6629642f5846915f6083456c45eb93fa08344fd459186ae0d8c0b245798af2029c4c7855f0a9a185c5624579838e054400180090a5e0794053898f0af2185c3998357158a0e3c1c28067054207ea2bcc52f038e0544001800903ca0064053898f03920e3c1c2838b09960ccc2a6806703f60a842be85190bba17422a6c54d0f962b2a2a6c20d04222bd20a8c04102a1071e053854d1336264c0538217038e267a2a6c54d154a2aec8ad454d843a086457a81d18c2e2c4a0dbc38f070a3d9c86f8f0e800f2a3c00381b703a2153405388770c2e2862218ca6f040e29ca0e8c1b7099e12f43d384310b2207442bc83ff08663a244e58b27043a2af40208457143d07462c88431036e179c307860903a2415c12b800922b115e6218859116a2029c3d385eb16c6133c5a684bd098a132c50981b70af2455c55e8647043a05dc3b88b268b23157c79b8287003201ac2c881fa8c8f01345bf90291df915e6297855f169a133c26284bd0996415c12b8045038a00240f08efb0d960d5c5098b6316a22dfc5208b3b164e01340c0915e886310c42a6d0570082071473b8a1e8863157c5a681b70a9a183c2bc806f086239522bcc4cf098a12f426585788a9b2d342a6846513ed1536262855f169a06dc265821d0a9a0ffc0378e551c3a3a24250815b227a11944ff454d836e08745a6854d0c2e2d740db8b4d043a153430b8469143517ae0cd819f04ba10f4021845301ad15e62a6821d13ee11a47cb454d93fe11a458c41d1957a2dfc10e860f164d06de05381c7036e029c5a6898903a226340358efb103d07460db855f014e2d344c481d11caa07ec3b289a683a3029c0a283850716454419941b7814e26ac1c284bd0716132c4cb81b7131a) (q (ReplayFast.packedGroup 6 0x275a565c2fb0a7e0bfa564c22b15692b16344867b03052b0638b862a957b00e409d4abb80ba023a55cc4dd08a92ad62ce827c9563087c6a64aad978e2ed410f8bca955329847ec8332954b132425d8482947328e45d28cab042a333a550cded07b52a2e26a8a8a94ef29dc68f90d917ad29de53b82150442343a54ac46119952a3e26a839d151704540d14a87841232aa541c05d00c20a6a53fc157220529ee5ed8d55040e349252fc3ab05ca297a53bcbb704122f12537c5650b4d18960a2862494db088c113820d1ab5177623885ef0bba267a534c0db1ba9299e1e28ed1222d298e65b830b19ad28161e28a0494c30b341974a5f84a20e5252ec14b18c929666548bff04ee330a52bc2731a0d294e01b808e949f292c4d082251361292e4ce8af704522c12523c05f02c1290e1c4826293ff27fc5e74a41878a1cd40a78ed0947b28f410e8211192d28f65d08205173d28e651c821304222eaa51cccaf04522e82519cced19de16c46754a2f85d20e52515c05d1ed1289e6af8bcf043a346a511c21f192d287e1a38caa943b36ac649817517cd286e16685f70661286602f8166862f1ab418b4a17806e098a502c22d053637fc06d8597140a06f2509c0611fb1282e03086ca9413362c6c385b11b1128166e99116930f0f444c34a03a23e38640fc806b094527fe5e1820917d527ce16681dd1bd218844f949fd873a37220d0c10f03411fae3f5834f068a222a3f5c80f06861faa4fdc2cf02060bea4f2c9e5127d27de301863a93eb03a468441a1814a06824f9c2cd1bd20f3431181f693e3178c098830093df1584302476587561d9417d49ed8b46398a4c3c5a30b42261a4f4c61f1309279645581eb11f127761db89db93920f723c0c7810e31276672a84a28c4b3b4431249d78d0a1c34312909d0375274e0e789888d53445c35481bc939f12d487841dd875607742f082fc939b017404949cb83ba178418049c99bae06ea4e2c19d059e379a4e1c5751383178430d49bd80d607f24dcc6bb0d0a050a4dac4ff1e6526be01f8f3c9357342467e85b11a05269e1c4837b071e21ea411c14f1045268e40781491275267e16885d093270bf417f898d808a078a4c5c5f51ed926261678020930f0eac6f38df105a2146213ec143078209f2486c1230041233614e88650541231611982a4913f2ff45fd8209180d214e021844483670f7c42981b290f737c47eb839490ef0104807486580ce1b2a429c03f01a520e66f68368905f0b441ca481f941e0fda406cdd707ad202e1d582e520551fbe021841a8f9712a462e47c5888a3de421d47b380c207e213cc37304f11ea617283948f3b168c28c4793846240f23c0c65d07b51dee0208ff8826f0eb409b4775829e06ea3b8c131090d1dbe1168dcc83ef14643ac81f706611d961c4826a8ec70edc1ee47598be217ec28c4757875a0f7a3a6c6752201132e2ab84ca8e93014457647378a5a40322cac00b0b2907b629581ec80eb009c03a402d805a40fa39ac3bf21611cce01a903e8e5f016c840472980663ee224cc56309311c9e0c4910e8e43017c84844df875e429209bc4df026d1b9602c86e48d73066c35c45798a7a15e238fc3ff1d111c760248ffa8e3710e47d8470980de3c9237dc0491d711b261e286850e1a18940dd85e7028a1282362c4e5079e18da313c6850e1a06ec18686268d67178c2424695875e439a33ac0c1222519c60618f348cdb17dc1994663829206ea32ac0db0379191e2f190e88c5b0a74150809f219117ce27081b286df17cc78d43198056148477185490a423af401586ed0dd61c2c73d84090952450218bc31906de0c5a304c0290a463b8a2f6c0511f7d17ae29d825f03c517263858e3f1ee915e60238fd48aab10e47a7451180be040c0c38166899719a4779901e87f706740cf862c8717158c2d241ed85c2075a0e8c40b0889071e18481f081a3019407540118022263c06881c700ba14420e3c0d1000e07441fd819d033e07b401083ff038d07b61c281cb225a1cdc53989f504e229da0e8c38f098a0e1426580630106018402f80810536127c4368fb70aa903461fd8007033a067c2e480d103961c6c01040d18b92000c75185c900060fec547838b01a2114c0e8819f071e06741c2829b03da1d2438e871f004107b60038579151e0fec2e4800307160344229819f0336033c11c81d103da06dc21b85c3166917262bc8007098a132c0318061010a017402f849f070a0e3c14d879d0f121ea40a485558aaa295a2bcc0070f491556529827113e507b60cf819b019e08e400381ed036f14b40db44fb81ba1ee21fdc009006e000a1c5c19b033e098406741ed8eea2cba0dbc035036d07465528af9006a07420e3c793150501fe2ab805b0b563a6200cc0350a5a39ca008c01100fe2a0a008c019002218240038a8f07fe3a24791838b038e17ac53f83ff1d12067c0ce8021039207b401580790cc21c2c81c84f3080d071e1ff80111d12071c028804d13f5071e1c283ff00223a241c7829b14ee067c0ce838b0042072441c80190c122a3c791855d000e16a40e3438b803218245478f2307fe00447448a77000e0e3c1c2804b00d20a6c1c58151038d0e2e2ae8f0c838f16ec55e81c7167507b65508ad5038f00a432a4019838e001c0088a7700060fec0258019151e18242978073071e) (ReplayFast.packedGroup 6 0x188c31083ff16bd3bde14680e89dd3012477b4ed1959215041fe8623099a0e4c26184bb039217342b18ed1170216c46804ed19592158c2db8b7915d614740288ee89ce7009403c48ef8b3223ba1c5c61f0715296e1888a5a895b05fc2564c4f830e38922d7c5630b5d2d662db8b0c9593188c31081c907fa150428c4ac1847a39ca4c3c0611da11c1e1f582c28df32b741108215192d0f0e1e181430b3e1a345604185822a061454546db81ba2b22358c61f130d1abe1e58b588d2308f410c86908997081426544f980be00e436d435186120d4435784f90b561c1a27cc6b10d5e1be42d584f897cf313c5f3817f171d313e0c0817b189d289e5138211040a2f0a80fc44708b54056183907c9c8700a4721500d84aa1c72803c051041a01e243bc25510ed3a5e2ab8e969ff7182c3078cd689f3175c27c901e9ff309bc3974fe38bea1692329cc9b1956081c5d244f58ca613d20eec2cd03b93f66305857509de25aa7ebc4c7097212027eac06103f91c2638485fd1ca912c623b84b0963b005458e4fcb89ae42ea6edc4d71bb53efe15b890c9f7b0adc1ec4fb98aba10a255ac0dd15693ede0338e52837f0f140df4fb583f607e427f906483bf077c0f0800909fe1b2a50dc357143518261108608916b00a445a4f69873a3da2589c0f3162507b601881ec893301b424c4f59871e00442c3837d04d10dd610a837482230fe4088465980ca3d62316c6590c593ec61d790d29f2305147f14f7980ca3aca339c3f90ce510462088f130041221644a8a4111092dfe2f1841116fe12127bac6e905f53db60ad8f389ed30e8c46149f186c627c2009c0130012035a77fc11f1dfd3d3e1db86629e9701ac75940cf802600240674f438ad614623f7c4530fdd3d06714849c9e7b124c4b8442f89fe10ba79dc3a303453cce1c0837705f93c9600d800d01a5293e53b87a9160a267410a8ace9497293c5254e9b874a3a6a789c46f1e253c8e5d18cbf042a32a25ebc1810fcd293e5278223044e2c8a536ca6d17ad06961ce81a49dff11cc77f45318a6214d417e4f1d9bae24325efd05b05f929b65368bdf041e08945e34bdf94da2f2c1058bde9e370d8c0cc4f19817e0082789c2cf1f793c3e1e0886a9e1714ec8464eff859e405277dce451df517662ec8c9a9df7120c17c848096ff049401047ef8a721fba2ffc3cf0bfe2dfa775c39d073620ea76fc9fb02193b560318ed18076024a6ecc3b71bb11ea617587a89a57187c1668fca838f015c0e34aad9a563b54768820904422ab276acd2b0452084c5564ed1977208546884d2b9a563b44102821d15593b466ad820717bd34ae6958d1704222ef26a6c38906f60c0a5ebcbd71a8e35341148bc497af3b445eb821317a13b4610a82111ae53ae61028c98931337c44c483949d33018c07e427584ea09c46594e9380ca01740ca45f3818617ca744c34f068a1e82623ce6317aa05ec6234e7d99022f540b78c469cc735c45e8817d18891aa63868685045a0af41e686a8950f005400481408bb7176c54347158782198a2e2c5c50e2909e61fb868b0d4e166c15781eb04f238f272fce23033138f61e2814715f60fda70dd1270b19268e0ab81f5066906b676290a103590ca61948e389047208c4d140238056008a348c07b0d2239ca100c06b0401079e37d81e70a761152411c14710452cbe597888b11020cf44484b6f96de2492063c0c7024e06b256cc05d15b2038a50ccb271431385e01d808e9c1b0f4c1ca4e0583a622426afc4e1024e357a6f4c5e321952be60a78314877f0efc57c4dcd8d560b8a6c5c3a7217d216e089885a84ff0f3413f4ac5958a06ea6c4c1d319310fbe1e383ee9b0f124c0dd4d5f819206ba68fc6bb0e1a2c82238c5ef08e212722e6c5670b99343e1de83c51281340e37a8f5499270cf44064b3b9bae2cea603c53b0b192fee2fa8eea8c7717dc31d4beb877642b25edc6031dd52ede1538dc8973f0f1440f4b7f85aa0cc2324c3b90c912df624184850bbe105a5bac50f0a2a169242dc11710b52dbe19e893e87df0d6c1f74b678b32167447d4b6385a60cca4fbc3cf13ed2d7e2ae851896bb0de41994b598c7e18da340c3c70c7e17dc7c84185830a1a0218ac3bf06292d461318b4d8a760dc25a4c53503c90a061408f8086e300ec0f2427f8d0a1c344eb83890d5109ee13f837104f52d162fe815b0e06277c2514b3f8a6a099a432c55f10c92cf61d084d50232068a59dc3b307b51aa61e286a88eeb0ef43ba4b358cfe068a598c04920012cbe59788ff069224b2597c33f0686241a593c00d002a023a543c5df0a3117665438cce8bab130422b44f58bb213d42ea4b218772435a121c39b04851e762d0879c963b002409d4b1985420a740338ea2962b004c00480d28c4f189c33e4b13806e3ea2565cacb00760bea3f5c7eb125a205c1a38890961710842214b07846602dc7cc4b038a6a14c41804aff881638823c0c5370b1d19263c086488cb307340e5829c8b8b19642e24afba1ca0c4a565c2fb1596078a57cc5e90c552bce3118f0a95db1374205848095d32b94035829a905f18844174ae585420a6c570c5650d952b765d58ba104122e7a56cc00b011d2b5652980370026033a568c47309a124361cd83dc8d731a240c2c67b0309165609b83ad033613847e686b90b2a24343ab49d7878a))) (q (q (ReplayFast.packedGroup 6 0xe2c747902c87ff13a4322438b8386416c8298393205a070c82d905307260e2c2e18b008717070c2a08ac90ac2416c82983930ade0e2c29f840320be411c30d438b838615041c584a51592158482d905307262cc416c845507fd14fe0e185410716129482d9053072611ec587845587ea170c57e8af7159e14fc58844038b8628b21ffcb0f0a3e170c57e8acf1622016c2e38efd1d4a175a1c9c38b03860e4c21c8a8c87270e2c1c981c315922cc4024905520ce0ffc22a84030262025402e907d0f71100e1bf838d0bc60bfa1ffc1c320aa39141c5854109920fe61fa85508727070c201843520c90e2e13b81c30a820e2c1c9904707fe0fe42d78b5f204207145b645af83862b242a18b4f169628dc0e285590abe009c57e8b530e7a2b6a1fcc1c3071609dc1fc8b4f038a40e21fcc39303860fe482984fd20b50ffe0e1838b04ee2b244d989a9038a2d7c2b1902d13610e4e1c9838b03862b241ff902108ab2d2c57e85590b762d4a1ffc393071640e41fcc1c31592158c8164393871609dc0e18541039207145a789b3164a2d7c7a18ed116d90e2e13b81c3159210741c59067038a2a942ac84428717188c0e183fd0c4215041c58e8f1592157c81683f88717070c564838b133a170c2dd89b10ab226da1c5c27703862b241c585c30b760e4c5b88b790b5e156c0a889e7170200947418b648727070c56485430c3e15645b68ae302a2278401283928717014c13b81c315922cc430f8b09159e05444ea802507162c14816845500f2197c2d58ff901d10e2e2ac838a87273b6c549427787fe1a644c381c30e3a161c1c8837f072609a413b86b320f909de0e1871d0b0e0e441bf839304d209dc35987b884ef070c38e858707220dfc1c982690f7609dc5a947bb83861c7421a8ed5018a391213bc3930b0e070c38e839106fe09a40e18277086a119450386b380ba03b4751427783861c7472280c51daa09da34cc1c30e3a161c1c8837f072609a41ff8ac916622d7c2ac869908721c6c82a80c5012e04c435947b988c628521c9c3ff03862b24833839308722d7c2ac8699935211844db43938386414c82d900d20ce2cc41fe8391099a12ec26481c907261a6422180f10106028c5bf46998726070c598905320b6419c564804906fe0e3427e84431bd2393c2fd85f91fda286453e8a4d151a3a8453a45cd9c9e2cc229fc2130dc10e4e0e1905320b62cc42a083fd0c4613341c984c3097607242e6853e8b5f2c341068aea87ff070c56485bd07fe17042d98b050ab22c321ffc07303862cc416c8ac920ce414c82d84fd0b6616bc221856307fd16be2ac855b0abe2e045b28b2915d615ee0c086988aa3411c7a8453f9c9e13f60e18541009212ec2648d3c88ab01cc1c88393070e292c1138a4e87ff16f42d98b7087f311845b8438b88c22c320e1c38b00e61ee45af904108aa1ee45af838b038616f459b8b0515c600ac2928ef7080d070e22a87b916be0e2c03981c90f762cdc571802b0a4a070c02884070d861b34333807904222c8c29f8b7307fe2dc427e855107f10ffe1ff86230c42187c2b186f50a3113f6506846516e10fe659b852507f201a42d78b710af613f42e38b770ace40fa2d7c28d0b5d1eee2de84548e7b09cc5494455871601cc3dc8b5f088a1ee45af838b08aa225c39e8e4b16da08547158ae68e7b1cf43dc8b5f071607245828b09042a14ec7a18ace8e7b1ee45af838b08aa089c6038b6c87171cf41c58b5f0f762bf422a85c1180e2d3a3ddc38b0e7a2d7c22a86230c3e392c5a785b31cfd0e2e39e838b16961fd42de8b4e87173f043dd85b70fea188c1c58b788feb115460347bb9f820ffc22a8623072218841c384bb099207245b689b10a76392c7a18519160a2b8c2b18b71053a09cc47587bb10de1084046820b16c223cc3fa8b23095214fc24088f09f8316f454649878b7a26c211fc05f047d1ee639e8a848a7f188429f42778076165c1c88387130e273456d8a07054a09dc3dc4ef79d0e401a73fd15316a52a4e1068051206e401a508cfc11cfd2746311855920691cf6311861f1526454c5498455180e1cf45b689d10b822c124e8c61f1dee41ea39eca9313a229bc22a8c070e7a10742de8ae7042a26cc83a8a1093a311546038a930e7a0e441bf861f20fa2744052826920de00ec37a81e2a0df16f4837507d8c460e441c3861f0b4a03a42b2829a93a31cf420e8d3913a2010483f8acf044e41f44cc507f80821cf420e8215041e267483ec05d01da14324e8c9d5041e274283dc46314192a4e2308a929c97188c29d8e4aa0eb00ec02e80f10a1941b60178406980f188c6034aa588c22de24f3c46113cd28462318a108e7b115439e8897083a188c31081c9087614d48364a3f947e16fc516453f8a7e417c1798aa50bc941be4d982271611194653a821314f9001624780050ca13fd60bc8ff48a230c1c246851094df188c30f828714dd411e0229046a0db15cc28c4455899a12ec22b815108a91ace25d84c90d65419e8298e44942b118450a506596be2cdc722905320432d7c8105053899a12ec0e2900d08b52d7e0e4853516bd41062b5806f207f111471950398b862bf27a1c6230c420ffc7a150358c3e1692816c5c316b140a6310861f0ad20cb43024b0f8b862c3a2d7c6230c3e16ba810cac90ac62dc42dd8b0496bf) (ReplayFast.packedGroup 6 0x71c1c38a6f153e11745678a8114fa148c10f90830726194418c8b570b921bf638587328ca3130c26489a91376181c24e89bf091e259a1c9c393150917263768b430c0e2d6a1c9c21f2012420c29186210a921cdc75e82d90dda1bac3858e7b072619a423a8651148a17242f28b130a6e28fa328c5471499172683689c68a8f040c0c380390b91117671581c7870e29bc0e181c70ca22a7c53e845d135a2adc56f8b6516c2243a22ec1c30ca2264453a8a71030218245b08523150a2a747a989a4885b10b424f41c7870e29bc54f845d159e148c48f81c709f2181c4cc8af115a628a42a386fd1cdd266653e81c709f22b3c48f8a210a4639bc71f86ed20e5243e3038b6a838f29d4567891f14fa293429181c688bb0e1c53781c314f211745558aa30426243c51884f9038e2942487c1c315562a8c1098ab7121e29440bc83091da5243e0e18ac3156e0e341bf82fd0976132427c8485144a11ec487445d94de117427c8a31122b29bc0e1838d06fe0bf448a445d94de0e1c4cc845c934b29d40e38a4c9333018c2b78f770c351176537845c923f087c1048ad288bb2a1453e8a8914ea132c526438794de2a7c5468611070e11745674751963e0b745b4445d952e29f21ffcb5705ba2c6a1c3ca6f151a0ffc54f89990c22182c22e81c3071a0dfc17e84cd098612ec26487510a6600f438d91690832127424284f9134a116c1c380f3139a303a1c3cad709860e1c264849d071a0cc425d84e9123d26962618387097618442648533007a106424284f90c1645a424e838d08ba0cc40e1837f05fa188c30f858f09d2191416089cd181e2b5c48fc8ff123e1a6443f491f923e2b4c52d8b2c923f0814578830d14a91d465468a9f07fe26643058a6f0c2211743a884c9097612040e1838d06fe0bf448f4751871a0e1c19881c306fe0bf455789a515ae11dc5958aef0ea22e0a56bc38d070e0cc458f8adf0ea22daa4d2c38d070e0cc458b8ad70ea22d0222ec1c3071a0dfc17e84cd070e12ec2af8b1314161e9c2bb83330a6613e422e8a31123126665468a9f14de070c1bf84bb071a13245bf89a1132a26b45a5861105fa26ec16e89990abe15dc2998481134a11dc48f4999937e070c4ca89a1070e0e344cc83310ea308143a84b7f94de2dfa5b2c1c3071a0dfc17e8b1f16d208745b24b7f838629c444d821d14f90ffe54f8a6f07fd2de61a28b9e87ff0e1c1bf83ed098612ec30f83fe952f0b7454b4a31838628c45558ac305be2892518ce8105ba0b845184b778abe282a524c1c3158e0b6c524480182e21fec0a7880096e700b47438e7296db014c7c74b5980a2390a582c48f11312b3e0e18a7094df2a7c5b68b7314de2ddc58281c3154e2b3c104889a94f3070c291851f158529be5b98b5914de29e25accb7316da2de45ac8b0496f32ddc54f40e580c23974078828501c92dde26184bb0c3e0fac1ff4b7396da170c5464b7183860e44266837f0976115c8a64b6d8c2e2a7a47bc59d0b3223da477c59d11dd2d9616e887896c30e1c1c685e7066239d25afc34b13cd2d761c4837b05f52d4e024871d202e40025a5c55b1fb215da122c1d304892cee1fe80b31e312cde1fe80bb1f152c8e62b8ba502de30ba3ddc0af02711ee63dd87b896230ff429d8fc887f70ff41fd8002961f003476b45ff87fa17fc3ce47859e461e145d5820d195d1e16113820f17410ff61fe8784961b44646e9814296130d5480d4b01892a337a57ec39921f52bae11682bd05412b9e272863290630e744184023843a008a13ac0db04e90d4e1e3835284eb09d452c4ae387462a2a1a9c35320752b6e1e28662956327fc10382211ad121be4378ca6912f33bc44b8cde94973dac52582170436080c6ad4a4b949608145584ac9944e335a31ac3cb0c692abe0e18ab7155e11dc5614ac188ca3392552c0c508ad23c6478858c95270864101821b1795293e6888d1d041a2ee2525cd47041235ca51ec80d1e9d26c61d289b0945b34fc1078d1a94370edc7df4a1587520fb2506c17b1849281e59d877493cf3d3c6eb874a936f04644db4185879e0d6c2fb8b5d07dd052e0a5818493c3070c80147718bc61dc24eac1d30566347213ec22b01ba09f24dbc5d7186926ce27080c3036926c61a98fdc933b1384890466d859a0f3c3364987811a0662479cded034521be5d98207196d1de66788ccd05ba327a329ca3d0ca51c961e78a1a8a27037460e4505892a3222200c2bb1c150ff6289850508020ff43bc84d910de115c2c780c50e4923c6341858e91d7138c24e47f58fea35fa293c4e3093d08f62938ac0803308f400c489788d2301243ec4611a0d21be26c912a90a70afc6e743f3874a0fca418c3b907b520ae01b88528d23149c34847f59b1a125464047e1863a3dba2c0c57d0b020a823ddc117022620c23dcc87d105604543f0473d80c23d1a38fc04f005205d410e807a8d67149483646998d32316c2498ce68d3312442478c648baf175c61884771879175e23d847919b517362318c0a8b5f086c10b8cce8a7f118c60244fd887214cc7a64393806a10221c5c04903861c7c83142778ad2186a0e1c39303860e2c56485610ace09dc27e81c5205913f65528b4e871713f41c583930ade17340e144fd89fa0e2a22ac4351f39100e1ab8e4e87170e4c0e1854107fa188c310905b20a6)) (q (ReplayFast.packedGroup 6 0x26466bd81d9190526266098c1906222fe24b3c36107d9247e5278bd1040e351a48ac1cb0392194a400c5990ec118de00b801f02c518ce28a850f0c6e2004319490f8772347c87d48f389b2433237cc6f915ba32bc1038ca090f7072c0e78f8c8ebf1d7c755876a8ebf1d7c1cc8507001e007c28b83b70e820d2415c887b09e2135c26d85e50efa05044db873090f7437487a878690f3135c86e483187322d7a0a5c4a9029520061e885a889fb052427e47bb8572372224ac69919be33cc24a8c5c8f3b31cc6368d308e07056c38147918d1a1c5c86b4779886a12723acc4e717f51d46007801f039e072417e82fb0bc604ea3a6c52320e607c437680011fd51cde1db89c914350b6e16d8e6f02fe393235cc6b90dcd1c266ec83688e03118460146ff82f22ea237ec461174d1b9e0e581c90dcb326c655820319711ae60e581c91d7232a2357c3cd0549195e2ae8f568ca30a841fc829a8c63283c0dd41b9828a06e2268c63d09a117fe11685fe8c5f08b457582bd0bff0a6c6e58b1104c5173e1ce88f3106116b62429143090113f61db84fb8d7206ea268c4db1e8911c678186e708750dbe19087b2861b00a410380510b5a3d7212fc25104be0e52184c029229d0b5e27280e883b30c341848d52815b320c1858c74800b13f41b785590afa16942ac852f0afa163427e915504ba39dc12d824d0c62185c308860b0ca210dc2808fa30c3e18fc31783951be20b1c17985ff051a13ec16b85cf08e202b40ec84b909ba028c00241d98c3e12042688449000b021450c82390d0604f47618bf10d5e14b439981b70d9a195c0ec88070ef2332c66a85d700091abe6188c5919920b6c400408581160214010436f8afa15642d28fd107a22744297858d0b1e096c12e8e771be20dbc31b84b50ba902b660786e50ca210dc2ac852f0afa02b44e88fd10b4a0f4427386af08e20b2428d825b1be11b962be85591fc51b161068eec881300bc20446b18056014437f43fd813e00fc1fe41f78a120d5c166850b09fe07da34ac5f70d8919462ac8f948c8f01a4215462d82a6055c59d42ed8dca125417643fd87fa3772208c3fd0821176e1fe89d28b930ff472f459587fa26222a8c3fd0bb5146e1fe879c8a330ff42ca44fb87fa1ac2264c3fd10f511761fe89a6889b0ff44f943ff87fa18b21b7c3fd06dd0fe61fe8fc887270ff434a41f787fa07da1c6c3fd0eb10e1e1fe8e2286ff0ff4879437587fa1d3218cc3fd1d3d0bce1fe851880430ff401042778a960144291821d005209dc7ae82f300f60d0480e907285e7148c77c42778a96148c10e8e84838f01441ba8b58824b131c72290551662071c0928de102620bcc7a841258a8204941c68cdf038e2e9c18c8e45089e1f9c3c8827701fe03dc7948cac863305f40c08c33208e332a092c1c71c8a112422784cf0092415438e8b310a820dfc8238131024a39241c38cdf174e0c645eb8cca870f391422784cf0386418c0348a3901ee1e921bfd0551c8a131c59885e31ea1071e1fe8e45089211342639055166201242a081c906fe071c04a80211e263bfc84b8ce30b7a33820e3c06100be071c0318cad18b6338c7508ce086ff3914263905509ba0124598837f0aaa0174601846509fa339218cc1c3174e33841138229042a32ec6658cad2062202c0338283180603dc27d427783d23914263804920aa2cc42a08319070e09dc1c68ba70422332c8248f011ea10e361fe8e45088e2cc42a081c90aba14642ee8428870f13741bf806300ba33846018f4d15810dfe323809486330ff40f48449098e07242b7821304ee071c04a80211e263bfc0c59097199509de51c8f010aa1071e03183f9199503960318e0881230114802404b87fa012c18c81c703960e1c2b78a6f0c461884072861b0ad21c2428c82770a720dfc0488b290b622c921bfc61f0de903961fe81cb0c46188429e8f431d1e039413bc1c31636087c55940e5838602445558b290436088457b89a101ca11a450040918386087c1128229157e2a9c4ca80e508d227e2025c1c71c560ff41c98319038e072c1c38a6f0386188c2668621098612ec26480911f2e152413b837f071a15a428c87010a3628c475e86eb1cf619a48a0841f14a22654025832d189d0e3626484cd0386130c25d8f9704ee127444c437f838e0e4c04884c9099a070c26184bb1f2e09dc5378387063215bc1bf838d07fe179c24e89111eea186a1ffc1c70122070c53783190396188c1bf838d158e15a438082fd10f109de0e1848d091e1244563902914a10246537831903860dfc1c680910dd20bec43c83fd14de071c310862303960c64048853d0a321ba426484c30ad212741c98277160a2c6c16d8a3684ef2924596409187fa0e1c53781c70632072c2b786230c42024429c82770a31024653783870a46071c1c9856f01222c945a78b7b0a923af416e86ed0dd638fc73d861b03ae19a40008a65083e1234814409183860e341bf8a6f05fa0e1c29181c707260c6448a83ff1462152475e80470dda1bac3778e3f1cf619940ea866914fa0ff40e582dd116a27ac53589bb00d6040c0c380210f7602421c9c319070e29bc0e1837f071a2adc58f8523043e11745a38ebd0dda38fc7378a3b0dd20bf43a888788633071c1c38a6f06322ccc71581c3156e2c7c10f8523168e3af437e86ec8633) (ReplayFast.packedGroup 6 0x9c67987870d621b3c74b41ed99e62a640f68ca51c8e339c39f8cb5009230fc2538bb1004e05f43488cc510ee403c5fa82390d62198432784611a0e02ac146809b01d51ac602880768d2307b465284a717622a6439f8cb5041a30fc0be802700a2122484a8c65091a01ec32f85ab0e5e405478244a78aaa339c21c853308c23d3468341ed987e07b465a84a71e52331434886b10d8a2ec2358c2190f491a4621986b0894f3ca466280310a6633cc253843908662ec407f8ce702fa014c23086911a0e34042be84530b19129e7948cf3198a129c5d885550d6334e443e8ce6894f00c4039821902fa03fc03e8e8b0cc2340471f823c83db0754673843320f2341c2d984a71a01075603f8cc504e22ec410381ed01de2d642308bf50cc2341c71f828d1fa2075468046939c8e339a32cc18119e507b603f8cc5038e33ec1388bb1040e0144358843319ce07b42468e970dae1a7c333872f1ce609bc7888bf483db01fc66281c719f609c45d8820700521ac42198ce719e6122463281ed187e014432c865f00f605b4759465980fe33140e38cfb04e22ec410380290d6210cc6738cf3091231942d58f270cb21cbc04f816d04de11845fa8d070d263f4468041ed80fe33140e38cfb04e22ec4103802919e612246328051021e3d6c0be86610cbe425471f848d03da1964685861503311ac60e38cfb00fe33141388bb1040e1e92138c05d01e23f920e3c0db00fe2a6c1388bb10b6e071a138c07f198a03c401e86b119ce1184683828d0e1e33cc673807f198a09c466a8fab1a191b1601e809284e308242a584cb1fde09c2358c03d00fe3314078805d0d3710d40494271987e061c632407f84e22ec403f8ce700c6170c7958cfa84e309c466e852d04061ac2138c68f0052014403f8ce7040610cc34d8c0b04e24164330865f1c7e16ac11e81ef1a0213cc745902317e91a6e03f8ce720f21b14683407f8d3601fc5d8469b80521a3c2ab805b040611846838b590ab2198432f8e3f0b5608f40f78d0104de3c3203fc07f0d1f170c67d407f8406118c605805d00fe2fd481280ed0d861ccc7f28cdc80ff118468385c319f6156410185c11a0234342be861100fe342c347904e8a8f402467945118aae016c2a3869b0da23d742888e969343128c34c88988d8b2d6474686c4901708a45d847a999aa087c65285011a023e8c2d88d0684db15bc21d826d196a082465285010f2716f4680426d9f4615ac683826d08ca302a011cb7300462fd41fe8c3e8f0f019403486988eff00ec813477d86420c6c0864771833a0dfc7ac475b857a03ec06288a08c5f0f341bc82d305aa0dfc3174751811a065a3a2c4e70e891d3e33a8fb084bf070c12f474d8386418a048c1c30121061631f81848db70aac36d474582b62f6a39fc1c320a11ce60e190328e63070c80246c580a21b12381c35d0e0508fe01c823e8cdb0d5c336439187060e42395c1c320211a5631e869486e314d41b843bb8b121e4a13cc3bb04f1044601981108e0b07a47c846e78386297a35cc1c3101511361ab844c8d43087435046af838640c2340c1c30f5111761ad868087230e4422e463785aa174213fc27f0d750a8e1e5863f054518ce4f8871d0ee118ae1db8f0e8b8b0b4c0a98eb4862b0f441ca430f841208147fd8cfc8617191418581670ed50c2e3af81cb1966136c185833b0c2e18341ab85c51a0e1d0c39c830f06220c54766873e86170b640e48ca3039632cc0e78cd305fa0814308860719f2341c185874c8a57185c669427585962be20d0c1a1032109ce13a8a59181209cc5fe430d8a560c32312c1cb0392189465b8ca70406331a313c203043635a2312c6250396072430b8e788c4b072c0e486e70d72085c30ec20b192d179e527820304322f1a2e7c3b719261dd20e6c1cb039a1aba2e2c1cb039232cc651820919f112ce1ae8b4488cf166c53343c38396072417d432f8b8a445a17dc6f90c2e194a0ecc1cb039a073c5398cb714ea41aa0dec3b70c61059e0ec81bd02ce1cc43af875106ee0eac1ce82fb078618f419743c385460cba17dc74f05661d020ecc33b0e620e743af83570ece1d041d98705037a1cac35d86850e8906f60e581670ebe0d8c38181c913e21cc43af84e3037a0e741ea82fb06ee0eac0ec832f9b921e1a17dc3b7073a073c0e482fb021e1e1c3be876709aa173c31381a2837b18f42fa863282cf059c272863d09da1dda0b3c167037a1cac1a7874083b3072c0e682a703b22dd414e41bd82ce1cc40e4875f13e20cec1ce81cb039e1dfc3c3877d0772135423585e7078606f41bb8625065d06f61dc861d0ebe0e740e781c905f6043c0d1867d0d0a1c3425981bd08ce18aa1e1c7870efe29043b341678e62059c1db81c90ebe27c41b1839d0efe1e1c3be84d50bce18c40a283c3029e1d9a1e1c3630396073c75a83c30eb5179e0e581cf0392179c2f48767066a0cc40a2837703760bec3438517821e2cd20b3c75f0a1e072c00b801f0a2e073c0b3860506ae1d441bb8163065d059e3af801f002e18dc0b387670efe1e1c39585e914b918de0e583570c6e0cd240fc345103d26665318d0c932b32141888d9e93233afc26b90ae8eab33f42e18cc68e8f0e745508a8e8e8b0fdc3b341d983b21d1415b875483b30aac1588746815b26440ec80ad18f9076618881d91a8d))))) (q (q (q (ReplayFast.packedGroup 6 0x1c630b8d0c8033046c2af8f951a0200646628287094d00660128cdd005641643308e3f003211a465290771a0d009e0138bb119aa2a640388ce700de277c6798091005232940128cdd2106342c03dc6111a1901c60138bb119aa157c20e80711f6e26f46058c6502ea065c25180dd0fed01c60138bb100a6335454c80290b9a019c69c80911a0e32942a7830880532a6454e821d044632946628045201e2d2414182e91bcd009e0e580610072394c01384f9020608fc21b802101be0392013c0611ca6157c50583cd15321cac652803919aa072c0128cdd20360ccc1698021004e10dc673846318163ca404f8cc517ea085c23e40278072072c030855f14160b4c0108e5315321cac6528fa901be18bc08d841d0946226448881d3118d009654c8027008e00945d8802900e233ec21c8cf30dd2342c03d8cb50abe1cac39e806103fa282c6528cd5012a13e45848f6d05ba1a64488407b80e233ec0128bb100f63314138869080f700a4013807119f633cc0128bb1087213e434c84a318ca01fc652904919aa082c3824071804a2ec42e18cc50d8a01ec35b86ef00e23294291820920e501ee0128bb119e600a46738549004e19a42318c65181608fc07881f080e316f42e18d01038a3312014c0251762155421a807119f500960e08cfb00f631940128ce700da391a012c027038233ec0148ca52092335454c804700f6319439c8cb50422040c67981810392118c605806507fa2fd4012807d212a197c24685ab1e0a0c1c0b5407b804e070467d8cf3005232948248cd5030201cc54c8145032e01ec67384a30d323b9465a809100ce04943f48223198901ee01381c119f600a4652904900e605140cb8cf319aa060429980470866391c822904d0dd2106400a8cb51a1611d4108835105b21bec34181388053070467d802922d2339a014c1c119f600a410c8207198a32d479485cc8053070467d8cf300a600a40e38cb5013631940bb807b0cc2197c71f8e7b0cd2153c68385cd1e520a5c6628fd1047a340204dc1c7196a072c01381c119f633cc014804702063c0c0358cd5004222d404d86610c9e17340e58f2907fa33148258bf4838f00a40e08cfb19e612246328463181601940ea41c1838e070465a41c780e2147c2068277004e071c8238ca4838f147c28e865f0b5617b413786611c7e09dc10a807300fe00a436f81c7198a08e42de8d0d1a020fac22980f70589147e28e86650dde085401385791a16147c839451d8a3a2d64652451d84ee01d40134277842a335413b8ca50a3a196403e451d8a96009c32f86650b561bbc7908fbb18ca342c0818579224a1a0c774445f8e9233ca0e0c1c10c950b6e1138f37198907c62e18cc48383170c66288e10f2501c6038833b0ade009c374861a80e3009c66a807100ea3292038ccd503e232d40e08bb108be01c40138cf305b61c9c632445f82da18241ae8e5519cd07c60e08bb1005201c401386e91a16147c02881f102da3b8483941f180fe33140e08bb100a200a403880270dd2342c28f856f20e607c437683070c3238fc1f58f9f03ad0b6e0bb87e68383009c7a3805d00c603961468c0a80e3009c0388cd500ea3294110820917621cf465a40758a82411a038c027008e08a410f82131762329465a877f0a82415409881e48063018c146402780ea33140388cfb187e2a6467980311762009c67380e519aa070416d8ca500923c043a68d0b196a147c10a86f085b701c467d8075198a009c67381c119e600c45d88c3f0a46088416d86f119690b6e0388cfb00ea33140138ce700de3cdc32541c18a96151465a8d0700de3cda072c02719ce01c467d8cf300622ec403a8cc5187e08a40728ca504ee3fbc16d8cb50a8a0c1c68382871c3103960388cfb19e600c45d88229004e339c03a8cc5187e2a643a68cb50a96117c33286ef1dde340412b85b71d5e341a013cc3f19e600c45d8817d00e233ec0138075198a15240728cd504523fbc7718ca50a3a071468040e580e233ec2a48c3f19e600c45d8817d004e01d46628a9901ca32940248f011a16147c23d8ee31fee08546328cb500d61aba072c17d0c1100c6679866f194a00c4673807119f615242918075198a30fc0728cd503821adc377857104121b1665a8fa30c9716dc68341c180e233ec2a4803d00ea33143348c651fe6040607885cc81cb087c7f740318cde329461f807119f601d4662803d086a00c466a821f1fde150c072403180c6024c0798bf501e2302c04e80950a4600c40e0901318ca040402a864b04121a4e7158cb48c971cec1ae864b1caa1bb48398cb48cdf01d466285011a0201c40f6c5bd19f5046e7158ce680eb1a3c038cc3f00e233140f68ce7086615545d88027208a32d403f820d194a0124723905500da11d4632816f020201d4330866f02362d220f6c1ed0b9901c60f68c0b0a6601c45d8855508723d34362469198161554673853308721a42038c1ed00e21a4a362cd070d6311a467346939816118c349407183da302c0388c6500da0a32348cf4d094f11a46834071987e33cc0be81ed00e605140c88073024a32942538cb500e2081c21987e6894f302c037828d88c6339a092c00900e633cc43b812509461a6407b8794824b21dc82b841d0866413482a81251ca107b661f81ed00ca0174034806718ca2ec46738cb502de) (q (ReplayFast.packedGroup 6 0x15dc00e807b01e210dc03f8db908c6307203fc5070a1e15dc5ba87430eda0b0c00e852a80f7072c0e480610c2e34bc5f082071ab9007639181cf03920cec1a4834f0ec21cb41d582fd011a01ec3ae8017003a03ac289407d8732173a03dc1cb0392184c3088aac80ef072c0e4807680ab07240e580550c1e289c7fd4077994e33f41048cb680e3072c0e48d6b1a82081c5f64061839607246b68d43040e2fba02acab113fe346c10a8d3e809f1da406d81cc809b12ec25e8df08083072c0e483c310dd00ce4dc83dc806305e40ba8ba8805b1e1430b8cc71766083465b40299caa3d02013c3b921ae0ae4360402583b6176a011c32b064e0e5200cc019004a009c2228022804f00a400c8cfb0f261404652802d1a0e3e8c65a801919f6152c0128cdd006a009c0188d0b142233ca018c02519ba009c29b8e03047206da016c0190b6e33ea013c0271a0200c40168bb0806300cc65a801919f62a6454e8227045208846628cd500623292016c023003233ec012802d194a086c1368cc4805b009c6808033196a01840168d07003233ec54c8a9d0a0214ec01d8f0b198a07944f085eb04a208942b58cd519ce1b9c3f084690f660a4c6054033803233ec10a8209041e2ec46528501198900b600c8cfb006633140168cb5042a08245d88501194900b60198cc5003233ec54c8a9d005a00c47d18ca504422ec2019c01919f62a6454e8227041e086c1128bb1196a329466a803b0bd607fa016c01919f633543d4880a8047008c5d8802d153a2a6400c8cfb044e33141148cd5042a32d41108ca5006234042d88d0d1a0e0b6c14390e300121c1c18d831d205e40aa018c53b04ae415c0f0800b00120bac1728f651c72142411b87e103f100b6016803319ce009466e8023176200ac00c8cfb0dde19940184033804a33740118bb10056006489d8cfa8063416460590790c9500b60128cdd003233ec2908ebd0ae2339c00c8cfb0a961a4a011ccf30046006467d802d19ce15240128cdd134213e47038c3e804733cc0118cb5003233ec0188ca5043e335439e8c3f043633147d18d07005a339c2a4802519ba3b9c3618e7b0cd211a46328c0b031639a2018c02d19ce008c65a801919f6009401d8031198a089466a8cf307ea404c39e8699090e175c2518962806300ec72e85cc805b1a4c011c0271a02008c65285010053331400c868e804f00640f64023803233ec10480230dda009a011c02319ce018c03f8cc5004a337400c8cfb0e1639c45fa803701e6024a013c0251cda3372011c07f198a006467d820902021e9200cc019196a008c5d88027194a01fc6628029187e00e4016818d0e1e302c01980311e8d00ce00c8cb5004e329403f8cc500462ec40148c3f007200b40c6870f181610dc146402d805230fc0138ca500462ec400c8cb5004a337466a820519e600b421b8ce709961444632402d804e329400c8cb519aa08140148c3f00462ec427c888718c900a600c8cb5004e32940128cdd00e233541028546804f33cc0118bb106e20b640128cdd004e41241fa8c3f1a16175c27a8728804f009c0118bb11fce339c84781c9003232d40128cdd19aa00a424684a31d2e1b44369870b1c6a00b461f905f020608fc685837f0a5211dc2048bf4805b11e4256402999aa009466e8029187e00cc0bf807b0962342a014ccd5003232d40118bb11fce339c2ab802519ba417c68584771fea1c84632402780462ec47f38ce700ba1732011c091003232d40128cdd0056008c34e866508bd008e00c8cb5004a3374015802300521b32011c023194a006465a821100a2009466e802b19e63c24685802d09e614940f78d01004e0be47968c3e805b00942038cdc8053199c22f402784de006465a814d1fa2295c66240238046198438580250e663372011c019196a009466e802b08bd006601380231762009466e8019187e2a640148cd50d4232940168cc50446013c0338731008203fc026404f804600a466a8bb1005a33141118019004e03f4026c1990f1100b600c8c3f004a33740118bb1005233543508ca5004e00cc794887718162fd4026809d00ee1984385864f080e02a427b81108053008c5d88f0318ca013c0128cdd004e006461f803300ee1984385872900f9009e0118bb1003230fc0bd816f19aa3c0c6324023804a337400c8c3f00662a643958ca500462fd40138c0b013a00b46628fa31a0e00a405582411a021e9c21b86b0805b302c5fa802519ba08ec4f180298cd61b1c016402780c234e4683846100a9008e0128cdd15321cac652852d00c2394c2af8a0b079a0c1c00c8c3f006e008c7948d39051e03b41ff8fe9011e339c0a98cf318ca0164013402398160184011802900ab3cac673402998ca01540128cdd15321cac652852d0abe282c1838019187e107467980278d3219ca011c037004a337454c872b194a157c5058061003230fc7818cd52116339c6799009042e33142348fa31a0d0066013848d00322ec47cd8cf30e421a6200cc02519ba00ac00c8c65009e00a4652904920be335468581750a52008c03b402980323194014809180e23352014c02519ba14b4015871f0047198438584068033009c246855f00d6006470e8ce680332a640358091194a3c0c66a855f137a00a40128cdd00e6072c20e80530046302c21e801880fb18546854027804e) (ReplayFast.packedGroup 6 0x7be2fa81ee8c9f0ae41ee464b873a1eec3f64635873206f2318cf25162a058a184c3091082045c42c462f858217b2124c24916b917b61d390c287df0e9c160863f07dd0dce11985ec84870e6415981d304860dcc171462d9d5a2d8c09f4625857e430230cc721066918261db881e8bff036c3ad45f9856a36222f7c3b91f7d17b61e68e948bd7037c070802084bf0f340cd83af045a030415e825f15d50e6e1cd88dc8bc3037437b455b88820082266c3a705824302213c565137908062668200877b17e4213428d877a0a3213ec4dd04f9024629d809087c7156c50142f785ee0f8a16ac40b157109de21a827683c30e9416a405d80ba07820e7c3cd039d09e61a382788bb305b43dc45d78376051433645cf822a240a2e6c5dd0bc2026a2e4c60d0945169e54a8cd28b131834250455b93be3d9c19084a28aab00f420d437586ea323a2a8c31904c5153e2be85590b4d152e6068c170412304a120c9df1406056c12045478a5e2cfa296c4b51de114ae53689df088508c678682308a53139c4fb4525845e028a290c03d0072120a118c2310b51147e13484f30b1913de5ea8d710422352a10ccd551b2e0824692420f89ee0864107451d8bb2146e28d82131445146e6508205195d13e65f38be509f236aa200c2bb045a0e9c868840082d305a45c38ba502fe2ea228ccc471cc606040bf8b8a8a2b13fc7e94513845a2a0c049803b142d144672c89d88a1f2f540bc8b948a0f3ac47a644f982fa313227bc2191791109e213805f094513d61e1844289e709a429d8262899b277c2af89bd1e71080670c860b0abe080425144cb80723b02258c43b007a110a256c4210ad9129e76c80d88913159c2ad844285db154c176447d92a6242c59e885088f324a44bf8b3d10c1117e5438194889b0e743cc4441833a2b42217c03d008e0642209c56d07d11046023814088134154875826a846308c413443158c3e08b418a440789fe106a1ffc43d088615d420d43fd875e0f7a0afc15f02ba00821facf6d1c561c0a1f5c4b720310fa62c5858901350f9e5a48b3108810f96303860d05fd0f8e0e18a2e878715cc2ba809a871b36ac647817717c905660ac838c8727056424f806303210e360aa8020870f098c133852f214501de03b8d1a86ff0054004813e86eb05bc626436d881610f219cc2d306710d462ce8eba86370d5c80d4317862e1c4a063c3af018d094e124825307290c3e0868020861712fc7a843098226045448d42fb8876159c3e242f3869e0d2c43f42d5879618fc886425f9b96098c2ff82d504bd08ee1dc823a85d718fc86342e987363e82019c2b100650b961db82a91e3a050a16dc39d0f750b161b08e9a853b103c894428f8bf217bc04d428d873a053c31841b5875e03040da428382ae032211dcd1f0475032605b80c9004109f62058fd708ad07360a98157039909de031842f094909c608880210826120a03fcd5f00fd09b62cc8a6684a3136c27442418c06128a11fcf3314c108f608e81cc84770e6c7de4237853a03c415242298926123c64342278466028a10cc21917ba081c6944219840a08445dd420f9a2a08746ac4045808a2d22105c3811be907fe672848f19dd07de31f863483e30ac46e441ef8c7a2b9a0f6c59904f907860768a52801f003c3b841d9801e0ff2042c00f01090756007862c839f003c0fb41cd801e2cda0e5c00f167507260078410838f003c2e441c1801e15420b3c00f0a3505360078518824b003c226411b801e0e32088c00f070d0406007837e81cb003c1ba40a9801e0e4a04dc00f05e5008600780208123097c0f1405780ae3c1a03fc4d909d2130433880c300f743b4479400f8e82003c312407784322f3a038c20d178501861058217176901562478d84809b05cc0be8b948083136c766401d977e00746b3820717d1007611082091799005e1d685f2801f1c8c28a850f0a0e005c15f82c10b520074007874100c2163c2d98070801f1d0400b801d03960724007837707c60f1c3b3899903b20c3c653400f8e46003c00e801705821ddc07985070a2a163c22d84cd0082072c0e48df107ce335c6538205196d003e39180170582141c28a858f01e61ddc22c801d001e137420c843900ed010628385150b1e12f402a401d8a2a1c8c00b82c10a0e0fa41f2804d0b1e1d0402080f3003a01546f8401d8a0e14542c784cd00390156267801d88b61dda00bc76b002e00743c1404f85f621ba00fc3f71bae370a00ec4d102cd005e00b8599003a2dd43c1875f075a0c2c684401d802e16645ba8d090ed6059c3224017802e00743a187230396072437c808d0ee500763b68b750e5a0a9c1db801d0eba050c55a868506da41a200ec3b70e460a9c15e87430ea60d3c1cd86310e12051c02740178eda2dd439182a70a1e141c0e5801d0eba0af43a185770ea60edc1cd8017003e0154396834f1ff618c43848145028e036c6fb876880ab0e6c39182a7039607240468ac900aa0cec1b1835d07b220043b486bb03a61a146e38d1b0622351200fc723057a1d4c1cd83b70e860a9c305861710f61da41a183d90d761a141fb872d011a245200bc5070a1e1c8c00e875d0aee1d0c5ba876d0396005c00f807f0c16185c43d8769068601ec6ae8db1011a0c440b08c8c80ff2dd4684401d8eda2dd4391850f0a0e09bc2ce82c30e86))) (q (q (ReplayFast.packedGroup 6 0x7c414188f486e70e742cc87bb0c920cf444641e783ce23740d981e712520e741b9875f057a0d744578349057232e21b9c03311f9079e0f381b2855b29a407d41e783ce0e743dd886883cf079c141c39d1baa1eec2ff41e7873a1eec1ce81f110e906ce422839910c2243c41b41b180d23f1a063c6991602006205bc4d9154902d61e68aea80670edc1ce8032815323047028906814343447ff4093810a1f4402087d2810b02146f287d2810b1f043e982ad07e21f4c04284d10faa1b0c3e9808509a2257449781db112502163e984ef055a1f4c05480851e6a0d740958193028a0a0c26d81b103660f341648b190b2e299a042c7d306ba136c15687cd0d06357c04282c9012627340cc819702ae076405090ee81270d7426880b50126031c1bd9098810b1f4c3e68d5f0d0602a41ae84db21fe021426081e7016e384c4e78eaf05920dcc3da87690f550dce16487af0f461664362409386ba0f3405a829b054237f437a90a70bca186c1968193032e049c049433f8be218da063cd5f0192024c08e8198816b0f340fa8f3114fd02166af90ff010a12fc08e877e81531f4c05484db09a2173c16488dd0bf222ba054c35d055a0f3426883af0152196c06380b5002a07d40ab89a3010a065c305851304aa147444e42ad8fa6379415687c0850704ac7be835d02420a0c0c942ad8f7a0cfc3e984d10faa166c88b87190cba0ab43d543598d9e22ea19fc7bd067e1f241d4837306b2167c3c18e2f0f8d0dce3e486430fa50cfe19f895909a2257219fc7d50c821f4a0edc33f04e9067e1d58355033e0dcc1668fdb14fe076a22fcae908bd1e0e06e87bc8b9f3b1485081ae823304642e787818226045c424477f82a63e9a1dac193032e020408842ad87320ab41da43178bd20c5a1b9c35506e51dde1e6912284a7070c129476b876e1daa302c0bd0c091c3e1d3870e8e7b02e439e476d828a1db23b9c43d0cae1112042c0851bbe00823a4c74903311dc60468749130d019e033875c8edb0d940cb42438692090a3afc9290ebe250a3b5c3c5078223a2090c15302411da61a489d48ebf0cf4503447da1fa11f239ac35d13460f3439980208d871b0c3e340d78e62004c71880d6811704b40458198862f0c5c39a45cd84661d7a2d1c955029e24ba2d0c5dd0bea262c2d185a102ce1734581861a8ecf17742fa898b1386059a3aece550d96157c22143db9caa1d743654373859a29fc349819f833e0dca18ac61f07a227141d582bd018a0f6c7ac831487b70eac11682bd018a08cc302826909e60f6c0104761888e0f0a119c23301be112405980a28ebf1cac07e80ff01c2072a1edc0e107b51d762b484a28e7f37142d2462785720ad43d74219843228b431382188b7f102c21d417b82f61cfa298c531132516e63f388090686204202acd8f00aa367a2daca090b7e16d42dc8dba8b7f36fc2df8dbc8c0b0af411683ab1671140e28184ff0c091d4e5068b988e9f0ac400f46c1810e1b023a6c987011a1d0c07e874983b2065a3a1c08d01fd0dd6349819886a30aac1a8417b86ea05ec0ba8c268e83292c7f88a6c8e7f2e745f28171171d122624486048e7b08bc7cc403f9d8200fc01c80f48e770edc51e44dd87824312138c4dd04e106b61d481ac8cdf0edc337430f810e063418741a183420b0436d81a1057e23e236dc6db11b106860d089588e67054c5b146a588161cf473541a183422492171c5bd199d06860d08285869222aa0d0c399054e0edc1ec86bb0d0a068415e814311f106861cc88ab0e7623644ba83b7054e0e641ec86bb0d4a068439f88f91156074c35e86ab0d0a0a144128831003e06ec4c0893f028a180c29482870e6617ca142c3d112ea357c2f9899d06f2043c08e82e3059624fc2fb835d13460cc40108285160d1cfe46c82a701ba0d420d0c39911561cec153885f07320edc1ec86bd0cfe2cf44be86bb0d0a06ec0a281a1104a20c43ac898083430a9c38480db07320edc1ec86bb0d0a06ec0a286bd0cfe25ac368808d03411cf622384590f0209f239dc02713091cce1bc8fb28e630034004816a8e53074c46c46dd99da2eb40be8c3881a3019436e80d08b8f30d460f8177170d0bb62e382ec8e0f1ca438388908e5b01b40b1400b80162d52395c08901060082394c34d069e241a393c1031d21013673e804d184205dc5c546918d22239415788908273002409c472382ae054c080471f89fe1bd4466471380d6065a387c2c11fc10486169812121b50aa615982a910e51c1e1a588808e0b3b147f880f4877f0f140a785e91d4e0efa381d12900da10f237bc35d1e3d1bc61ae81968d8b0ad436246df91f625040f588ac846b08d470046d1811a03da328ce650c350f6e1c482d10ca109fe13f83da8d9f074c44546cd857a08b43a746c583a6348a0e6c35d03991b0e165833d15f107360e681968c530e74314466f873a19ba022c045033118ee1e7863a8d83020401046b1a1423fc40cc46af86c602346f046a1828a065a0dcc0db03720642349c11f025a0082348c2b9056221ca0edc1db004117862cf85e08d1f059464246738ce60d0c71d46738fc60d243fd467189ae12120d9c37b046606ca337cb3d06923d8a146c33d0519199e2dd8cf88ccb0e740f843059c660c1474c41198fb2204c08c87fc8cbf1e2c158878e8cb314bc2c685091f29) (ReplayFast.packedGroup 6 0x15b404d833f0c261472011c2c1057a022c86a816b13be05bc40e84d9018a3b3486e80e9077613a447984c3098a093412d802302e603c43d98c0f02361f840d38033806620520d3c1a3043e069c1148ccc834f306c2318da4834733ac0d18db7092632420d1c48f09223252019c7db00661fda0b9c08b103a0314479825b049a136427484c509860b0415e90d502d603dc88d87e11d8d05be045881d018a162c479416b8fae1f7c01987e4825722341468345106e0e7439d88a6823f060462e41078b8e041c0b7817d18b9041e5d481731721022e0d3812b075607ac0d184ef21aa041c15e808b09b2031447986d11d9a095c0dc8363032e3d2416682fd0c222ab443a8033106d022e0f581070116134c0d3812b21aa0d8c0cb81450a2e215a045c12b034607ac08f8107057a3b341b1808b032e092c07b816b1e92077420d424b820e07ac09581a305820d8c0cb819902060af427482d7098a43741d584b90496097439181010b0a0f4c036882f09e9069e0d182c1034d04ae0f581a321aa041c15e82c11efe09ec2598ecd034e04ac41e88df06e623f2095c4d302561c4438b867f0d1a38541ce80a482574464095427b83460b040f590d500fa069a0f5c2bd11f20b0415e81a10cea08bc08382a7078203742ce836309421a2c34686a70e2e09ec88c81e903d6256c392892c89431a8426e43c1834219d415e846e8373277c7db844283470af40d181a10cea11bc0d182c11289069634b9043002a00240cb819106c605020d1c11f020e0af44b080c511e6175407b800b21d502961db81a50346029408781b901ed06d6447889d105a199443641b3876e0f0447241318b321674474412b8066218208fc11f0262068409582c11d9e1cfa08fc1070332047c26b83630341047e08f8107033206d40d98ebe836b1abc0d0416b8ee603da08fc4a1023e003400481b5020e06640c8835d02d6376c30991088943135c0da411f823e06d2237c85f006623e20dac1a1020e3c6a08fc1070332047c0d9c4bf1d6e121208fd0ff16fa041c78d846d036a0b0439f41078a3e112c07880f3011a021c04084ef0972149436081070222135c23784850906184c2ef8193082e17fc4794107811a03cc22580f109721494360862b0206041c08f851f01ca08e43a484a103651d26160828c8943138c21684a08c5703cc078844b09721494360819d0a3e039415e82c10c561d240c9815302120f4c129876501e2112c16080e501e61d240c98087097214940ac873e897312e47d2474989de0d8c306818b0de21cfe03e828c8de30fac766462b889613bc28f80f3011a03940438081058243ac2ea85151c6617fc0c985c9051a0d8c03e45ff84b60934046804b01e203cc15e82c10c5612e425e85fe8c57096c126808d0096112c07880f3057a0b0427484c1098a17fe29286c102a6042470645d589b2175487f40238046442a28fcf7f089702344b5422f912221cc31588350bfe050a058c22f0162028c225851e8a2f0e741db81bd03760cec343851703311b666f28017103902f605e82b9056a23022a3c1010a8d0ac615888b08b3f167c4ac46cf8ff20aac3f846c5874a259a361cb670c8a1a446ce465b81461b02327c6111e6513ee07488ef19850dd61b18374826f235409b8eeb03e222cc1dc8a41117a0b341ab83cd13ae21a435d864e826f235446c8de50fe60ee409b815711a2043c254814909f60d3c4344641a2321c5c34687148c4303b43a445c58b6e318a194c19d0b8a0ca4399460191f20afc3e943fb89fe41721c7c38f0ea606040bf8b84871f2e5c644817d18450df6716873e81ab000c1fd838f06fa00442c3826501a917c61d689b28b2b01f41b340bd91220adc433402587560e542ca8025017a17c22ffc39d0d0a1aec34883dc8bef17042dd85c31b81083668b820d177917c61bc8a42861f062c18745a3810207f22cfc2b91155166e24b859b1945125e10384971965166e24b859b1965125e24b8cee8b3708446699049187605f46774513887200f420c4497830205dc6698f0318c511e62318ce488d7139427884e887e333ac2488ce0876b135c2d6436b876e0d140a38b7907ee0dac57d42df85be05fc3ff4347868e0ed41f08209191612446d143e19aae124463b43b59b4e08246ac43479a523f7c693428d834e251a142c60113d9091627190fe834f25640d384d9129906fe1c882a0834f2564766895509d213944ae8599222e1c5c3468285048a254423586d907c21a34046828d037e036c07b81a7125e17a42318496834f02940e6835d109e065c0cc84d50e46043c7b481a6851b12341a342458d1a1234146808d048a0d1e0a286f10b45091604689591d7e130426e81bf11ce036c07e80f711260a9c15e80a521fa1abc461871112121a8c122858705aa2532146c68d050b2b6c40c42838c42188c04d427f9d120d1c3e14271873a3d8c54741e786ee3ff20abc4db0ead04864ac807d80fa0484492898110be055c146893e82af0edc49281a106ba17dc455834905722bf46bd86bb0d0a361c6b8412180fa06844928981130a0e641dc81f1024223e41ae828504fd04864928b6f04ea24fa03ecf7f0366055c15b8983125201f44a1897705ca286c47e86bd046619fc090847882af0ba40d9412186ba048475f83b5097e055c13841b38366079c4c188d5073a)) (q (ReplayFast.packedGroup 6 0x8c6fd402f9782174c087830117762ee423d82de8057160c22d40238046022c15e82c112ea1a0c4ac822f054e0edc47c882510be050c1a7839d1019008e017802b00460af416082a71efe04c41a783690d761a147a788f709c6046c364859d11f900be16082bd0056008c86a82a7006600bc1db88a109b23b3447b86630d0a1aec1ee839d106d00ce01585970046435416082a709ca18ec0f7812a805f1674435402b9efe00cc0158051005e0af4074802309c62ebc86a82c10472014c651825504ae03dc67f85bd19f2166c32b843d0369014e0db8497044233e2017c051057a03a411c802e80a30af4074803319b100ae15e80e90066336403a809d19a62a4415e8239005e2ebc0158cb313be442c03583270656394c67282531d8e014c72d8ca2805700ac11c8051042201e472d866119461c2c12a825717e61acc67f409d80660af40748cd9047200bc15e80e901164354011803300ea2ebc677817d18760274760813d161e42a43098fca813b16441ab82f51f96129a03ac033057a03a466c80230472318c04e807519a502760ba8baf005f03cc0788bf3181200bc04e80ab0cd61b1c7388cf91fce11e203ac2bd01d200cc66c8c6309de046c87f8ebf19de184c30685891a0a006423b8f3c8067008c86a808b057a0b04277811b0066043c023807509d243fc75f84f10af21c9c82d8e91163a04f427f89b50a6604141d582fd03fa3dfc0b7860d0b12006470e816b194505be19d811b09de04c430685891c3a23dc34c84fc80eb00cc023802321aa022c15e82c1054e130c26284e509c60b5c03a816f06761b8c0c181a711ee1dac33186850d760da409841a799de2ebc0bb8c628307022c0b28f79063e3cfa0b7c075057a0b5c27184e50066008c86a816f018e23dc0a48b9118ba060462b416f808e022c0b287271ef23b0423f80f707560b3412a82fc818f33bc6698181175d01d615e82d709c61394019802301e21c8422a8075018e057e6318cef02f2334a063c8f702922fdc2348c5a80eb13bc30680f300ea23cc12d824d09c6115415e82d709ca13142618033008e046c27790d501160b0430986170dc60e542e883d3063a15b40e0407589c61154019872100e60af416b84e5021e13bc011808b058215e40af833b0c1a01d41b383070032031c6318ce505da341203ac0f109c600cc0af8075181e13bc306833b0e3611543908073057a0b5c272810f00460b041ab87b3003205ac063c8f70ed6031c562416b98c6339467c8cb304121bca0afc0330af21c6c07984b901e214942718721057a139425a804702364354045861b1426057c1d5816b02761cac77d8417047e140a0b5c579020a3c4c5ef415f8e362cc428e88a0823712dc8054033823605bc01985330e36144c18590fe806705bc15e84ef0c7a03a40b58b31023603cc25c80f10a4a00f4039802321aa022c16082a7034e0cec1b3860d006606e4809836f02be10d4395810b030507061f488f2830705140748019113e07042d681830cee19e433d870d0cfe1afc1b4847c838303a426b81830cf61afc1b4828c8307060c184846503fd06e601e81b9096e135c26c8fa70e5610520dcc03d09d212fc2428fa70e56105487588f2806713bc598863d01d2069c306833b007a00cc1b486bf0cf606e437884550c1a225c2e48699114d06e619d8073028a404c0c1872b0bb2042c1da41a78c36284c28e8ec3006639942d3834b110505be277863d02d62cc408d803d01e2008c15e82c10a7a184c30884f11d9a1154607816f114203a40d3821f069e04c467c41a79802118c665416f823600f429e84f11d9a115427786110c0e0af431e80e901e6022c47983bb02de16fc0e090270ad905be12d824d023603c40b58b31007a14f42788ecd08aa13a425f84ef0c22184c30382bd0c7a03a407984b90a4a008c86a84090bca1cac28585cb021a26f428e85d9112e00646158c2f0dc230ca0b5c11b01e612e40788525007a0eac0b58249139613c427484bf02de178c2aa840911e61cac12b82cf1dbd05be01e84f109d212fc180848504ae23cc2aa416b823603cc25c80f10a4a13bc15e82c10c2618f430b860d06ae03a41e987b302d6095c35c88f3210905ae1d5803d1a9a0c0c13582cf05a2176c29c872b00c6104c20b411b89de008c86a808b057a0b0411c810702d2046c1d586130c7a164430683571d9a138c1e984b7097a1ae424e830300da389a08dc169020e13bc59883670c2618f430b8307064203a437c811b0bb2135c87c411b987630f46158c37170e30a42a2830c806721ac58688948047022c40e802304ae43da011c08b103a03142ea816f0116207426c80c521aa0af4160802322d23b3486e80e909de13a447983bb02d600cc308860b0c2e12fc12d811b0f4e069c19a8b0f08323ebc2d641a782ca16e40b9c6991b5214146d0411b88720f0c07b833f133e06e47a4820f0f3a046c1f08229040e2f8a08dc673100e1ff2011c08b103a136486e90d501160af4160816b05820af4045881d0046046c07483bb02de136476684ef09d212fc0b98455009d05ce28e83670c1a15b404d8613133d046e045881d21fe022c40e82bd01d20eec011816f018a435416082a7097e138c08d84ef02d605cc07b8aad06ae184c19f809b0ada191c13e881910421f74337880482e705ac08d80e908aa) (ReplayFast.packedGroup 6 0x4ee04580dd0546256405589250732139c14281a116de24fc30488250d9a236415b85f5037a006465c8311031e32a2045c2a312b202ac492839910be04ec5b7874b037a1af40a2867f0eb2022a09dc0ab124a0a8c4ac859f115604a4337874512f90376151895908de0a8c4ac80ab124a0edc47c80dd034225641cc813b104a0d2c51a413b8182039407f40dd91f202ac13d8ec901ba04ec46c892504560a8c25981b301562cbc1ec86bb048206844f2893f159a2faa09dc2a30251037615482b081573dfc15180ab06c604a2055cf7f0fa604ec06e8f7f015611bc2f88974827702ac2d04129904a027604e88aa81bb3dfc13d40ab9efe0a8c07a8767015604a4237895881573dfc15189591efe03d4055876708dd02ae7bf80f505461d9c2fa89c3015608c409d8817125a051c47281b30bba037426e868b0d4e0d44460894b0776026c1e18a03095908c67bf80f505461f4c2fa80ab0ece06cc09183ad11f204ec40b892d028e037426e868b0d4e0d4446080c1004608c42b185591616291c251413b904a23e43a7893e8017002c11c813a84ff0b8c668427d8586008c163427b85462562135c11b011a0104765812708361c0a133c08d032e261c0f584450af21942132c5351319097e3fa8491091e320a12dcc7f0fea124c6c142538b32228a125c5990f5901c62fb824b00e109362788ecc849716dc2de8d9880df15ac03784e31c3909262159097032e2c72123c19902d220720b8cb2302e20e3a08cc1910231089601181010bd603ea0dac2250b8606d2121c1010aa108fe287818102ea320211cc01b002a03aa11ac44501e901e603c82b90bb105c60b8817902ea2e32114c2291982170c67b42298b7a170465f42258cce32fa107c5bb0b8636ba0ffc6450d22003c05e41fb99ae33d40bf818118821c845d94185807e395c22e8427030901e60b6807883ef2d4c13341f1901e0cf440141ef8a0627020f5c44301e9077621f80f4836f27140cf41b58b6e330a07ac96b09de190c4a380f51efe25aa07ac0f512dd060e71c8df681eb25840c182b901ea0ba43d8868313fa21520c1c7a501eb0ba446580f5030624cc44d83430c51060e0c180f5073a0ee435486bb07ba0ae4534875a830703d41ce81f111d903d64b5885521aa37ac07a8dc882c326546aa4119820e2072085c27f0f4503d615b82b910c5036e781816101b6042c08c80ff01ea055403580fd013e00844158321039604c44af411982c203d406d8119064201ac0118a030eba04c446482bf128a0ba44b641618fa603d4190813189c6046c014410b864201ac36580db023203d4781832100d607a4585856b0ad2051419d816102161274271896d103624c468783f70d121ab418982cb12260d841b5894481b7046407a8f03064201ac0c58f7306de2b8472c81b5005212d426184c509c63c5c76c8e271c4a404c23880db06c23aa430982ef1c721d5206dc50909fe0d9c7d680db0aaa1214309858d1355036e0d084ff0a162bfc2f280db07f616d42fb88250262060c23d81b6836b0c84035818b0216058208cc0f509ce0c840da83e281eb3d7c781832103d2051419d80f5088604640ee896512620c5c4b641dd82323c0c07a8443064201ac0a2833b02ca13bc2c883650c1a2b8400c81eb03fe07742cc893483d709b44b441dd8bd2245c31a894882333c0c07a8443064201ac570910b0c7225aa07ac32103160592050c08f012e018c21d40458fa6112c011804506be0462022c1dd01420d9401983cb074e445438780231f6a03d40228a6c81eb21cc45680dd0eda03d208cc11901fd07761b280330706008c1d38263018a099428a911501421c3c0fd81dd0ee203f2050c36500660f2c1c183a7222a1c3c0118081010e02340fc80a1018a02c413281dd8cb2292c45540b186e22d340f289b50bee13ea012c63f07e5003e1d5861f004618141e88315045a27142f580b1001e2a0c01180fc801f003c01241d583aa241c1ce884283ab0e641d0884c83830d6447f41b98d621da20dbc85b123906d6142818f8bea1442055c3ad03360b341e78d2b0c0614a47c083330aca02ac4de4183989216f4625416f881602da0b5c081061d050e14d8235053d04c66ca85b71b3500fe15f909f007d04ae14184c88233188407e403f9156214c49282bf0c4a0e9c46c85f90c4a0e9c4298925007e0afc84d90a11fe21e141968323031e20941a68b228227074c6e640db857e1734062800d080101c66c885b31b2501460288a7b040601c201fc35b057e00fc88a83cd06f20ccc1bd90b30132051406d80f50c8607dc4c240f58d6a43f201fc2bf01320afc1e68a1510a644541bc83a706620ccc14b8705023208cc32180f5007e22ac0958925069a326c61781d3022620ea095c8030bf21fc207ac1d50e661b0407a41198c8625d208bc117023234841128d3a8233087c10b8d90822f35d46d6821b1a5902ae1488f80813b25641a782b90fa60edc1b4801f0e121aec35e893f01b60374342870d0d461aac47c8f4f037643f44c0814513d22614273860306361d64492897d022e19bc42f896b04be23641f582470946090c22084230b0e25d4064845a81172cf44be407982321e0441f407782fe332a03ac07500ee31ac0bb8bb880ef05e40c08b9280eb31bc69481751775014e1a2834b11fd014603b8d548067)))) (q (q (ReplayFast.packedGroup 6 0x24a2025cf95085207aa009c8790229002600481150026012c7bd882903fe0ee406188f300461b642ea86fb07f6161c12884e30be60e5c4ce82a71642166438c80f5065e1974352856f07b20dfc70e81eb01e2303c10f87ec80970904146807b00120454025801280f7008c7758bb680973dec4144009822a004c0118f7b0972002436c807f00f6012c059822b06c6065c0cc81450d2601ac04383c50101021e1208023054e194c09888948103090401182a7051a3bac4ed404b80fe01ec120804a80f7045425c84d901e60234043807a80ff008c319404b84fa03dc11980e106e9002608a801309b23b34120804b011a002413e807f133a030c08e85eb0da101fe08a84d91d9a035a025c11509b23b3403f80d68027207405280af022a12e408780810482008c1ae827d07620f34009804b01e2037c07081c70565012e1e680f7044e0234360804b0651004e08a802301de03cc00982b303d6065c12381111d7e126403788c4821f020408980f3021d044e120827d01020f3408a84b909de0d7430582810e66043c078865a821f1bdc06bc07d03fd020608a82410102035c7be82bf024e0adc13e40d781020732051cc711736081c63d4081822a03c407980870102426415f84b900420dec05140af814a2074057808101e603c408a8023023612e406b86c10d261dfa06bc355059a028c113838306f62b2c0c38aa8815f20740528355022a1b640cb81450349029640e811501ae029405786d909b60cec01182a71d9a13bc08d84e909ca08f430b8613046a07ac765841b09fe38740368191021e24dc0ff88a1123225dc1d982751d920f6416588d502261af2052c0d7103a029413240a989c606dc884846d03121622052c1151d9a134c19d824100460a9c0ff88571dd60da435d86bd0d0a19fc05480a484cf138c72a80290a4d099606b881d04820d8c2ca828c847b1cc421781f18c2e08d20d2c023054e07fc098ceeb13b9035e08a881d0046035c0d2808d0ea2261c133813104ca194c45041a5847a0454271824104fa3b3c277811b03e209ac30581a5093909ae1238e67046908f6020811481af207408a8023057a03cc2778197048e035c11e806d03d6184407a857504d50af640e816b05790afe08e8f7c83df3fc484781ef21190af640e824104fa065c123873102060ade2f580f683e3045425c80f101e60234043822702b207c2159c197048e08d4081841083ff090414641fb8bfa0faa0eac95910be0e740ea808b0fa601f433688ab028a0ae44ee41d592b2209404581fb03aa1c1c4f3898083f71f4c08a808b06ae209433688ab03f607fc65c834f12b10ac6137860105890ab60a3893e82972094492897d127e217c1a083a102962a2c4c0867d01161c34883898485533aac41242a3904a3dec40e429d85d21f6202ac0550fa10a161bb8f2e84f732f42478cba80a7014c4968341120d07de0fb845884f3185c0f542698132193c6fc414185ee050207cc0f90fa5090e5938f9284833aac08a41b789c6135c275846d1bb6120c29e86130c0e091c3bc81b6847320740628023055908c65d28ccd02ee315a050c0a1046908ae38e8fc302a2384a0fcc7b30e2607e20dbc4170dd2148412341a1879a06da08ac9750342008c15381150c02236411581e10bc2261208ac1a1022a3f3442f802311b20e8c153828d0ec608c41db86bb11f21a1411c893f059a0f341aa89d70bae261211cc7630d761a143ba8981011637244c2423180462364172828c822b06844128115002e0a344128231054e217c11c834f1155045601188d904621804708885f09aa045479d867d0d0a1c3438a91191302022c4c2423990722a3a118c1a1004608c40458239074a0d844be85e30c66090416685fd0a62100a120c601057e280c12188ad104e250436f8a1e8463068401182310342078430081a1004625f43198240848722ac49f8279104909064c089850c82209211cc1a1004608c64be86330251085610a8b9083cf0b2c1df418b87062d440f3408586ca021407a40a9831602a404281f0843333ac2498c5e810b023410c87d1010a1e6409d839d076e0cec3d582b907ae1aec342877506ba1f1a10cc0a9031613bc271811b0b11080e1d5826883e3138c08d842d0de105ae04680f4810b02a404280af831a136c1ef83791efa02bc08d816a810b02a404280410fa106e63d182af0f6d04061f88c5e81530d741b280a881cb36046b182031a6502c6243846d1ea21c6a054c0b10fa602040c580a901ca04ec1b1807d07b6022c011808711560c6408081b90b92128c30781f109e60ddc37a871f0d8507c60f28218837302a43e9808101ca04ec1b1807d0116008c043808d1e2a089436140b18fa602040c580a901ca04ec1b1807d07b6008c043808d115602c47f3830509fe079473c40b1831a1f4c05480e502760d8c03e818b223a0e241c0802301020f6c0458087011a22ac2e484a30c1e08640f2871f016106ce011824281531f4c45583631fe206840d988c101520ad464c41b386c6249445587d306c606847f888d903a60acc64c41858c7e06120c7c0230a8d04ee14687c8827314cc289400980120a7206ec4db1efa00e46f140ab919e25ec174894e802b005409c408b9efe022c3e9405380a607c2045c0dd015606841518959124a022c09d88ab02521b341ae81b911b1) (q (ReplayFast.packedGroup 6 0x1b141c0807f0756026430882ff0c16373c0228fe70066020c71284a3015900ce08a87d3001200b4011837106c202643058dcf00fe01147f3803b012a398476e83bd0159008e03f80c10046043c3e9807f099a008e03f87d3022a0e9c08f80230c2e42d45b389f4804704c408f807f022a01141d380c1005a1f4c00480991c6e00cc308818b0046049c062854f01f104c608a87d300121b141b0864f0131047e03f81150c5e1f4a08ac02d0fa605ac09440c18fa600241d780c10d060e1a07cc81d01c32d9c0af40d79de6107a058c7d30012229446985f9124102b63e98009015a021c49d407f805a423c3e9800901ae038408a8ffb023a326408f86170c2218fc6bd8d711af203e4134807f026207042f480ad030e3114170847b124202c448e4131878e37447f040f98fa600b48478131007e0cd40a280f8826300b43e98009024e31f405682ad101d049e02f81651c4a0c04058814a823f00b484787d30012047464c81151ff6038406b8d7d218e18541ad8361018e052c0e080b10996058208ec8ab056a236208ac115023a00b4847861d1155047610b88aa822b00b484787d30012326419d80d7115608146aa86111aa20b7449283a51e660fb2070c0d70fa638444ba40d7805a03843e980d702d61faa06bc0bd0fa6002406b81138c2e32e2070c0bd02260754070411392ea00b43e980c3022a044c2fd8fd90aee10e422c41138226022c05f4113805a423c0898357075a18647ed4113817a044a08ac4e10fa6030c29783fb0b1e15dc2bf843908ad044e016908f0fa6002464c89250e5222aa087c1d5017d01f605f87d3051a24fc4c0807d029e003c39b88d882170ab407cc98508ce23e207bc8d9055623e2016c02d115503ce004805180a2185c030c061193203cc48f40618bce088c03040f3840a08745e2402d809e1f4c004802d01e60ae415787d30012256407b8e9b11f103de84d8e3711f103ce6548cb904222e8a078c7d307ea056c3a840ef88c2118c6bb8d391829038632280d681bf0a6407d40d78fa6002466340c78fa60024411868e817f261405f8b0d11f102fe05f885f130a1f4c146809d104a1b3417488d8817f1f4c1468985073a1eec4554043801200f402140bb80ba098a057cb910dfe08c2055c60d09290296039823102ea047a051c5390aa9010e02180fe80e303e40ee87ef00e1021e12f825a81033a24085407f91b622b40e9892680f70ae40dc404b89b23dc2018c00901fd008e1bb90b8803f2d9c6ce40178012136c26f801711aa42dc00b84db09be248c4538009035a17e200bc28d09b6137c268898305d22352009c1471255002600f8013002e01ec0ff8009004608ec4c1400983fe00241a7807b002e229a011c01f0026005c011807b006220ec0ff82a713fa235a018c07b002e008c46a81150062030c479807b003e0904025827c806307fc01882e912ed00c6009801f80f6005c00482410046045400f8031117e253c4258ae30cfa1a1403f869507ee24aa03fc017006201ec12080230012007c45f894f10962b8c33e870d21fa255a018c01700f6007c08a803109ca18f434a84ed12e2217403d8017076e00241538271069e0d144444031802e01ec1208023015601ec00b83b70046007c00482a71dd60f7435e867f1516217200fc1ff022a005c011807b09b64374004801f01e63e141798ec900fe165c040401f8046005c03d811509b64374120827d076e0024153801f05e6173c764807f0b2e0a1c324804f1151007e00f803103761a1435d8763121a04dc1cd4031828a00c41188357117208ec49e407f822a0944120827d00fe021c26184ef00f6005c1db819b001205b401182a705e63b241b486bb0d0a195407b80bb037a051411881070c1a0d9c09f81a9020a060a043c11501e203cc84c837706f608dc03784650e0101fe08a8017004601ec26d90dd001201fc0798f8505e63b24040c649130501fe677816d034e031c5d78b0f0b2205f47568c3a80f701ec120813b022a002401182a709b63bac26b84d90ec61af433f8e15151625ca03dcecd0229005e00b807f00f61234004802303fe25dc7a781370d0a1aec2f7401d80da3acc0b44017802e01ec2f1801d081603d200ec9910229005e03d80170012123400e80870102028c2ae8234810f007408a80f30ba9007604081150012123403d801704ee028c2ae802307f613fc7af808700fe0b640a4816d0482046c47980bf0166106421280210bb602943938c5d0032314c00e8b910af60bc462b40a582d2164408640a382da3874046cb1d00da041a043c115001205b42b384ef0c1a05a458e8e1c8103045403d8017091a00240b684ef01022c3c2c880d902d203c407988f30a020c043038019010e01de619807719bd021e247853e810300240a4808103d603c462d846317ed020608a8d35092900762468f5f029205b4153801d02e22ab458e827d1c3a073c0988884803b05241ab8131110a028c2de801c80ff0454272863d09da07fc01180810012045434a8013054e01fa040c4d1022901fe7a786870cfe3bac42b873b151e0d1449c407b854e002408a8023048201ea025c013001205b4011859307f6012c2f980c3133a1a9471680f106ee0dec09a90270549012e011859307f6030c352804a80f704ec7648f4f0e761a141a2834b0d76240445b86950bde) (ReplayFast.packedGroup 6 0x30c0b0813e83830b9c09e41478a5a047a09fc4071ead004e0a48013076e051c3a3897881a70ff4069813e8367005c3e841478fb6051c4234143879a050a0d5c8e3057221c20ccc4470b49040e08a8e210a42040c010415f82be125447b4193801232f20a5c14b0b250636675848f19c1061e30580b0827332c465785b1196500a60148031031606dc0b587cc805304dc01e80290a82066a014c16b025a3274014816b025a02146654029827205ac0968ce1033204e4094816b025a0214246816d0a46087c0c38337032612bc08d86d500521bbc839818c830f05ac0968187023607020ccc16b025a04e46d980310b7a36d20c6cd631886344c7378e41095d003e38e905b0172003a096c03d00c61a6a051c60b0945011e6b78bd31a92360c2bd8d7e80871eb4174879a80831f243d582b90f9e1e6433787c08063058409b8041008e046c0188235031a061c0fd80430146073428e40a3826e01040b08047006208d404ec16b0f55010e0b08041026e011c0188235022a14ec04e403182c2045400a85930082182c0d681870062095c13080ff0f9900c600a860b035a05540208187023604a40b081370976062c02181ab006204543e64043802a182c0d681550082046c094849d00da058408a8593025a0eac0d987cc8083005402186110146010404281890326051419b816b0236073428e826d0f59028e02185370082058408a809d8a023d540da404380860104042819302c2045409b80a3025205ac08d8393002a0c0404e803b0c36126c286409d82520272021c0410252005408d8043013b182c7f3849c808703d402080850326058408a8137014610ec24d861b013a386a020c19903aa04dc0b0845100860cec020813503121f243cc86290fa9076e30b801483ab06640f88014808f011c22841d38e86027c07e414f80120b22025c28d0012053a007c04b001d073e69a800e839b099c0074017802e003a054c0a9001d071e115800e8383149c00741bd9f8a003a037c06f001d06e6122800e81bb037400741b79f86003a0d8c671001d05be0b7800e835b1bc400741a990f2003a0d2c251001d068e2ea800e83370934007411b8236003a0c7c46b001d062e25c800e82af055c00740b7816e003a0c4cf7f001d061687f800e830723cc00741819322003a0bdc2d7001d05d67e5800e82c33b34007415b9c1e003a0a9d0ab001d053e7c4800e82974354007413f9efa003a09bcecf001d04d6755800e8263384c007412989c6003a093c4e5001d048631e800e823f13a4007411d89b6003a08ac4d9001d043e151800f1d56043c414881d001208e408e8dd5022a0a7208ec10f00122074414883b1baa04560618d18821f003c75588290c9604ea085c39d0c9103e60d880fc8057003c2b284d907f200ac04d40f78b7a32fa078cf571ebe0a7a070c11701b6353a063c00f09b215647e88dc50b5102be00480af053d030600784d90ab20df2057c60b00122ddc30b83cd0b0202ba05fc00f001203fc21c85d4817b190c00740b191d6003a057c58f013b14bc29b861a813328741c6818102f22e7203fd0e1001d01f66668c570922332a038c4d1001d014e0318fc6808301040074045892631e201fc5c3034500ce3d188310f3d00b605280ae80470d1c10f820518f50056277800f80661f4c022803f07920054007802d004600244928985127e2814165834103d238f2022c8f9002a2c344c24015811600b400a87d307de003c011828d124a20c44c04015805a1f4c00485ed004605b404581651046003c00a87d30012014c1b380259916170c63e400f80661f4c00480251b9e003a012c7d300120f2c012400f801e042c0114033813a008a007c2b1001e00b608e80330fa600b401f804500460ab468781bb0d1a1c5c87e8984805b00b44ac4045804605b431f808b018d00ce36d88f8805b2364016808b00461cdc0a48980805b0f5405f4023904a008c3e989750012030c3a180f48047008c412810f0fa6002417589850fa6011401f88d901ee07b447c4023804620943e98009005a00cc03882eb008a441403e807f130a24940ed88aa80ff00543e98009111622ec47f874103be17e203ec0150fa6002405888a503be1d02038c07d005900ce016836500f900b63e9802d06ca0d8c090402d805a01141178033002a39543d981ea805b00543e98009115600b40908633006639543d9911b21c601c2019c0150fa600240b58a6c805b22ac00a87d300120bac0fc8a4b03de29b2011c825011602fc1b287d3003f00243a680f4802b00cc011855f0fa6002403f802d078e00fc0c2835b1faa07f44de8a15017a005404c8d8b02f603a4367801e8133157c4de8fd501320aa205ec9b10c160d4a04cc61702e101fe0198128801f1f4c00780be8067008c016835d00661f4c2af85a30abe26f40cb4033805a0d743e980330ea2008c016835d01e23d7c0fa83cd0fa600fc2af80090aee3e0c7ec8b090e66063c05e8087016100ce01680f502a61f4c00485cd12e900b60118b7710ca1f4c00480fc804700b40118371022a078408a802d00460dc43e980090d8a0f2403f804500760d840198edd0a0e03841544033806600b40118371022a0d843e980090d8a0e0403f83ab0132184417f83c91b9e01140418e25055203a4056c5bb02bd00ce016802306e204541b087d30012))) (q (q (ReplayFast.packedGroup 6 0x1c7402fcc990a96118c07282091a91013e570829105a60ccc08d81c10ef90126023840d02ce003c01f8083000608cc395803b022a15844f7809b1c5a0f34169844708b62bcc02e80c5050a1c747b98cbf0b7a045a01fc047007a00a4007803b012e3fb40478abb081a0a7c02f816703721f4401f8049010d00fe14f87d1007e01260a189ee808f00a4007803b087603d201dc0a9008e00ec024829f16ee157c1e681be809301740d140478a5e073201dc167018100c61168dff053e0ddc05d400f805200c407a800f087602dc1e1400f805200ec01885410e3a03d4007857302a9003e0c4800f01ea00a40188541013a07ac02480e90125003e018871d049e15043bd800f1662045407a81c3003e04d401481a1008e2b945418ae9054207ac0b3805100f5011e01885410ef600a401d83d1070a00c40e18b310e3a0684007873d05b2012408a80f5003e04d40b680290872014403d873902b20a7c3e88c1106c613dc023804f16da35ec1088d5280f7019c3e88489010d019e0518152801f03d420580310e3a2cc402485410386007c014864d01ce067c116809d03d6019c03d800f01c637bc0428877011a0a64049c573025d023600f809306c606540a0854d132e10144cd4085845a045422d8203099e0a2417b86811d2501ee07a80310e3a027401481eb00e315cc1f44051857204ea018c09d0061013e5e9848f17b100c600a805100520484299860b01ea103c1b6801f012606242b983c30c2e013c038807b072200c47c3802b052e0a5404a80cf011a122c7b68084812b007c049876f01721cd422f875c811b007c09a8626810b007c3e8805101ea0f0c02780710052047203dc01f026a080403d89bd010e1f42018c01f00e200a409085330c160e4481e80310fa204d409d82b9022101c609a827d029e0a1c1dd4023868e008c10f82131a2a31a4689402380e2008c1028d650922358a038cd371a6612446384051805200ee04e81ea805303d401d802900a2021404a80710ad61be2038c071026a03d4042840d012a00a4028803b022a026c0aa84470196116c0188f5e80e303d4042840d081602540148051007603540aa807102b606140948e1d011a0aa206ac0f50052014404280950ad600ec37c40858052068a028c4330ec204c2014c051007600a409a808480e301c4065c14f01a902160a7818500de39e2028c135005200ec0a7805100e301bc0c240519fce0142014c071005215741f481cc805301c4062803b083a032c0318a53010a00a47af8a4b04ba0732065c23500e3025401d80f50866045406580b9081a113c0388f5f0df101c60948b0b08460a0c2ad403b807601c480680f5027202541c5878482ab045404d83e9203d01c601d80f5027202541c58183038a1e1201dc0f5027201c40aa84ff0842109482381cd0b0e05440038131098e112411a80850076023c846872b169a0b3c08686e7063e05920aac0b7022a026c29d8146816f045405b4139822a15742198535013602de2238dc502a204c2038c0f500e2002409c80c5016e14ac21a81a28273062c0e340b780e2007c00480f5018a07dc1f4856b14da062c05b407181ea04e4031843500e2385a09cc0f5046a0e2c206840f14da1dec82b8182816f071c0318435016e385a097c09b0776078a096c77b03050256031809481ab29dc54985c30419000e0ce80030396035204ac12d086a00f400f8094824310f407a40db98aa05dc65e404d809a036c28c411d8c16044613d8018815310e407a4071813a08d2025c19908b5007e09a800902d603d43a1801f01fa00540e98193046a07ac4158069004201c408e836306ba1834025859502aa06b2038c0f50012064c0b581d301fa07ac034811b002a007c08880418c2606c2012c02501ea02740cb804100e204840dc80a8824302740cb835d0fa2076c37c8e5518a2125408082210c1a2eca038c1a9013a0644097819706ba0d8c824905f1662411c86783e702ea1bd42818f5f0fa228cc09c80190432124c10a4041813a065c1b1813501260102012c025013a04840d4808b00e2065c0c88cf518ce1f441b1849302de2a1c70f8018804b005401287d1013a065c094811b0b11009604e8197091a0cec1ae8363004901f603e8ccc813b05ac04e8093002a04840b581350f3204ec16d87d480b3016c02c8c7482df33d4674849118cd00963e887a10f5a1e7c12581e6802f05bc118811b002e04a424f8fe703b9005e004823103c2005c0b98f9b0292009200bc01703aa04d44bc81df10b907867fd81dd801232e42e18cce83ab03d4118816f026e01f40048cb918ae0054041847503aa07746658fe700a6083a0eec01900b2154c20f86d31c6a12aa0eace1f19961184669914b0c1609fa03ecc5700fa124c7f3845503b905be3e6823101ea04540dc8185097e13040ea840b05aa44c40b787d118ae01f42498fe703bb0bec00c416f85aa00240b78cb90b76380c66941d5830a049c00a81b903aa315c0a480091972005c05e81dd03be20cc15c884a83bf25541db874683bb005c4bd88590c52253a0eac7d10292315a0e6c18b036d041677a8105135d011674e80451ac1042e0c48135032620742cb828d039a22844bb8857069e042a0e6c597034a04a40d9814914ce25da0c9c0f50012076c3a6413f842e0d341a78193120a12a4481411d823a) (ReplayFast.packedGroup 6 0x2ebc5d586570df900360c4800b004e008c009826f000e3e1c37a8dfd1c5a33841fc85430ac2003465780190e5e016c34e86b7031a107a010c4550041009e004805301f1008e2e180168043004c0058f5f00120a7c078800701da068c28a40178016003c07a80091746020c00b84371f8e06d200bc009002a007c00b8c55197a008465f810f02f2044a010c009197a005c62a8cbb01ea003c5d18089002a001c2b78549087619a429c818f0dae1a7c010857d2296169400c8565001a015c65440218012009a00bc00b003e059418380091976004c1378cbd002e32e419083251952044402d855701ae07ca00bc0090016007c0078ba30e4230b40bf810e8027001c07a8009002600840118437002e009e0138cc2802f001c07a8013002a008c3058019003e043c08d80831ca610dc21c8021002e002c00480290e4203440b2816300ee06f407d827305a605441988377078e27ec03f81ab00f2123c61a4029803e001c0878021002e02b2013c00908c232ea011c009000e06d4010cf0d02f6061428a4013801e001c00480fd002601a45d38461175e3f440f54017801200540c4861701d206d2009c00901fa0e7c07f400d8a16000c28a400b8252069409b81b9000e007c0048013002e03f4006800b0231005e07a811b002a005c21b8186802f004c00381b90a2a3c3400481b48027001c0dc80130116340a009c0f5000e004c00681b90a2a020c2c98089044a05745058109003e04a40d2813701b208b400a811b001208dc0188377219e0f9405884370369004e00a800702c20fac8a580090c1606d2007c013002e003c004807301fe03f404f800701ea007c0f58235105601a422987ef0a72066c01080eb103a04d40e48e1f00460d9c0524023879a0ce200bc073000e004c00480ff01ea07ac11a882b1ebe14e40cd4013801e007c08780150c2e0292007c073000e003600480fd01fe076400a800d037204dc12387ef03e1003608d8015001203f407f806503b203d489484530fde01041234007800e003c2e08cec800f004c003800d02ee003c2e08c60801b003400785c11759004e0068007001203fc07e81d90dba1704007400d831203d400780090452003421c80c10215003e0c580f5001233040078cbf002610e40db85b30216330a009c009197a03f407f8ba3000e036c0be81d91859003e00485bd198100362dd85c119fd001e00f810e800b003401b80dc800703d400180290242103c0f580050786188c2238013001e076c003400f822a04a40a980670882080403582330041001e0098003005203d409081eb0a6600142b980070e3a003c087800906da005c0b481eb1ff63d2c04c81730c2206cc09e8b1d1e6640ec3ae401780463d2c00b823e8047013427c8223042e18440178b88802f085c03a4013800600a407a812103d614cc0028573000e1c740794007818a0552002c13500a20014001802901ea07ac2b980070b32062409081150026005c6bb8d6f15ea03a47c3804b08c603bc60a8061013e0a6438e8b31007a3924092806500f5005e09a800f02760d3c3cb4005800600a407a81eb0786188c2b981210a660db409a800f04fa053c1dd8155050e0a2c43b8259000a041400b833b00462b243c7861106920c043c64023867602041a7834d1fb61efa00bc0f5000600a40f58573024214cc09a814f02aa0334003813b089a009a009c1150c1e185c0a98054800f06243ea40058006045426780070b0e263c22d82550861000e00781b9000600a40028013164e3e4c5158115023e05ec3e88017055241c432f827d17fd005e0a485c50201004e0028003022a002408f817b0369001607a80a90346000c00780a9037200a408a805d023e046c00a852d0c16054460780050106043c05981cb1ca6004c0b2872102060424308861700120c0419883c7027e1b92009c00f0052000c0dc80a9018e005408a811f024e182c002810f03b6057a002cb270fa23e4c24a4003822a05840018009001e2b6400780030012025c00980a9000a005c22c8071029d005e00481151ec2051a002c00f0152000c00482bb0792062c09881b7006e2b5429780a7000a3fb41d4820b07f604aa009c0290006004c0078009164e3e4c04b843b09623fb420687d10046140409640138372003c0018009164e3e4c3e88015005202aa001c0f5001e00ec0da800f007e020c00182330e56011c206810f005200ec08a81670092004c02c83cd05a600f40158561013638b4095844708b601741428c0f1c523dcc10d8217002e369a015c047007e08cc39583cd007a0454014840d001e020c0018049081600ec73c85651a7200ac1418c0f0186013c19085ae80b3011c01f82330e56003c0418ae1007639e438e803d018a037a024c12908e644bc14780b0802700fc119872b008e1034007803b002605941e6803d009207a41fc80f701c10126023803f04661cac007801302ca0f3401e803b1cf100f60e18b31138a1c72009c00f007e020c00182330e56011c01e803b0026017414b8299030639e459882cf0121004e01f800f021e04d402380290092021c0d9840d081600ec137907d010a0f3414a805f0e3a03140aa85430026016420f84630dae1a7c046401380263602046c98903e6304a009cd4918fe084c0094085808e00a4007803f0106000c119872b081600ec027829b045a)) (q (ReplayFast.packedGroup 5 0x6ec0a28024800300440008003000a002407a81d10015002609484b5097e11540108480800b001c0018001002204a425a84bf000a115429080a0800b000c0008011001e04a400e80070252001430d90bd03a21f32002c17108fe08d2001c0010022003c09484b5097e15747f38fb908663874240806d0c2a00b2000c011001e04a4000800d161e00e400b4001800a00040018011001e04a4004816904922c7470e8e1f0ae6186a004c007000a0004001801100de003c09487d1024e03d42c88017163a0bc470e8fc70ae6069c37c825302921f2a001c1290022055c091872d001e04cc006802d024e12fc00a860d133e002c0018683001100360038fce8003001c0028011001e04a4000815702460bd4396802d00c605343e64001800e0014008800f02521f440008b0f0b22036400681688003000408382f50059000600382d900de04a47ce8fe708aa0bec3e280150032150c30982191d8601f417c8abd0a36193460785230ae21bb43758e3f0b56075c0008035008900160078013000a04f400d80211d85006e0098011025201b400d40058026003c00f800502d200863098014800b001c0088063000a023a00fc013002204a41bf801b9c3a142c27f85e48027001c008800f02521f4400d801306fe3acc70e8fc71c3e10ac27f85090ae623c4005852d094a00640d385b70431004e008800f096a12fc1fe807f035e0de40098107021a018c064800a8027001c00781290fa212fc0b28013067e000c019401b800e0044037800f02521f4409e8017161e01b484b8e1d001a13fc2b981e50df200ca00bc1290982041c7f3805308aa018c00581311be606d2008c007002e004400781290fa203d400a84950c1a182c761843b0962001c0f587cd096a023c5938b1d1bc61a0c3f7814f0451005e003801102521f4400384bf092a0054303801a8023004400a801f0c22005c0f5401f800e12fc00dc7cd15da03d2008c01102522c3c00780d9002a005c13c8168802f04a400640118252003400880f502522c3c1ff81eb0252059409384bf002a073c34186110c6e000c0044013800e04a4318401181ea04a425f80130e422bfc0084013800e0db43e64011800e04a425a8b0f0e423e4c00d80d2801f001c3cb400d800e090a005c0070f99002600380430f45001e011800d000e33e4004846119c10026007800d00160082003c0f5001e00540448083001a005c009800b0012001c2c38011003e10e4087860b005203b405f8b71029602f428a86170c22164c0c080270eee05940564029802a002414f80af016a2dda013cb770526418431680790b7630ea007c00d0046002c007800901fa) (ReplayFast.packedGroup 0 0x70f9a061409a81270002001c3ea4001878a1e440038001078a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25861 : (runProg 6 (evenMask 217) (s25861,get4 s25861 0) p25861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h15 h16 h39 h40 h56 h62 h64 h79 h80 h84 h103 h104 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u56 (R u40 (R u39 Z2033 39) 40) 56)
  have u36 := (R u56 (R u40 (R u39 Z2036 39) 40) 56)
  have u48 := (R u56 (R u40 (R u39 Z2038 39) 40) 56)
  have u8 := (R u56 (R u40 (R u39 Z2040 39) 40) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s25861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4985,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z988,Z6128,Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7071 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3042⟩,⟨⟨Z172,(R (R Z5347 u48 48) u84 84),Z172,Z172⟩,⟨Z1175,(R (R Z6312 u16 16) u80 80),Z1175,Z1175⟩,⟨(R Z2183 u108 108),(R Z7336 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3454⟩,⟨⟨(R u1 Z408 1),(R (R Z5596 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,(R Z6468 u108 108),Z1357,Z1357⟩,⟨(R u113 Z2507 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3855⟩,⟨⟨Z585,(R (R (R Z5855 u48 48) u62 62) u126 126),Z585,Z585⟩,⟨(R u93 Z1489 93),Z6696,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2714 113),Z7654,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4689⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5040 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,(R (R Z6176 u16 16) u80 80),Z1005,Z1005⟩,⟨Z1799,Z7176,Z1799,Z1799⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z5388 u38 38) u62 62) u84 84) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1198,Z6350,Z1198,Z1198⟩,⟨(R Z2238 u108 108),(R (R Z7405 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3527⟩,⟨⟨Z489,(R Z5638 u48 48),Z489,Z489⟩,⟨Z1394,Z6510,Z1394,Z1394⟩,⟨(R u49 Z2525 49),Z7507,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R (R Z4013 u8 8) u38 38)⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5988,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2828,(R Z7698 u108 108),Z2828,Z2828⟩,(R (R Z4787 u8 8) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5121,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z6218,Z1114,Z1114⟩,⟨(R Z1868 u108 108),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3300⟩,⟨⟨Z287,(R Z5459 u48 48),Z287,Z287⟩,⟨Z1241,Z6390,Z1241,Z1241⟩,⟨(R u109 Z2319 109),(R (R Z7429 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3619⟩,⟨⟨Z510,(R Z5701 u48 48),Z510,Z510⟩,⟨Z1416,Z6564,Z1416,Z1416⟩,⟨(R u113 Z2558 113),(R Z7560 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R (R (R Z4306 u62 62) u84 84) u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6026 u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6803,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u56 (R u40 Z2856 40) 56),Z7833,(R u56 (R u40 Z2856 40) 56),(R u56 (R u40 Z2856 40) 56)⟩,(R (R (R Z4836 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5192 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,(R Z6266 u108 108),Z1140,Z1140⟩,⟨(R u40 (R u39 Z1983 39) 40),(R (R Z7302 u16 16) u80 80),(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,Z3352⟩,⟨⟨Z332,Z5526,Z332,Z332⟩,⟨Z1327,Z6426,Z1327,Z1327⟩,⟨(R u109 Z2364 109),(R (R Z7455 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3732⟩,⟨⟨(R Z559 u79 79),(R (R (R (R Z5759 u36 36) u38 38) u62 62) u126 126),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u124 Z1452 124),(R Z6632 u108 108),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2612 113),(R Z7590 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4466⟩,⟨⟨(R Z931 u84 84),Z6080,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6835,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u124 Z2987 124),(R Z4939 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4992 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z993,(R Z6142 u108 108),Z993,Z993⟩,⟨(R Z1736 u36 36),(R (R Z7078 u16 16) u80 80),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u124 Z3080 124)⟩,⟨⟨Z180,(R Z5357 u84 84),Z180,Z180⟩,⟨Z1182,(R (R (R Z6324 u16 16) u80 80) u108 108),Z1182,Z1182⟩,⟨Z2187,(R Z7346 u108 108),Z2187,Z2187⟩,Z3463⟩,⟨⟨(R u65 Z446 65),(R (R Z5606 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,Z6476,Z1368,Z1368⟩,⟨(R u113 Z2511 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3868⟩,⟨⟨Z594,Z5958,Z594,Z594⟩,⟨(R u93 Z1493 93),Z6750,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2770,(R Z7668 u108 108),Z2770,Z2770⟩,(R (R Z4735 u8 8) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5056 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1009,Z6184,Z1009,Z1009⟩,⟨(R Z1812 u103 103),(R (R Z7188 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z5407 u84 84),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1203,Z6358,Z1203,Z1203⟩,⟨Z2246,(R (R Z7411 u16 16) u80 80),Z2246,Z2246⟩,Z3542⟩,⟨⟨Z497,(R (R Z5652 u62 62) u126 126),Z497,Z497⟩,⟨Z1401,Z6520,Z1401,Z1401⟩,⟨(R u49 Z2530 49),(R Z7515 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4096⟩,⟨⟨Z714,Z5996,Z714,Z714⟩,⟨(R u93 Z1529 93),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7716 u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R (R Z4793 u8 8) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5141,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1122,Z6228,Z1122,Z1122⟩,⟨(R u109 Z1906 109),Z7232,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3318⟩,⟨⟨Z291,(R (R Z5468 u36 36) u48 48),Z291,Z291⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z6398 u64 64),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u109 Z2323 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3637⟩,⟨⟨(R u15 Z519 15),(R Z5716 u36 36),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1424,Z6578,Z1424,Z1424⟩,⟨(R u49 Z2578 49),Z7569,(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z4334 u38 38)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6038,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),(R Z6811 u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2921 113),(R (R (R Z4857 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5325 u62 62) u84 84) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1145,Z6282,Z1145,Z1145⟩,⟨(R u39 Z1996 39),Z7307,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3373⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z5541,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1341,Z6434,Z1341,Z1341⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3765⟩,⟨⟨(R Z563 u79 79),(R Z5778 u36 36),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1468 29),(R Z6644 u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2616 113),(R Z7622 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4510⟩,⟨⟨Z936,Z6090,Z936,Z936⟩,⟨Z1647,Z6869,Z1647,Z1647⟩,Z3018,(R Z4946 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5002 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z997,Z6152,Z997,Z997⟩,⟨Z1753,Z7091,Z1753,Z1753⟩,(R u124 Z3089 124)⟩,⟨⟨Z189,(R (R Z5368 u48 48) u84 84),Z189,Z189⟩,⟨Z1187,(R (R Z6334 u16 16) u80 80),Z1187,Z1187⟩,⟨Z2198,Z7364,Z2198,Z2198⟩,Z3489⟩,⟨⟨Z466,(R Z5611 u36 36),Z466,Z466⟩,⟨Z1380,Z6488,Z1380,Z1380⟩,⟨(R u113 Z2515 113),Z7490,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3882⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5972 u16 16) u80 80),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1497 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2783 u120 120),Z7673,(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R (R Z4741 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5081 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),Z6192,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1817 u103 103),(R (R Z7192 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3246⟩,⟨⟨Z276,(R Z5426 u48 48),Z276,Z276⟩,⟨(R u56 Z1210 56),Z6366,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R (R Z2268 u36 36) u48 48) u60 60),(R (R Z7418 u16 16) u80 80),(R (R (R Z2268 u36 36) u48 48) u60 60),(R (R (R Z2268 u36 36) u48 48) u60 60)⟩,Z3582⟩,⟨⟨Z501,(R (R Z5667 u36 36) u48 48),Z501,Z501⟩,⟨Z1408,(R Z6542 u108 108),Z1408,Z1408⟩,⟨(R u113 Z2550 113),(R Z7532 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R (R Z4182 u62 62) u126 126)⟩,⟨⟨(R Z720 u80 80),Z6008,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z6791 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u56 Z2841 56),Z7728,(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R (R Z4803 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5147,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1128,Z6240,Z1128,Z1128⟩,⟨Z1967,(R (R Z7293 u16 16) u80 80),Z1967,Z1967⟩,Z3324⟩,⟨⟨Z295,(R (R Z5492 u62 62) u126 126),Z295,Z295⟩,⟨(R u93 Z1287 93),Z6406,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2328 109),(R (R Z7439 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3644⟩,⟨⟨Z536,(R (R Z5736 u62 62) u126 126),Z536,Z536⟩,⟨(R Z1437 u60 60),Z6586,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u49 Z2588 49),Z7575,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R Z4364 u62 62) u126 126)⟩,⟨⟨Z883,Z6052,Z883,Z883⟩,⟨(R u93 Z1594 93),Z6818,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2942,(R (R (R Z4892 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨Z139,(R Z5334 u84 84),Z139,Z139⟩,⟨Z1154,(R (R Z6296 u16 16) u80 80),Z1154,Z1154⟩,⟨(R u109 Z2121 109),Z7314,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3417⟩,⟨⟨Z385,(R Z5552 u38 38),Z385,Z385⟩,⟨Z1347,Z6444,Z1347,Z1347⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z7471 u16 16) u80 80) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3800⟩,⟨⟨Z568,(R Z5796 u38 38),Z568,Z568⟩,⟨(R u29 Z1474 29),Z6660,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2652 u36 36) u60 60),(R Z7636 u108 108),(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩,(R (R Z4556 u36 36) u38 38)⟩,⟨⟨Z960,Z6102,Z960,Z960⟩,⟨(R Z1655 u80 80),Z6907,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u124 Z3029 124),(R Z4961 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5010 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1001,Z6162,Z1001,Z1001⟩,⟨Z1762,Z7116,Z1762,Z1762⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R Z193 u84 84),(R (R Z5376 u36 36) u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1194,(R (R Z6342 u16 16) u80 80),Z1194,Z1194⟩,⟨Z2233,(R (R Z7399 u16 16) u80 80),Z2233,Z2233⟩,Z3498⟩,⟨⟨Z478,(R (R (R Z5623 u38 38) u62 62) u126 126),Z478,Z478⟩,⟨Z1385,Z6498,Z1385,Z1385⟩,⟨(R u113 Z2521 113),Z7496,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3886⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5980,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),(R Z6772 u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7678,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,(R (R (R Z4766 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5093 u38 38),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R Z6206 u108 108),Z1095,Z1095⟩,⟨Z1860,(R (R Z7197 u16 16) u80 80),Z1860,Z1860⟩,Z3261⟩,⟨⟨Z283,Z5448,Z283,Z283⟩,⟨(R u56 Z1219 56),Z6378,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 Z2315 109),(R (R Z7423 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3613⟩,⟨⟨Z506,(R (R Z5691 u62 62) u126 126),Z506,Z506⟩,⟨Z1412,Z6550,Z1412,Z1412⟩,⟨(R u113 Z2554 113),(R Z7550 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z4266 u84 84)⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z6018,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1557 29),Z6795,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u56 Z2847 56),(R Z7793 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R (R Z4816 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5172,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1135,Z6250,Z1135,Z1135⟩,⟨(R Z1973 u104 104),(R (R Z7297 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3335⟩,⟨⟨Z299,(R (R (R Z5501 u48 48) u62 62) u126 126),Z299,Z299⟩,⟨Z1307,Z6414,Z1307,Z1307⟩,⟨(R u109 Z2357 109),(R (R Z7449 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3722⟩,⟨⟨Z547,(R (R (R Z5745 u48 48) u62 62) u126 126),Z547,Z547⟩,⟨Z1445,Z6594,Z1445,Z1445⟩,⟨(R u113 Z2602 113),(R Z7581 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4386 u38 38)⟩,⟨⟨Z908,Z6062,Z908,Z908⟩,⟨(R Z1628 u64 64),Z6827,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R (R Z2972 u60 60) u62 62),Z4910⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z5342 u36 36) u84 84),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1170,(R (R Z6304 u16 16) u80 80),Z1170,Z1170⟩,⟨Z2151,Z7322,Z2151,Z2151⟩,Z3433⟩,⟨⟨(R Z402 u104 104),(R (R (R Z5579 u48 48) u62 62) u126 126),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1353,Z6454,Z1353,Z1353⟩,⟨(R u49 Z2496 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3843⟩,⟨⟨Z575,(R (R Z5841 u62 62) u126 126),Z575,Z575⟩,⟨(R u93 Z1485 93),Z6676,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2681,Z7640,Z2681,Z2681⟩,(R (R (R Z4616 u38 38) u62 62) u126 126)⟩,⟨⟨(R Z983 u84 84),Z6116,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7056,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u124 Z3033 124),(R Z4974 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4986 u48 48),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z990,Z6130,Z990,Z990⟩,⟨Z1712,(R (R Z7073 u16 16) u80 80),Z1712,Z1712⟩,Z3044⟩,⟨⟨Z174,(R (R (R Z5350 u62 62) u84 84) u126 126),Z174,Z174⟩,⟨Z1179,(R (R Z6314 u16 16) u80 80),Z1179,Z1179⟩,⟨(R Z2184 u108 108),Z7341,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3456⟩,⟨⟨(R u65 Z434 65),Z5601,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,Z6470,Z1358,Z1358⟩,⟨(R u113 Z2508 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3856⟩,⟨⟨(R Z586 u16 16),(R (R Z5862 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1490 93),Z6704,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2719 113),Z7658,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R (R Z4702 u48 48) u62 62) u126 126)⟩⟩,⟨⟨⟨Z35,(R Z5042 u48 48),Z35,Z35⟩,⟨Z1006,Z6178,Z1006,Z1006⟩,⟨Z1800,Z7177,Z1800,Z1800⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z244,(R Z5402 u84 84),Z244,Z244⟩,⟨Z1199,Z6352,Z1199,Z1199⟩,⟨(R Z2239 u108 108),(R (R Z7407 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3528⟩,⟨⟨Z491,(R (R Z5641 u62 62) u126 126),Z491,Z491⟩,⟨Z1395,Z6512,Z1395,Z1395⟩,⟨(R u49 Z2526 49),Z7508,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R (R (R Z4042 u8 8) u62 62) u126 126)⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5990,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z6781 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2831,Z7699,Z2831,Z2831⟩,(R (R Z4788 u8 8) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5122 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1117,Z6222,Z1117,Z1117⟩,⟨(R (R Z1869 u104 104) u108 108),Z7218,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u124 Z3309 124)⟩,⟨⟨Z288,(R (R Z5462 u62 62) u126 126),Z288,Z288⟩,⟨(R (R Z1249 u84 84) u120 120),Z6392,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u109 Z2320 109),(R (R Z7430 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3632⟩,⟨⟨Z511,(R (R Z5707 u62 62) u126 126),Z511,Z511⟩,⟨Z1418,(R Z6566 u64 64),Z1418,Z1418⟩,⟨Z2575,(R Z7563 u64 64),Z2575,Z2575⟩,(R Z4310 u84 84)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6030,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),(R Z6805 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u56 (R u40 Z2859 40) 56),(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5317 u36 36) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1142,Z6270,Z1142,Z1142⟩,⟨(R u40 (R u39 Z1984 39) 40),(R (R Z7303 u16 16) u80 80),(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,Z3355⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z5536,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1328,Z6428,Z1328,Z1328⟩,⟨(R u109 Z2409 109),(R (R Z7456 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3733⟩,⟨⟨(R Z560 u79 79),(R Z5768 u36 36),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u124 Z1455 124),(R Z6638 u108 108),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2613 113),Z7599,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4490⟩,⟨⟨(R Z932 u84 84),Z6082,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1637,Z6837,Z1637,Z1637⟩,(R u124 Z2988 124),(R Z4940 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4995,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z994,Z6146,Z994,Z994⟩,⟨Z1749,(R (R Z7080 u16 16) u80 80),Z1749,Z1749⟩,(R u124 Z3083 124)⟩,⟨⟨Z182,(R (R Z5358 u48 48) u84 84),Z182,Z182⟩,⟨Z1183,(R (R Z6326 u16 16) u80 80),Z1183,Z1183⟩,⟨(R Z2188 u108 108),Z7347,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3464⟩,⟨⟨(R u65 Z447 65),Z5607,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,Z6478,Z1369,Z1369⟩,⟨(R u113 Z2512 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3875⟩,⟨⟨Z599,Z5962,Z599,Z599⟩,⟨(R u93 Z1494 93),Z6752,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2779,(R Z7669 u108 108),Z2779,Z2779⟩,(R Z4737 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5075 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),Z6186,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1813 u103 103),(R (R Z7189 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z3237 u47 47)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R (R Z5410 u48 48) u62 62) u84 84) u126 126),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u56 Z1205 56),Z6360,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R (R Z2263 u36 36) u48 48) u60 60),(R (R Z7412 u16 16) u80 80),(R (R (R Z2263 u36 36) u48 48) u60 60),(R (R (R Z2263 u36 36) u48 48) u60 60)⟩,Z3564⟩,⟨⟨Z498,Z5657,Z498,Z498⟩,⟨Z1403,Z6524,Z1403,Z1403⟩,⟨(R u49 Z2531 49),Z7516,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R (R Z4114 u62 62) u126 126)⟩,⟨⟨Z715,(R Z6002 u108 108),Z715,Z715⟩,⟨(R u93 Z1531 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7717 u64 64) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R (R (R (R Z4797 u8 8) u62 62) u84 84) u126 126)⟩⟩,⟨⟨⟨Z88,Z5142,Z88,Z88⟩,⟨Z1124,(R (R Z6234 u16 16) u80 80),Z1124,Z1124⟩,⟨(R u109 Z1917 109),Z7233,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z3319⟩,⟨⟨Z292,(R (R (R Z5471 u36 36) u62 62) u126 126),Z292,Z292⟩,⟨(R u29 Z1255 29),Z6402,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2324 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3639⟩,⟨⟨Z522,(R (R Z5720 u38 38) u48 48),Z522,Z522⟩,⟨Z1425,Z6580,Z1425,Z1425⟩,⟨(R u49 Z2579 49),(R Z7571 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4336 u38 38)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6042 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),Z6812,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2928 113),(R (R Z4869 u8 8) u38 38)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5329 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1146,Z6284,Z1146,Z1146⟩,⟨(R u45 Z2084 45),Z7309,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3375⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z5542 u36 36) u38 38),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1344,Z6436,Z1344,Z1344⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R (R Z7468 u16 16) u80 80) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3793⟩,⟨⟨(R Z564 u79 79),(R (R (R (R Z5781 u36 36) u48 48) u62 62) u126 126),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1469 29),(R Z6648 u108 108),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2617 113),(R Z7626 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4546 u62 62) u126 126)⟩,⟨⟨Z941,Z6092,Z941,Z941⟩,⟨Z1650,(R Z6873 u64 64),Z1650,Z1650⟩,(R Z3023 u60 60),(R (R Z4947 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5005,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z998,Z6154,Z998,Z998⟩,⟨Z1756,Z7095,Z1756,Z1756⟩,(R u124 Z3091 124)⟩,⟨⟨(R Z190 u84 84),(R (R (R Z5371 u62 62) u84 84) u126 126),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1191,(R (R Z6336 u16 16) u80 80),Z1191,Z1191⟩,⟨Z2199,(R (R Z7382 u64 64) u108 108),Z2199,Z2199⟩,Z3491⟩,⟨⟨Z471,(R (R Z5612 u36 36) u48 48),Z471,Z471⟩,⟨Z1381,(R Z6490 u64 64),Z1381,Z1381⟩,⟨(R u113 Z2516 113),Z7492,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3883⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5974,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1498 93),Z6765,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2784 u120 120) u126 126),Z7674,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,(R Z4744 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5082 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),Z6194,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,(R (R Z7193 u16 16) u80 80),Z1847,Z1847⟩,Z3258⟩,⟨⟨Z277,(R (R Z5429 u62 62) u126 126),Z277,Z277⟩,⟨Z1212,Z6368,Z1212,Z1212⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R Z7419 u16 16) u80 80),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,Z3585⟩,⟨⟨Z502,(R (R (R Z5670 u36 36) u62 62) u126 126),Z502,Z502⟩,⟨Z1409,(R Z6544 u108 108),Z1409,Z1409⟩,⟨(R u113 Z2551 113),Z7533,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z4254 u84 84)⟩,⟨⟨(R Z721 u80 80),Z6012,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1554 29),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u56 (R u40 Z2843 40) 56),(R Z7776 u108 108),(R u56 (R u40 Z2843 40) 56),(R u56 (R u40 Z2843 40) 56)⟩,(R (R Z4804 u8 8) u38 38)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5148 u36 36) u38 38),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1132,Z6242,Z1132,Z1132⟩,⟨Z1969,(R (R Z7294 u16 16) u80 80),Z1969,Z1969⟩,Z3326⟩,⟨⟨Z296,(R Z5494 u48 48),Z296,Z296⟩,⟨(R u93 Z1292 93),Z6408,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2329,(R (R Z7440 u16 16) u80 80),Z2329,Z2329⟩,Z3647⟩,⟨⟨Z541,Z5737,Z541,Z541⟩,⟨Z1440,Z6588,Z1440,Z1440⟩,⟨(R u49 Z2589 49),Z7576,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4366⟩,⟨⟨Z894,Z6054,Z894,Z894⟩,⟨(R Z1604 u79 79),Z6820,(R Z1604 u79 79),(R Z1604 u79 79)⟩,Z2946,(R (R (R (R Z4896 u8 8) u48 48) u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R Z5335 u48 48) u84 84),Z141,Z141⟩,⟨Z1155,(R (R Z6298 u16 16) u80 80),Z1155,Z1155⟩,⟨(R u109 Z2122 109),Z7318,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3422⟩,⟨⟨Z391,(R Z5553 u38 38),Z391,Z391⟩,⟨Z1348,(R Z6446 u64 64),Z1348,Z1348⟩,⟨(R u49 Z2490 49),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3823⟩,⟨⟨Z569,(R (R (R Z5800 u38 38) u62 62) u126 126),Z569,Z569⟩,⟨(R u29 Z1477 29),Z6664,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2662 124),Z7637,(R u124 Z2662 124),(R u124 Z2662 124)⟩,(R Z4586 u36 36)⟩,⟨⟨Z962,Z6106,Z962,Z962⟩,⟨(R Z1656 u80 80),(R (R Z6942 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u124 Z3030 124),(R (R Z4964 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5016 u36 36) u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1002,(R Z6166 u64 64),Z1002,Z1002⟩,⟨Z1763,Z7126,Z1763,Z1763⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z194,(R (R (R (R Z5380 u36 36) u62 62) u84 84) u126 126),Z194,Z194⟩,⟨Z1195,(R (R Z6343 u16 16) u80 80),Z1195,Z1195⟩,⟨Z2235,(R (R Z7400 u16 16) u80 80),Z2235,Z2235⟩,Z3500⟩,⟨⟨Z483,Z5632,Z483,Z483⟩,⟨Z1388,Z6500,Z1388,Z1388⟩,⟨Z2522,(R Z7500 u64 64),Z2522,Z2522⟩,(R (R Z3988 u8 8) u84 84)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5982,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),Z6773,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u56 Z2796 56),Z7682,(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R (R Z4784 u8 8) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5100 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,(R Z6208 u108 108),Z1107,Z1107⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7198 u16 16) u80 80),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z3263⟩,⟨⟨Z284,(R Z5449 u48 48),Z284,Z284⟩,⟨Z1229,Z6382,Z1229,Z1229⟩,⟨(R u109 Z2316 109),(R (R Z7425 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3614⟩,⟨⟨Z507,(R Z5693 u48 48),Z507,Z507⟩,⟨Z1413,Z6554,Z1413,Z1413⟩,⟨(R u113 Z2555 113),Z7552,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R (R Z4275 u36 36) u84 84)⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z6020,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1564 29),(R Z6799 u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u56 (R u40 Z2850 40) 56),(R Z7818 u108 108),(R u56 (R u40 Z2850 40) 56),(R u56 (R u40 Z2850 40) 56)⟩,(R (R Z4817 u8 8) u38 38)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5173 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1136,Z6252,Z1136,Z1136⟩,⟨(R Z1974 u104 104),(R (R Z7298 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3337⟩,⟨⟨Z300,(R Z5502 u48 48),Z300,Z300⟩,⟨Z1321,Z6416,Z1321,Z1321⟩,⟨(R u109 Z2359 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3726⟩,⟨⟨Z548,(R Z5746 u48 48),Z548,Z548⟩,⟨(R u124 Z1446 124),Z6596,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2603 113),Z7582,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z4414 u62 62) u126 126)⟩,⟨⟨Z926,Z6066,Z926,Z926⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6828 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u124 Z2975 124),Z4915⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5343 u38 38) u84 84),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1171,(R (R Z6306 u16 16) u80 80),Z1171,Z1171⟩,⟨Z2152,Z7326,Z2152,Z2152⟩,Z3434⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z5580 u48 48),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1354,Z6458,Z1354,Z1354⟩,⟨(R u49 Z2498 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3847⟩,⟨⟨Z579,Z5842,Z579,Z579⟩,⟨(R u93 Z1486 93),Z6680,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2682 49),Z7641,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4649⟩,⟨⟨(R Z984 u84 84),Z6118,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7068 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u124 Z3034 124),Z4979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4989 u62 62) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z991,Z6134,Z991,Z991⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z7075 u16 16) u80 80) u108 108),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z3051⟩,⟨⟨Z176,(R Z5352 u84 84),Z176,Z176⟩,⟨Z1180,(R (R Z6316 u16 16) u80 80),Z1180,Z1180⟩,⟨(R Z2185 u108 108),(R Z7342 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3460⟩,⟨⟨(R u65 Z440 65),Z5602,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1359,Z6472,Z1359,Z1359⟩,⟨(R u113 Z2509 113),(R (R Z7483 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3861⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5868 u48 48) u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1491 93),Z6748,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2731,(R Z7659 u64 64),Z2731,Z2731⟩,(R (R (R Z4704 u48 48) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5049 u48 48) u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1007,Z6180,Z1007,Z1007⟩,⟨Z1801,(R Z7181 u108 108),Z1801,Z1801⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z247,(R (R Z5403 u48 48) u84 84),Z247,Z247⟩,⟨Z1200,Z6354,Z1200,Z1200⟩,⟨(R Z2240 u108 108),(R (R Z7409 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3536⟩,⟨⟨Z495,(R (R (R Z5645 u48 48) u62 62) u126 126),Z495,Z495⟩,⟨Z1396,Z6516,Z1396,Z1396⟩,⟨(R u49 Z2528 49),(R Z7511 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R (R Z4044 u8 8) u62 62) u126 126)⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5992,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7703,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R (R (R Z4789 u8 8) u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5125 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,Z6224,Z1118,Z1118⟩,⟨(R (R Z1870 u104 104) u108 108),Z7227,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z289,(R (R Z5464 u36 36) u38 38),Z289,Z289⟩,⟨(R Z1251 u120 120),Z6394,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2321 109),(R (R Z7432 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3633⟩,⟨⟨Z512,(R (R Z5712 u36 36) u48 48),Z512,Z512⟩,⟨Z1419,(R Z6574 u108 108),Z1419,Z1419⟩,⟨(R u49 Z2576 49),(R Z7566 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4314⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6034,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6806,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,(R (R u56 Z2862 56) u64 64),(R (R Z4840 u8 8) u38 38)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5318 u38 38) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1143,Z6276,Z1143,Z1143⟩,⟨(R u40 (R u39 Z1987 39) 40),(R (R Z7305 u16 16) u80 80),(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,Z3357⟩,⟨⟨(R Z349 u103 103),(R Z5537 u48 48),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1335,Z6430,Z1335,Z1335⟩,⟨(R u109 Z2411 109),(R (R Z7457 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3756⟩,⟨⟨(R Z561 u79 79),(R (R Z5774 u36 36) u48 48),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u124 Z1458 124),(R Z6640 u108 108),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2614 113),(R Z7612 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4492⟩,⟨⟨(R Z933 u84 84),Z6086,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1641,(R Z6838 u64 64),Z1641,Z1641⟩,(R Z2997 u126 126),(R Z4941 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4996,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z995,Z6148,Z995,Z995⟩,⟨Z1750,Z7083,Z1750,Z1750⟩,(R u124 Z3085 124)⟩,⟨⟨Z185,(R (R (R Z5361 u62 62) u84 84) u126 126),Z185,Z185⟩,⟨Z1184,(R (R Z6328 u16 16) u80 80),Z1184,Z1184⟩,⟨Z2189,Z7349,Z2189,Z2189⟩,Z3465⟩,⟨⟨Z455,(R (R Z5608 u36 36) u38 38),Z455,Z455⟩,⟨Z1370,Z6480,Z1370,Z1370⟩,⟨(R u113 Z2513 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3880⟩,⟨⟨Z605,Z5966,Z605,Z605⟩,⟨(R u93 Z1495 93),(R Z6757 u108 108),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7671 u108 108),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,(R Z4738 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5078 u36 36) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),Z6188,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1814 u103 103),(R (R Z7190 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z3242⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R (R Z5411 u48 48) u84 84),(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨Z1206,Z6362,Z1206,Z1206⟩,⟨(R (R Z2266 u36 36) u60 60),(R (R Z7414 u16 16) u80 80),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,Z3575⟩,⟨⟨Z499,(R Z5658 u48 48),Z499,Z499⟩,⟨Z1406,Z6528,Z1406,Z1406⟩,⟨(R u49 Z2532 49),Z7517,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4118⟩,⟨⟨(R Z718 u80 80),(R Z6004 u108 108),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7718,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R (R Z4798 u8 8) u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5143 u48 48),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1125,(R (R Z6236 u16 16) u80 80),Z1125,Z1125⟩,⟨Z1956,(R Z7247 u64 64),Z1956,Z1956⟩,Z3320⟩,⟨⟨Z293,(R Z5474 u38 38),Z293,Z293⟩,⟨(R u93 Z1281 93),Z6403,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2325 109),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3641⟩,⟨⟨(R u15 Z524 15),(R (R (R Z5723 u38 38) u62 62) u126 126),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1427,Z6582,Z1427,Z1427⟩,⟨(R u49 Z2586 49),Z7572,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z4345⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6046,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z6813,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2933 113),(R (R (R (R Z4874 u8 8) u38 38) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5330 u36 36) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1147,Z6286,Z1147,Z1147⟩,⟨(R u109 Z2110 109),Z7311,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3412⟩,⟨⟨Z380,(R (R (R Z5549 u36 36) u62 62) u126 126),Z380,Z380⟩,⟨Z1345,Z6438,Z1345,Z1345⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z7469 u16 16) u80 80) u108 108),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3794⟩,⟨⟨Z565,(R (R Z5782 u36 36) u48 48),Z565,Z565⟩,⟨(R u29 Z1470 29),Z6656,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2626,(R Z7629 u64 64),Z2626,Z2626⟩,Z4550⟩,⟨⟨Z957,Z6094,Z957,Z957⟩,⟨(R Z1653 u80 80),(R Z6877 u64 64),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u124 Z3026 124),(R (R (R Z4950 u62 62) u84 84) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5006,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,Z6156,Z999,Z999⟩,⟨Z1760,Z7107,Z1760,Z1760⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z191 u84 84),(R Z5372 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1192,(R (R Z6338 u16 16) u80 80),Z1192,Z1192⟩,⟨Z2209,Z7386,Z2209,Z2209⟩,Z3495⟩,⟨⟨Z472,(R (R (R Z5615 u36 36) u62 62) u126 126),Z472,Z472⟩,⟨Z1383,Z6494,Z1383,Z1383⟩,⟨(R u113 Z2517 113),(R Z7494 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3884⟩,⟨⟨(R Z615 u108 108),Z5976,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1499 93),Z6767,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2786 u120 120) u126 126),Z7675,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩,(R Z4745 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5083 u48 48) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),Z6198,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,(R (R (R Z7195 u16 16) u80 80) u108 108),Z1848,Z1848⟩,Z3259⟩,⟨⟨Z281,Z5436,Z281,Z281⟩,⟨(R u56 Z1214 56),(R Z6374 u108 108),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 Z2313 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3589⟩,⟨⟨Z503,(R Z5671 u36 36),Z503,Z503⟩,⟨Z1410,Z6546,Z1410,Z1410⟩,⟨(R u113 Z2552 113),Z7537,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z4256 u84 84)⟩,⟨⟨Z722,Z6014,Z722,Z722⟩,⟨(R u29 Z1555 29),Z6793,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u56 Z2844 56),(R Z7777 u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩,(R (R (R Z4811 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5155 u36 36) u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1133,Z6244,Z1133,Z1133⟩,⟨(R Z1971 u104 104),(R (R Z7295 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3327⟩,⟨⟨Z297,(R (R Z5497 u62 62) u126 126),Z297,Z297⟩,⟨(R u93 Z1293 93),Z6410,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2336 45),(R (R Z7442 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3649⟩,⟨⟨Z542,(R (R Z5741 u62 62) u126 126),Z542,Z542⟩,⟨Z1442,Z6590,Z1442,Z1442⟩,⟨(R u49 Z2590 49),(R Z7577 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4378⟩,⟨⟨Z906,Z6056,Z906,Z906⟩,⟨Z1606,(R Z6822 u108 108),Z1606,Z1606⟩,(R (R Z2969 u60 60) u62 62),(R (R (R Z4903 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z5338 u62 62) u84 84) u126 126),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1158,(R (R Z6300 u16 16) u80 80),Z1158,Z1158⟩,⟨Z2136,Z7320,Z2136,Z2136⟩,Z3430⟩,⟨⟨(R Z400 u80 80),(R (R Z5575 u62 62) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1349,Z6450,Z1349,Z1349⟩,⟨(R u49 Z2492 49),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3829⟩,⟨⟨Z573,(R (R (R (R Z5809 u38 38) u48 48) u62 62) u126 126),Z573,Z573⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6666,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u124 Z2668 124),Z7638,(R u124 Z2668 124),(R u124 Z2668 124)⟩,(R Z4596 u38 38)⟩,⟨⟨Z979,(R (R Z6110 u16 16) u80 80),Z979,Z979⟩,⟨(R Z1657 u80 80),(R (R Z6944 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u124 Z3031 124),(R Z4970 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5027 u38 38) u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1003,Z6170,Z1003,Z1003⟩,⟨Z1765,(R Z7169 u64 64),Z1765,Z1765⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u1 Z195 1),(R (R Z5381 u36 36) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1196,(R (R Z6344 u16 16) u80 80),Z1196,Z1196⟩,⟨(R Z2236 u108 108),(R (R Z7402 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3505⟩,⟨⟨Z486,(R Z5633 u48 48),Z486,Z486⟩,⟨Z1391,(R Z6506 u108 108),Z1391,Z1391⟩,⟨(R u49 Z2523 49),Z7501,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3994 u8 8)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5984,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),(R Z6778 u64 64),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7684 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,(R (R Z4785 u8 8) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5113 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,Z6210,Z1108,Z1108⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7199 u16 16) u80 80),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u124 Z3296 124)⟩,⟨⟨Z285,(R (R Z5452 u62 62) u126 126),Z285,Z285⟩,⟨Z1230,Z6386,Z1230,Z1230⟩,⟨(R u109 Z2317 109),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3615⟩,⟨⟨Z508,Z5697,Z508,Z508⟩,⟨Z1414,Z6558,Z1414,Z1414⟩,⟨(R u113 Z2556 113),Z7553,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R (R Z4280 u38 38) u84 84)⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z6022,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6800,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u56 (R u40 Z2852 40) 56),(R Z7819 u108 108),(R u56 (R u40 Z2852 40) 56),(R u56 (R u40 Z2852 40) 56)⟩,(R (R (R Z4824 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5181 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1137,Z6254,Z1137,Z1137⟩,⟨Z1975,(R (R (R Z7300 u16 16) u80 80) u108 108),Z1975,Z1975⟩,Z3339⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z5508 u62 62) u126 126),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1322,(R Z6422 u108 108),Z1322,Z1322⟩,⟨(R u109 Z2360 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3729⟩,⟨⟨Z554,(R (R Z5752 u62 62) u126 126),Z554,Z554⟩,⟨(R u124 Z1449 124),(R Z6598 u64 64),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2604 113),Z7584,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4418⟩,⟨⟨Z927,(R Z6074 u108 108),Z927,Z927⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6832 u108 108),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u124 Z2976 124),(R (R Z4919 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5345 u84 84),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1172,(R (R Z6308 u16 16) u80 80),Z1172,Z1172⟩,⟨Z2156,Z7332,Z2156,Z2156⟩,Z3451⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z5586 u62 62) u126 126),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1355,Z6460,Z1355,Z1355⟩,⟨(R u49 Z2505 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3848⟩,⟨⟨Z580,(R (R (R Z5845 u48 48) u62 62) u126 126),Z580,Z580⟩,⟨(R u93 Z1487 93),Z6690,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2708 113),(R Z7642 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4666 u62 62) u126 126)⟩,⟨⟨(R Z985 u84 84),Z6122,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7069 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u124 Z3035 124),Z4980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4991,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z992,Z6136,Z992,Z992⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7076 u16 16) u80 80),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u124 Z3079 124)⟩,⟨⟨Z178,(R (R Z5353 u36 36) u84 84),Z178,Z178⟩,⟨Z1181,(R (R (R Z6322 u16 16) u80 80) u108 108),Z1181,Z1181⟩,⟨(R Z2186 u108 108),Z7344,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3462⟩,⟨⟨(R u65 Z441 65),(R Z5603 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1360,Z6474,Z1360,Z1360⟩,⟨(R u113 Z2510 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3866⟩,⟨⟨Z593,Z5954,Z593,Z593⟩,⟨(R u93 Z1492 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2734,(R Z7667 u108 108),Z2734,Z2734⟩,(R (R Z4730 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5050 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1008,Z6182,Z1008,Z1008⟩,⟨Z1811,(R Z7187 u64 64),Z1811,Z1811⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z255,(R (R (R Z5406 u62 62) u84 84) u126 126),Z255,Z255⟩,⟨Z1201,Z6356,Z1201,Z1201⟩,⟨Z2241,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2241,Z2241⟩,Z3540⟩,⟨⟨Z496,(R Z5646 u48 48),Z496,Z496⟩,⟨Z1400,Z6518,Z1400,Z1400⟩,⟨(R u49 Z2529 49),Z7513,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z4094⟩,⟨⟨(R Z696 u13 13),Z5994,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1528 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2835 u120 120),(R Z7712 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (R (R Z4790 u8 8) u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5132,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1121,Z6226,Z1121,Z1121⟩,⟨(R u109 Z1905 109),(R Z7231 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3317⟩,⟨⟨Z290,(R Z5467 u36 36),Z290,Z290⟩,⟨(R (R Z1252 u84 84) u120 120),Z6396,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u109 Z2322 109),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3635⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5715 u36 36) u62 62) u126 126),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1421,(R Z6576 u108 108),Z1421,Z1421⟩,⟨(R u49 Z2577 49),Z7567,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z4326⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6036,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),Z6807,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2895 49),(R (R (R Z4847 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5322 u48 48) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1144,Z6278,Z1144,Z1144⟩,⟨(R u39 Z1993 39),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z3359⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z5540 u62 62) u126 126),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1336,Z6432,Z1336,Z1336⟩,⟨(R u109 Z2420 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3763⟩,⟨⟨Z562,(R (R (R Z5777 u36 36) u62 62) u126 126),Z562,Z562⟩,⟨(R Z1460 u84 84),(R Z6642 u108 108),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u113 Z2615 113),Z7618,(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z4506 u62 62) u126 126)⟩,⟨⟨Z934,Z6088,Z934,Z934⟩,⟨Z1643,(R (R Z6868 u64 64) u108 108),Z1643,Z1643⟩,Z2999,(R (R Z4942 u36 36) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4997 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z996,Z6150,Z996,Z996⟩,⟨Z1751,Z7089,Z1751,Z1751⟩,(R u124 Z3087 124)⟩,⟨⟨(R Z188 u84 84),(R (R Z5363 u36 36) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1186,(R (R Z6330 u16 16) u80 80),Z1186,Z1186⟩,⟨Z2197,(R Z7352 u64 64),Z2197,Z2197⟩,Z3488⟩,⟨⟨Z459,(R Z5610 u36 36),Z459,Z459⟩,⟨Z1375,Z6484,Z1375,Z1375⟩,⟨(R u113 Z2514 113),Z7489,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3881⟩,⟨⟨(R Z612 u80 80),(R (R Z5970 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1496 93),(R Z6763 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7672 u64 64) u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,(R Z4740 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5079 u38 38) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),Z6190,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,(R (R Z7191 u16 16) u80 80),Z1815,Z1815⟩,Z3245⟩,⟨⟨Z275,(R (R (R Z5417 u62 62) u84 84) u126 126),Z275,Z275⟩,⟨(R u56 Z1208 56),Z6364,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R (R Z2267 u36 36) u48 48) u60 60),(R (R Z7417 u16 16) u80 80),(R (R (R Z2267 u36 36) u48 48) u60 60),(R (R (R Z2267 u36 36) u48 48) u60 60)⟩,Z3581⟩,⟨⟨Z500,(R (R Z5661 u62 62) u126 126),Z500,Z500⟩,⟨Z1407,Z6534,Z1407,Z1407⟩,⟨(R u113 Z2549 113),Z7518,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z4165⟩,⟨⟨(R Z719 u80 80),Z6006,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2839 u103 103),Z7719,(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4802 u8 8)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5146 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1127,Z6238,Z1127,Z1127⟩,⟨Z1957,(R (R Z7277 u64 64) u108 108),Z1957,Z1957⟩,Z3323⟩,⟨⟨Z294,Z5488,Z294,Z294⟩,⟨(R u93 Z1286 93),Z6404,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2326 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3642⟩,⟨⟨(R u15 Z531 15),Z5732,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1430,Z6584,Z1430,Z1430⟩,⟨(R u49 Z2587 49),Z7573,(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R (R Z4362 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6050,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),(R Z6817 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2939 113),(R (R (R Z4887 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5331 u38 38) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R (R Z6294 u16 16) u80 80),Z1148,Z1148⟩,⟨(R u109 Z2116 109),(R Z7313 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3413⟩,⟨⟨Z382,(R Z5550 u36 36),Z382,Z382⟩,⟨Z1346,Z6440,Z1346,Z1346⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z7470 u16 16) u80 80) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3799⟩,⟨⟨Z567,(R (R (R Z5788 u36 36) u62 62) u126 126),Z567,Z567⟩,⟨(R u29 Z1473 29),Z6658,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2628,Z7634,Z2628,Z2628⟩,(R (R Z4553 u36 36) u38 38)⟩,⟨⟨Z959,(R Z6098 u64 64),Z959,Z959⟩,⟨Z1654,(R Z6880 u64 64),Z1654,Z1654⟩,(R u124 Z3028 124),Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5007 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1000,Z6158,Z1000,Z1000⟩,⟨Z1761,Z7112,Z1761,Z1761⟩,(R u124 Z3096 124)⟩,⟨⟨(R Z192 u84 84),(R (R (R Z5373 u36 36) u38 38) u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1193,(R (R Z6340 u16 16) u80 80),Z1193,Z1193⟩,⟨(R Z2215 u47 47),(R (R Z7398 u16 16) u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3496⟩,⟨⟨Z475,(R Z5616 u36 36),Z475,Z475⟩,⟨Z1384,Z6496,Z1384,Z1384⟩,⟨(R u113 Z2519 113),Z7495,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3885⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5978,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1500,Z6768,Z1500,Z1500⟩,⟨Z2787,(R Z7677 u64 64),Z2787,Z2787⟩,(R (R (R Z4749 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5086 u62 62) u84 84) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1091,Z6200,Z1091,Z1091⟩,⟨Z1854,(R (R Z7196 u16 16) u80 80),Z1854,Z1854⟩,Z3260⟩,⟨⟨Z282,(R (R Z5441 u62 62) u126 126),Z282,Z282⟩,⟨(R u56 Z1216 56),(R Z6376 u108 108),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 Z2314 109),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3594⟩,⟨⟨Z504,(R (R (R Z5678 u38 38) u62 62) u126 126),Z504,Z504⟩,⟨Z1411,Z6548,Z1411,Z1411⟩,⟨(R u113 Z2553 113),(R Z7546 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z4258 u84 84)⟩,⟨⟨(R u15 Z741 15),Z6016,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6794,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u56 (R u40 Z2846 40) 56),Z7785,(R u56 (R u40 Z2846 40) 56),(R u56 (R u40 Z2846 40) 56)⟩,(R Z4815 u8 8)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5163 u38 38) u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1134,Z6246,Z1134,Z1134⟩,⟨(R Z1972 u104 104),(R (R Z7296 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3328⟩,⟨⟨Z298,Z5498,Z298,Z298⟩,⟨(R u93 Z1299 93),Z6412,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3651⟩,⟨⟨Z546,Z5742,Z546,Z546⟩,⟨(R u124 Z1443 124),Z6592,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2591 49),Z7579,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z4382 u36 36)⟩,⟨⟨Z907,Z6058,Z907,Z907⟩,⟨(R Z1627 u16 16),Z6823,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R Z2970 u60 60),(R Z4905 u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5340 u84 84),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1167,(R (R Z6302 u16 16) u80 80),Z1167,Z1167⟩,⟨Z2150,Z7321,Z2150,Z2150⟩,Z3432⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5576,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1350,Z6452,Z1350,Z1350⟩,⟨(R u49 Z2494 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3830⟩,⟨⟨Z574,(R (R (R Z5816 u38 38) u62 62) u126 126),Z574,Z574⟩,⟨(R u93 Z1484 93),Z6668,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7639,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,(R (R (R Z4614 u38 38) u62 62) u126 126)⟩,⟨⟨Z980,Z6114,Z980,Z980⟩,⟨(R Z1658 u80 80),(R (R Z7053 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u124 Z3032 124),Z4973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5036,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,(R (R Z6174 u16 16) u80 80),Z1004,Z1004⟩,⟨(R Z1789 u36 36),(R (R Z7173 u16 16) u80 80),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z221 65),(R (R Z5383 u38 38) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1197,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1197,Z1197⟩,⟨(R Z2237 u108 108),(R (R (R Z7404 u16 16) u80 80) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3506⟩,⟨⟨Z488,(R (R Z5636 u62 62) u126 126),Z488,Z488⟩,⟨Z1392,(R Z6508 u108 108),Z1392,Z1392⟩,⟨(R u49 Z2524 49),Z7506,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3996 u8 8)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5986,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u39 Z2807 39),(R Z7687 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R (R Z4786 u8 8) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5116,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1111,Z6216,Z1111,Z1111⟩,⟨(R Z1867 u104 104),(R (R Z7200 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u124 Z3297 124)⟩,⟨⟨Z286,Z5458,Z286,Z286⟩,⟨Z1235,Z6388,Z1235,Z1235⟩,⟨(R u109 Z2318 109),(R (R Z7428 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3616⟩,⟨⟨Z509,(R (R (R Z5700 u48 48) u62 62) u126 126),Z509,Z509⟩,⟨Z1415,Z6562,Z1415,Z1415⟩,⟨(R u113 Z2557 113),(R Z7556 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z4290 u84 84)⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z6024,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u29 Z1566 29),Z6801,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u56 Z2853 56),(R Z7823 u108 108),(R u56 Z2853 56),(R u56 Z2853 56)⟩,(R Z4827 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5185 u48 48) u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1139,Z6258,Z1139,Z1139⟩,⟨(R Z1976 u104 104),(R (R Z7301 u16 16) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3351⟩,⟨⟨Z329,(R (R Z5519 u62 62) u126 126),Z329,Z329⟩,⟨Z1323,(R Z6424 u108 108),Z1323,Z1323⟩,⟨(R u109 Z2362 109),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3730⟩,⟨⟨Z558,(R (R (R Z5756 u36 36) u38 38) u48 48),Z558,Z558⟩,⟨Z1451,(R Z6630 u108 108),Z1451,Z1451⟩,⟨(R u113 Z2605 113),(R Z7587 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4462 u62 62) u126 126)⟩,⟨⟨(R Z930 u84 84),Z6078,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6833,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u124 Z2986 124),(R Z4938 u84 84)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5346 u84 84),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1173,(R (R Z6310 u16 16) u80 80),Z1173,Z1173⟩,⟨Z2182,Z7334,Z2182,Z2182⟩,Z3452⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z5593 u48 48),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1356,(R Z6466 u108 108),Z1356,Z1356⟩,⟨(R u113 Z2506 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3854⟩,⟨⟨Z581,(R (R Z5852 u62 62) u126 126),Z581,Z581⟩,⟨(R u93 Z1488 93),Z6694,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2713 113),(R Z7653 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4686 u62 62) u126 126)⟩,⟨⟨(R Z986 u84 84),Z6126,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7070 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3038,Z4984⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25861 ok25861)
