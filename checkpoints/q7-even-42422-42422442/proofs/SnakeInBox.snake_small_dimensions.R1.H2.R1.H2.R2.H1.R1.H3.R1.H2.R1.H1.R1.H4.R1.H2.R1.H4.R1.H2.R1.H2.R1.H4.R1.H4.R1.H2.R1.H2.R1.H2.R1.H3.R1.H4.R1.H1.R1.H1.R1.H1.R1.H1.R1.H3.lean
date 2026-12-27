import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s40327 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 17181081620) (lf 57349)) (node (lf 1253401) (lf 963870381587324982) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 100066161770526) (lf 4094074909) (lf 4094074909)) (node (lf 17114603743) (lf 1044920335768289302) (lf 17114603743) (lf 17114603743))) (node (node (lf 10134610055) (lf 3342675) (lf 11140530214) (lf 10134610055)) (node (lf 1876133) (lf 17046986878) (lf 1876133) (lf 1876133)) (node (lf 954873085387358340) (lf 139649654702126) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443547813) (lf 1044926383417786406) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750407) (lf 3441023) (lf 1044925280483213348) (lf 25840603750407)) (node (lf 1062952877964951692) (lf 8265096187314162008080) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 59928820162573) (lf 13422395464) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679219) (lf 1071971070926241872) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004465171) (lf 1144000075715338268) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996881045) (lf 6420178592157042720796) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1130531059214909452) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 9395699724) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597573) (lf 3326247) (lf 8560181044298291658772) (lf 1597573)) (node (lf 10268868744) (lf 12885426211) (lf 10268868744) (lf 10268868744)) (node (lf 8523341879) (lf 1144001175227039774) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564942032) (lf 13154607172) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9740205143287027277828) (lf 3490145) (lf 13153894456) (lf 9740205143287027277828)) (node (lf 12282290311) (lf 7822122127965194256400) (lf 12282290311) (lf 12282290311)) (node (lf 1646665) (lf 9371846808334429126708) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1044931880975925296) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671480971) (lf 878307490117713936) (lf 7674728331454972461094) (lf 10671480971)) (node (lf 105015240155303) (lf 6641539518842936737816) (lf 105015240155303) (lf 105015240155303)) (node (lf 14966907023) (lf 139652204838996) (lf 14966907023) (lf 14966907023)) (node (lf 16443662517) (lf 81372987424776) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516339658901) (lf 963857187447791646) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633258007) (lf 9371729701549977747484) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951382) (lf 137998239203342) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249067233) (lf 9076536751577721241612) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1409392645) (lf 3178809) (lf 8560027923010472411158) (lf 1409392645)) (node (lf 990878240020267148) (lf 116553870311459) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806208975238779568176) (lf 7084369475098456277038) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 16846340214) (lf 1990885) (lf 1990885))) (node (node (lf 13490135177) (lf 3260781) (lf 114362497499206) (lf 13490135177)) (node (lf 127555161342116) (lf 7379481334988652527632) (lf 127555161342116) (lf 127555161342116)) (node (lf 57729259970569) (lf 7822284278442500816950) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908967) (lf 138004682096696) (lf 1908967) (lf 1908967))) (node (node (lf 44533509398541) (lf 810731500307120152) (lf 1044942872669356088) (lf 44533509398541)) (node (lf 1450159) (lf 7379508360984463310872) (lf 1450159) (lf 1450159)) (node (lf 15101206673) (lf 1130494775062216712) (lf 15101206673) (lf 15101206673)) (node (lf 13798732086115580952630) (lf 130851011411976) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 30238650343447) (lf 963865983540641827) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813337) (lf 7822320292945868685340) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549291054145536024) (lf 9932333076) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3482023) (lf 114358739402766) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 3195205) (lf 8560226081394077073430) (lf 1105927)) (node (lf 303139) (lf 1144030864524427348) (lf 303139) (lf 303139)) (node (lf 680003) (lf 8265042160611307880494) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 1130534359360454692) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143965709) (lf 3277175) (lf 17181802604) (lf 42333143965709)) (node (lf 11879669901) (lf 8264961079325340647440) (lf 11879669901) (lf 11879669901)) (node (lf 1044949476249747652) (lf 900825483691229248) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1639370194860933196) (lf 140750642962500) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 7674638247921714299016) (lf 13087473688) (lf 1153035867104346182) (lf 7674638247921714299016)) (node (lf 12282388627) (lf 9371810764144247308312) (lf 12282388627) (lf 12282388627)) (node (lf 7852433429) (lf 698136016963354636) (lf 7852433429) (lf 7852433429)) (node (lf 17249001705) (lf 7674737322161552801800) (lf 17249001705) (lf 17249001705))) (node (node (lf 100615582834823) (lf 1008905283517022260) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056381) (lf 7895990176750040891422) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1130537656821645332) (lf 2056395) (lf 2056395)) (node (lf 3490065) (lf 9002947934765865107470) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 90119) (lf 3522847) (lf 7305649324896429572116) (lf 90119)) (node (lf 1677910025) (lf 13087719478) (lf 1677910025) (lf 1677910025)) (node (lf 1581245) (lf 7822284265248361283614) (lf 1581245) (lf 1581245)) (node (lf 14967038111) (lf 1130537656955863062) (lf 14967038111) (lf 14967038111))) (node (node (lf 13355901063) (lf 3178841) (lf 130853024677926) (lf 13355901063)) (node (lf 15369412773) (lf 5829855753602429288464) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 100067638165556) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1130534359494672422) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961448981879765196810) (lf 734170311808974864) (lf 7305793448880598712356) (lf 9961448981879765196810)) (node (lf 61026184060971) (lf 123154966773776) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027415751) (lf 9371900862525073948744) (lf 14027415751) (lf 14027415751)) (node (lf 16577880275) (lf 1071984265065775208) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801155093) (lf 810734798842003486) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675319574692) (lf 7379409283991684235292) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5839052823) (lf 140747891376140) (lf 5839052823) (lf 5839052823)) (node (lf 1720444884026638398) (lf 129751768203276) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1597575) (lf 3408175) (lf 10066788374) (lf 1597575)) (node (lf 1286299) (lf 1144019866924638272) (lf 1286299) (lf 1286299)) (node (lf 12953575607) (lf 9371909846634584522782) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 16845946950) (lf 876645) (lf 876645))) (node (node (lf 10268778631) (lf 3195235) (lf 15838576696) (lf 10268778631)) (node (lf 8486322024707295297670) (lf 6420178585559972954128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1144013269854945332) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 1098975076504469552) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222791) (lf 963859940119330832) (lf 9002947947960004640806) (lf 11745222791)) (node (lf 131403519221903) (lf 86871619387416) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074081079438) (lf 139653010145376) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1103514964915290292) (lf 7305586267904576503816) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136316053) (lf 13087522846) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 98966515908636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510272597) (lf 936833944174329870) (lf 6510272597) (lf 6510272597)) (node (lf 141304291655872) (lf 9002893890470824935436) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 7305658333195195957270) (lf 4630683653)) (node (lf 1302559) (lf 117660831105100) (lf 1302559) (lf 1302559)) (node (lf 1441187619047669808) (lf 7896026214343152943150) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 747687708499165220) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3260783) (lf 17181491270) (lf 2885787659)) (node (lf 127555161325704) (lf 95667175669776) (lf 127555161325704) (lf 127555161325704)) (node (lf 7047028745) (lf 109963377180726) (lf 7047028745) (lf 7047028745)) (node (lf 7449976939) (lf 1130512371275055172) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605750796) (lf 864774695835664408) (lf 140750776483896) (lf 10035389090457605750796)) (node (lf 11879702673) (lf 9371756720948718764056) (lf 11879702673) (lf 11879702673)) (node (lf 5839151123) (lf 891797947497889800) (lf 5839151123) (lf 5839151123)) (node (lf 17114783975) (lf 1153011673687425032) (lf 17114783975) (lf 17114783975))) (node (node (lf 47830836371475) (lf 11677491246) (lf 47830836371475) (lf 47830836371475)) (node (lf 1405158271937331224) (lf 1144000075715411996) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827037) (lf 1130493676355878932) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 135249460641806) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 91270471270436) (lf 4764803079)) (node (lf 1351843) (lf 14362632278) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 963865983540887598) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 1130538757407031332) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731940491) (lf 3187075) (lf 17181868148) (lf 9731940491)) (node (lf 12685025421) (lf 864770298393133072) (lf 12685025421) (lf 12685025421)) (node (lf 1044949476249731208) (lf 9371846814931498893376) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826438291503) (lf 1044943975603830854) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1543675923) (lf 783715955829489692) (lf 1153055658985029712) (lf 1543675923)) (node (lf 1482805) (lf 9371846792941266337816) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 10403020812) (lf 117112149942421) (lf 117112149942421)) (node (lf 17181884660) (lf 1153055654153191432) (lf 17181884660) (lf 17181884660))) (node (node (lf 118208171532435) (lf 13087703092) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056383) (lf 6715425577628246376478) (lf 2056383) (lf 2056383)) (node (lf 15101304989) (lf 1130493676490096662) (lf 15101304989) (lf 15101304989)) (node (lf 3211543) (lf 6051207677487115059220) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548875) (lf 3260709) (lf 792714902036152340) (lf 548875)) (node (lf 3825410069) (lf 105558217089088) (lf 3825410069) (lf 3825410069)) (node (lf 1548445) (lf 9371810767442782191646) (lf 1548445) (lf 1548445)) (node (lf 1843297) (lf 11141341222) (lf 1843297) (lf 1843297))) (node (node (lf 13745036271623) (lf 3359067) (lf 107763951239216) (lf 13745036271623)) (node (lf 56628540203047) (lf 7084234350616960499728) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736542807803314182) (lf 7822284277342989189172) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927751) (lf 1130538757541249062) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731956875) (lf 711647910458277904) (lf 9002902910864219226148) (lf 9731956875)) (node (lf 25841409253391) (lf 6420169582758764707864) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040730823) (lf 14227767372) (lf 16040730823) (lf 16040730823)) (node (lf 2007157) (lf 1130537662727225452) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 878307491057238046) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098981675319459988) (lf 9371657643955939688476) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 103367511432038389123694614) (lf 10403037198) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304358953151) (lf 6125057699778824273932) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1335443) (lf 3244337) (lf 127553416003606) (lf 1335443)) (node (lf 1286173) (lf 954873077803057219) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 6715425586424339398702) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 16846225512) (lf 942183) (lf 942183))) (node (node (lf 9731907717) (lf 3342691) (lf 108864805060676) (lf 9731907717)) (node (lf 11879637129) (lf 7379409277394614468624) (lf 11879637129) (lf 11879637129)) (node (lf 7047028807) (lf 9371900851529957670964) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 107762541953080) (lf 1908841) (lf 1908841))) (node (node (lf 9346855575561) (lf 9664225296) (lf 9002893910262034235440) (lf 9346855575561)) (node (lf 8781505959783715651750) (lf 7379481339386699038744) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 698139315229851656) (lf 1712209) (lf 1712209)) (node (lf 65428660084791) (lf 91268592222216) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 6641530511650192507012) (lf 810743593928343587) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968320663) (lf 100066027552796) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272537) (lf 1130533258372415502) (lf 6510272537) (lf 6510272537)) (node (lf 3219847) (lf 82472901722126) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 882787994900561942) (lf 11074084997)) (node (lf 10551960982613777399822) (lf 1597516) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1153027620231151792) (lf 7379562416274619760686) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925315) (lf 137999715598372) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3178869) (lf 134154378182736) (lf 13624254603)) (node (lf 10994736874783047434250) (lf 7822230214356251344912) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 110514274869385) (lf 12214435894) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 1130531062973005892) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316511015053) (lf 83567984533528) (lf 9076689904751377694788) (lf 97316511015053)) (node (lf 12953460881) (lf 8264961083723387158552) (lf 12953460881) (lf 12953460881)) (node (lf 14295916691) (lf 1130531058946473992) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 882780298319167496) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517438318590189256710) (lf 878307492533633076) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 516147) (lf 117658213859356) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 85222083723284) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 7231862345302922264590) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617434119) (lf 3342663) (lf 108862657576996) (lf 2617434119)) (node (lf 1351717) (lf 1144031961552699459) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 8265096203806836424750) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1130500274633703462) (lf 15906709733) (lf 15906709733))) (node (node (lf 10537279629) (lf 3416479) (lf 7305658340891777351716) (lf 10537279629)) (node (lf 15906349221) (lf 9371810759746200797200) (lf 15906349221) (lf 15906349221)) (node (lf 1925323) (lf 1144019866924712000) (lf 1925323) (lf 1925323)) (node (lf 16040943791) (lf 1130534361642156102) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 900827138327379996) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 1143997876692156440) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206549) (lf 792718755963994124) (lf 134705007206549) (lf 134705007206549)) (node (lf 2089211) (lf 6051198665889813790732) (lf 2089211) (lf 2089211))) (node (node (lf 118209782210711) (lf 864791188510081078) (lf 118209782210711) (lf 118209782210711)) (node (lf 1400987) (lf 7822230222052832739358) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 1130500273559961622) (lf 6510338135) (lf 6510338135)) (node (lf 3424537) (lf 9932570644) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 7305793440084505690132) (lf 1106053)) (node (lf 84122707067016) (lf 954870336271843392) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362592287) (lf 9371846796239801221150) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474257) (lf 458779) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 130853695766576) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 7895891089861657165840) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118210990497927) (lf 7822320306140008218676) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 891809493645049904) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938927759) (lf 819744752043212816) (lf 1153018272770555942) (lf 96217938927759)) (node (lf 91276186993368266130636814) (lf 8264843990133075312664) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040681671) (lf 1144037459110920268) (lf 16040681671) (lf 16040681671)) (node (lf 7852564533) (lf 1130538762775740532) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516339626131) (lf 954852741804097566) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508531) (lf 7379481341585722294300) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804653068487) (lf 747682759824424974) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099734106302) (lf 8560027917512914272268) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 872488965) (lf 3424565) (lf 6125057705276382412822) (lf 872488965)) (node (lf 1279055281468424204) (lf 13422362691) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 17114325167) (lf 7822230230848925761582) (lf 17114325167) (lf 17114325167)) (node (lf 548899) (lf 16846274670) (lf 548899) (lf 548899))) (node (node (lf 13490004101) (lf 3309929) (lf 130855037943876) (lf 13490004101)) (node (lf 15637815461) (lf 86871082516496) (lf 15637815461) (lf 15637815461)) (node (lf 57729796874309) (lf 9371954894725486215220) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 114359611818040) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44531361898505) (lf 734172511369134104) (lf 1153052358302613552) (lf 44531361898505)) (node (lf 8781505959233624260750) (lf 95667712540696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750363153) (lf 16845438984) (lf 53331750363153) (lf 53331750363153)) (node (lf 65427854778423) (lf 108860778528776) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 7822230220957683957892) (lf 900827139535339566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107986125593821334) (lf 8265006121918684200988) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5704851481) (lf 1130537656418992142) (lf 5704851481) (lf 5704851481)) (node (lf 3293443) (lf 96766553096206) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 7674728322658879438870) (lf 13221601413)) (node (lf 999886538786652302) (lf 963886874261880899) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441906352) (lf 105564793733166) (lf 140750441906352) (lf 140750441906352)) (node (lf 8929278100447367282850) (lf 1130512369127571492) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 3309941) (lf 134155988795496) (lf 1155085)) (node (lf 11745452171) (lf 7084369458605781860368) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035269) (lf 117659958689846) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 1098986071620747332) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697043081) (lf 963853888912908312) (lf 9076734940747651481668) (lf 114908697043081)) (node (lf 92487031301390908245950482) (lf 864774696439644184) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1744981) (lf 1098963530357309448) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 7305793433487435923464) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118207768879251) (lf 954862087988478004) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564861) (lf 139648446742556) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 1130512368053829652) (lf 1826971) (lf 1826971)) (node (lf 3244303) (lf 1153012773601722382) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9597689991) (lf 3375437) (lf 134151425392676) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 15033172035) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111478853765) (lf 117659421818926) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 891803996086911014) (lf 16443613413) (lf 16443613413))) (node (node (lf 17043571204107) (lf 3539325) (lf 1153012775078117412) (lf 17043571204107)) (node (lf 1062952877965000868) (lf 109960827043856) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 44535388921869) (lf 117660629778496) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718383) (lf 140754334302278) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161436819) (lf 1008913529384468508) (lf 14161436819) (lf 14161436819)) (node (lf 93089501971846011145191444) (lf 9371909843336049639448) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653364884) (lf 891797947766325260) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 208914994790460) (lf 1153003977374351372) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 7896026205551489900690) (lf 100060658950198) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548349) (lf 7084369466302363254814) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 891797948437413910) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 127553281785876) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90117) (lf 3440927) (lf 6125057704176870785044) (lf 90117)) (node (lf 31337759301653) (lf 1008906383028650038) (lf 31337759301653) (lf 31337759301653)) (node (lf 499765) (lf 9371765731446508404766) (lf 499765) (lf 499765)) (node (lf 15101321375) (lf 1130531059885998102) (lf 15101321375) (lf 15101321375))) (node (node (lf 11208351879) (lf 3424597) (lf 107763280150566) (lf 11208351879)) (node (lf 12148056197) (lf 17046683715) (lf 12148056197) (lf 12148056197)) (node (lf 1026930679425286276) (lf 7379517383576880857140) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 1130531060959739942) (lf 15369543845) (lf 15369543845))) (node (node (lf 81604190059559036492267526) (lf 3506559) (lf 1071946878650089508) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 116557896908816) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 1144024264971223112) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 1130534362313244752) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 1144021518205829148) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460757) (lf 6641539521041959993372) (lf 134702859460757) (lf 134702859460757)) (node (lf 7986667603) (lf 1130537656284774412) (lf 7986667603) (lf 7986667603)) (node (lf 1720444884563640414) (lf 107761535320076) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1138823) (lf 3244331) (lf 8560226080294565445652) (lf 1138823)) (node (lf 237595) (lf 12886237248) (lf 237595) (lf 237595)) (node (lf 4228243487) (lf 116558836432926) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668560) (lf 16845930564) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 84122371432583) (lf 3514795) (lf 13288128568) (lf 84122371432583)) (node (lf 15503646887) (lf 8264843985735028801552) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453701) (lf 954862082686812212) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 1130531061630828592) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745222795) (lf 79169937760272) (lf 8560172046994641551398) (lf 11745222795)) (node (lf 97318524477583) (lf 7084261376612771282968) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040648847) (lf 123159664394326) (lf 16040648847) (lf 16040648847)) (node (lf 16443547861) (lf 1153002877594271752) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108525703317) (lf 1008895937332641822) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633159703) (lf 6715425576528734748700) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108003719927611542) (lf 882790748645785614) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249067201) (lf 1153011673955860492) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483134469) (lf 3211577) (lf 8781388851895389683734) (lf 2483134469)) (node (lf 990895282651873428) (lf 116553870311491) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11806208975238779568176) (lf 7379517380278345973806) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 2097179) (lf 1876163) (lf 1876163))) (node (node (lf 7379382255801213173892) (lf 3162479) (lf 127556637229126) (lf 7379382255801213173892)) (node (lf 1044931881714614408) (lf 783705505100316688) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7047094345) (lf 8265006136212335362102) (lf 7047094345) (lf 7047094345)) (node (lf 15638241481) (lf 138005084799032) (lf 15638241481) (lf 15638241481))) (node (node (lf 44533509398537) (lf 819738699561877528) (lf 1107993268392067128) (lf 44533509398537)) (node (lf 12953460911) (lf 810731500911099928) (lf 12953460911) (lf 12953460911)) (node (lf 123709085524113) (lf 137997836550152) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783987) (lf 134149546344456) (lf 17114783987) (lf 17114783987))) (node (node (lf 47830836387863) (lf 963865988708352046) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558553) (lf 8265042150715703230492) (lf 35737953558553) (lf 35737953558553)) (node (lf 778315) (lf 10403086356) (lf 778315) (lf 778315)) (node (lf 3514795) (lf 127552879132686) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 9002947939163911618582) (lf 1006706695)) (node (lf 319523) (lf 1144030862041055299) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 109962840309806) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1098968479434702884) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143932933) (lf 3309943) (lf 135255903092846) (lf 42333143932933)) (node (lf 12685025445) (lf 100065222246416) (lf 12685025445) (lf 12685025445)) (node (lf 936859236700815496) (lf 7822320312737077985344) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906717924) (lf 140754334285892) (lf 15906717924) (lf 15906717924))) (node (node (lf 936845489248256136) (lf 1144003925751349272) (lf 1153055658313941062) (lf 936845489248256136)) (node (lf 16308953267) (lf 7822320290746845429784) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 698139315498287116) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985321) (lf 1153030365385375752) (lf 17248985321) (lf 17248985321))) (node (node (lf 118207768879239) (lf 12080021539) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564851) (lf 8264925058224903012382) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 1130538756333289492) (lf 1663131) (lf 1663131)) (node (lf 3277077) (lf 9076734911060837531662) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286727) (lf 3178789) (lf 7231871355800711905300) (lf 286727)) (node (lf 3825410071) (lf 1144014369366499382) (lf 3825410071) (lf 3825410071)) (node (lf 12953559197) (lf 7896071241543333707806) (lf 12953559197) (lf 12953559197)) (node (lf 2089183) (lf 1130538756467507222) (lf 2089183) (lf 2089183))) (node (node (lf 13356032135) (lf 3211609) (lf 135251071254566) (lf 13356032135)) (node (lf 125906229436549) (lf 6420151563962208682000) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687883271) (lf 9371765743541136310324) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047274567) (lf 1098969578946330662) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961448981879765196806) (lf 684626312694005776) (lf 8560172045895129923620) (lf 9961448981879765196806)) (node (lf 26941189316623) (lf 9371954874934276915216) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040730827) (lf 117661166649416) (lf 16040730827) (lf 16040730827)) (node (lf 16577880243) (lf 1130534363923857512) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004465157) (lf 819741998096760862) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098981675319574676) (lf 7822131141761518780444) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 7986667543) (lf 698139315632504846) (lf 7986667543) (lf 7986667543)) (node (lf 14093884494345342271550) (lf 134149814779916) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1204363) (lf 3457327) (lf 107762206408726) (lf 1204363)) (node (lf 1302683) (lf 1144021520621748288) (lf 1302683) (lf 1302683)) (node (lf 12953575599) (lf 123155906297886) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 13959913552) (lf 942181) (lf 942181))) (node (node (lf 110511187370119) (lf 3228003) (lf 15972810808) (lf 110511187370119)) (node (lf 11879637157) (lf 6641539514444890226704) (lf 11879637157) (lf 11879637157)) (node (lf 5436416071) (lf 7896161325630509187124) (lf 5436416071) (lf 5436416071)) (node (lf 16577781927) (lf 1130537658700693552) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745353871) (lf 1008895936393117712) (lf 1153035864956862502) (lf 11745353871)) (node (lf 131403384938639) (lf 9371657641756916432920) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978771065159822) (lf 698134917183275016) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2023543) (lf 7674521149379438624776) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626117) (lf 1144003926154002462) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 9371756723147742019612) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839167561) (lf 1130517865209397262) (lf 5839167561) (lf 5839167561)) (node (lf 3162371) (lf 1153035863212032012) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 1153012774138593302) (lf 4630814725)) (node (lf 10551816850382935736334) (lf 622627) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187618913452080) (lf 8264961095818015064110) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892547) (lf 1130494776941264932) (lf 1892547) (lf 1892547))) (node (node (lf 5033287691) (lf 3285391) (lf 127557308317776) (lf 5033287691)) (node (lf 1400875) (lf 9371729694952907980816) (lf 1400875) (lf 1400875)) (node (lf 99135754491495030974873608) (lf 9371846809433940754486) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7315742795) (lf 936856485035114564) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035389090457605750792) (lf 878307490654584856) (lf 1044949469739221048) (lf 10035389090457605750792)) (node (lf 106114751783057) (lf 7084369463003828371480) (lf 106114751783057) (lf 106114751783057)) (node (lf 102158438002440724053245970) (lf 1130512367248523272) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17114783959) (lf 747672308692598792) (lf 17114783959) (lf 17114783959))) (node (node (lf 30238650327047) (lf 13087653934) (lf 30238650327047) (lf 30238650327047)) (node (lf 516157) (lf 8265096193911231774748) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 747682760227078164) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 17181032462) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543626759) (lf 3227975) (lf 96768029491236) (lf 1543626759)) (node (lf 1368227) (lf 14362001475) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 1008901980485681198) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 140748495478820) (lf 7852564549) (lf 7852564549))) (node (node (lf 10537246859) (lf 3219847) (lf 17181884534) (lf 10537246859)) (node (lf 15906349233) (lf 7822284257551779889168) (lf 15906349233) (lf 15906349233)) (node (lf 1663051) (lf 954868679756578880) (lf 1663051) (lf 1663051)) (node (lf 1648378493627318318) (lf 1130531063107223622) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 3422740499) (lf 864780749122306076) (lf 3422740499) (lf 3422740499)) (node (lf 31339638579221) (lf 954846689524023320) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319253) (lf 738675560435449868) (lf 134704470319253) (lf 134704470319253)) (node (lf 16510779624) (lf 78074720927756) (lf 16510779624) (lf 16510779624))) (node (node (lf 118209782145171) (lf 1144013272338382900) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466539) (lf 7084360459103108497438) (lf 1466539) (lf 1466539)) (node (lf 14832803997) (lf 747682760361295894) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 6493929535256949604372) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 882786895388934164) (lf 286739)) (node (lf 3825410057) (lf 954868679756480547) (lf 3825410057) (lf 3825410057)) (node (lf 1564735) (lf 900806791993557022) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 16845684774) (lf 6510338129) (lf 6510338129))) (node (node (lf 40133315338247) (lf 3391835) (lf 108863462883376) (lf 40133315338247)) (node (lf 56628003266567) (lf 7379382255796850196496) (lf 56628003266567) (lf 56628003266567)) (node (lf 98531217821732469624815622) (lf 8265006135112823734324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 138000520904752) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365063) (lf 783705504496336912) (lf 1153030367264423972) (lf 87420906365063)) (node (lf 61026049810471) (lf 6715317487938654404632) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027382927) (lf 1144030862041055308) (lf 14027382927) (lf 14027382927)) (node (lf 7852679253) (lf 1099009161364930670) (lf 7852679253) (lf 7852679253))) (node (node (lf 86321931657363) (lf 900806791725080606) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 6641611578635998052380) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 16845488142) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304358887615) (lf 738667308461096972) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597587) (lf 3195187) (lf 134150485868566) (lf 1597587)) (node (lf 10478020865789331144716) (lf 954873085252239432) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819292319) (lf 7084360467899201519662) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 15838961772) (lf 843843) (lf 843843))) (node (node (lf 110510650499205) (lf 3178857) (lf 114362363281476) (lf 110510650499205)) (node (lf 15637815463) (lf 711647911062257680) (lf 15637815463) (lf 15637815463)) (node (lf 4899528713) (lf 117659824472116) (lf 4899528713) (lf 4899528713)) (node (lf 1621353597059760200) (lf 138001863180344) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 26939175854093) (lf 13087408144) (lf 1153029268558086192) (lf 26939175854093)) (node (lf 8781442908838841073806) (lf 783709903146827800) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750395977) (lf 1130485978969063432) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975162455) (lf 96766150443016) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7822122132367603810436) (lf 810743601377476654) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 855784546461073558) (lf 9371765730346996776988) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5839069209) (lf 1071941932995690510) (lf 5839069209) (lf 5839069209)) (node (lf 3227907) (lf 1153003977508569102) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 936831191234314262) (lf 13221568645)) (node (lf 105014031999119) (lf 139646433067043) (lf 105014031999119) (lf 105014031999119)) (node (lf 140750441922748) (lf 864786791067549742) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925283) (lf 882795697320525860) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3195253) (lf 135253889826896) (lf 11476787339)) (node (lf 1433771) (lf 8264952072126085890064) (lf 1433771) (lf 1433771)) (node (lf 128107132035271) (lf 1144014369366573110) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 1130533261996294212) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697059469) (lf 107212584878104) (lf 1153030369411907652) (lf 114908697059469)) (node (lf 12953460881) (lf 100065759117336) (lf 12953460881) (lf 12953460881)) (node (lf 16309215443) (lf 1130533257969762312) (lf 16309215443) (lf 16309215443)) (node (lf 16577650871) (lf 936823494652919816) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546404981246148614) (lf 900818892459933748) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516139) (lf 9371909845535072895004) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 137998641856532) (lf 1827027) (lf 1827027)) (node (lf 3490059) (lf 7305649321597894688782) (lf 3490059) (lf 3490059)))) (node (node (node (lf 4764917767) (lf 3408201) (lf 114360215797796) (lf 4764917767)) (node (lf 1315079680977813508) (lf 1144031966183538774) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 97926681115941660810297348) (lf 116559910174766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 137999849816102) (lf 16443580645) (lf 16443580645))) (node (node (lf 10537246853) (lf 3441021) (lf 8560036937906308562980) (lf 10537246853)) (node (lf 15906152589) (lf 900799095412162576) (lf 15906152589) (lf 15906152589)) (node (lf 1663115) (lf 116561118134336) (lf 1663115) (lf 1663115)) (node (lf 17114718439) (lf 1098987171132375110) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 85767007526940) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864357) (lf 116558433779736) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 85221546852364) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056435) (lf 1153002877862707212) (lf 2056435) (lf 2056435))) (node (node (lf 118209782145159) (lf 900819991971561526) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056363) (lf 8264952079822667284510) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 137998776074262) (lf 8523620447) (lf 8523620447)) (node (lf 3375389) (lf 107762072190996) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 7674728321559367811092) (lf 1138821)) (node (lf 10268885140) (lf 963875879145463872) (lf 10268885140) (lf 10268885140)) (node (lf 8523358271) (lf 954849988058906654) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564942032) (lf 1269816) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9740205138888510980100) (lf 3375457) (lf 134152230699056) (lf 9740205138888510980100)) (node (lf 10847144912192639614982) (lf 83572547584016) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503909063) (lf 7896107282434980642868) (lf 15503909063) (lf 15503909063)) (node (lf 16040927463) (lf 1130512369932877872) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671497359) (lf 819734301515366416) (lf 882796790993584166) (lf 10671497359)) (node (lf 91277957880799342247591950) (lf 85772107743256) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13624729743) (lf 17046683724) (lf 13624729743) (lf 13624729743)) (node (lf 7852433461) (lf 76974940848136) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108525670547) (lf 954849988058832926) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772698647) (lf 7822203199355556839452) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 1130494775464869902) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099733975230) (lf 8707601870102859120652) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 738672806019235862) (lf 1409359877)) (node (lf 103914386137229) (lf 13423370312) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325151) (lf 8264952088618760306734) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 16375513115) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10268844169) (lf 3342697) (lf 134153572876356) (lf 10268844169)) (node (lf 15637717129) (lf 9371657637358869921808) (lf 15637717129) (lf 15637717129)) (node (lf 44535120437257) (lf 139650057355316) (lf 44535120437257) (lf 44535120437257)) (node (lf 197919140266056) (lf 138002668585016) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 44533509398543) (lf 711652308504789016) (lf 1153055656837546032) (lf 44533509398543)) (node (lf 1450033) (lf 9371729699350954491928) (lf 1450033) (lf 1450033)) (node (lf 1513254010118275088) (lf 738675560167014408) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 13798732086116386390102) (lf 114358336749576) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7822230220957885309060) (lf 95662612267043) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107989974220062870) (lf 105563585773596) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510157849) (lf 1107970730014720014) (lf 6510157849) (lf 6510157849)) (node (lf 3318163) (lf 9529917454) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 8560172038198548529174) (lf 11074183301)) (node (lf 999903581552459926) (lf 14228414548) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 9371810776238875213870) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1044925283906158628) (lf 1876069) (lf 1876069))) (node (node (lf 15944059559947) (lf 3162487) (lf 135255500439656) (lf 15944059559947)) (node (lf 15772016811) (lf 7379517363785671557136) (lf 15772016811) (lf 15772016811)) (node (lf 114912455598217) (lf 123157516910646) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 1130537660042870852) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559497) (lf 10200834072) (lf 1153035866970128452) (lf 114910844559497)) (node (lf 12282405043) (lf 7822284261949826400280) (lf 12282405043) (lf 12282405043)) (node (lf 7852433491) (lf 1130537656016338952) (lf 7852433491) (lf 7852433491)) (node (lf 9372058511608756486326) (lf 7674728314962298044424) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 87421443301511) (lf 954862082686738484) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548467) (lf 6641611579735509680158) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 936833944576983060) (lf 1728715) (lf 1728715)) (node (lf 3260687) (lf 1153018271159943182) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 135250937036836) (lf 10134560903)) (node (lf 10773348927598900822020) (lf 15033983072) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907571875973) (lf 9371909855430677545006) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676933) (lf 1130512369261789222) (lf 15906676933) (lf 15906676933))) (node (node (lf 25839664226315) (lf 3359103) (lf 1153018272636338212) (lf 25839664226315)) (node (lf 1062946280492531852) (lf 9371846788543219826704) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 59928551710733) (lf 123158187999296) (lf 59928551710733) (lf 59928551710733)) (node (lf 1144045712696983726) (lf 1044949473161969744) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7748434236364146507923) (lf 10940022812) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 123155503644696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 1130512367516958732) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 25502318652) (lf 90169349013516) (lf 25502318652) (lf 25502318652))) (node (node (lf 7896026202252887867526) (lf 954863187500105782) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575925) (lf 819741998700740638) (lf 4362575925) (lf 4362575925)) (node (lf 8523603999) (lf 1130512368188047382) (lf 8523603999) (lf 8523603999)) (node (lf 3490077) (lf 130851816718356) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3473695) (lf 738671706507608084) (lf 155653)) (node (lf 1677910037) (lf 12215148598) (lf 1677910037) (lf 1677910037)) (node (lf 499741) (lf 7379562407478526738462) (lf 499741) (lf 499741)) (node (lf 1827031) (lf 1130533258909286422) (lf 1827031) (lf 1827031))) (node (node (lf 13355835527) (lf 3408215) (lf 108862791794726) (lf 13355835527)) (node (lf 15369412773) (lf 17047249022) (lf 15369412773) (lf 15369412773)) (node (lf 8412670170696942895236) (lf 7896026217641687826484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1130533259983028262) (lf 1892455) (lf 1892455))) (node (node (lf 9961376916589078724614) (lf 3539327) (lf 1107975676205924388) (lf 9961376916589078724614)) (node (lf 26941189349415) (lf 9371900831738748370960) (lf 26941189349415) (lf 26941189349415)) (node (lf 12248998395249496195084) (lf 8265096218100487585864) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16443662547) (lf 1130537660848177232) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190542357) (lf 783713201077731358) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322458773) (lf 6715326497336932417564) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839151127) (lf 1107970729880502284) (lf 5839151127) (lf 5839151127)) (node (lf 1720444884563640382) (lf 114358605185036) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1204359) (lf 3309867) (lf 90170020102166) (lf 1204359)) (node (lf 253979) (lf 12885450816) (lf 253979) (lf 253979)) (node (lf 8523341871) (lf 9371900839435329765406) (lf 8523341871) (lf 8523341871)) (node (lf 140752589652176) (lf 13288128539) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9731907719) (lf 3539297) (lf 13959299128) (lf 9731907719)) (node (lf 100617059360903) (lf 85771570872336) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899528773) (lf 1008905279020564532) (lf 4899528773) (lf 4899528773)) (node (lf 16040911047) (lf 1130533260654116912) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911367) (lf 107212048007184) (lf 1153029267886997542) (lf 96217938911367)) (node (lf 131403519221927) (lf 711652309108768792) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978771065159878) (lf 9371954913417183887446) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16443547829) (lf 82472499068936) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516071190661) (lf 10940039198) (lf 99516071190661) (lf 99516071190661)) (node (lf 93694038668630720082395158) (lf 7379508363183486566428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553853078) (lf 1130511268139532302) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304358772929) (lf 1153012773467504652) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4630618117) (lf 3277113) (lf 9076536757075279380502) (lf 4630618117)) (node (lf 990895282651873420) (lf 116561319460940) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187619047702584) (lf 819750794793762862) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 2097307) (lf 1876131) (lf 1876131))) (node (node (lf 1138699) (lf 3211631) (lf 134153707094086) (lf 1138699)) (node (lf 127554490237064) (lf 7822203192758487072784) (lf 127554490237064) (lf 127554490237064)) (node (lf 5436416009) (lf 105565330604086) (lf 5436416009) (lf 5436416009)) (node (lf 1908965) (lf 138005219033144) (lf 1908965) (lf 1908965))) (node (node (lf 10035244958226898321416) (lf 864774695634100248) (lf 140750642249784) (lf 10035244958226898321416)) (node (lf 11879702673) (lf 8264952076524132401176) (lf 11879702673) (lf 11879702673)) (node (lf 123159329702032) (lf 882790748243132424) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577880279) (lf 135249057988616) (lf 16577880279) (lf 16577880279))) (node (node (lf 47832447000599) (lf 1008901984982138926) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953542169) (lf 109961632350236) (lf 35737953542169) (lf 35737953542169)) (node (lf 778267) (lf 16845537300) (lf 778267) (lf 778267)) (node (lf 3547567) (lf 130851414065166) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 1153035863883120662) (lf 1543577607)) (node (lf 352291) (lf 1144030866671910996) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 9371846805035894243374) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1130537657895387172) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887797105876965343236) (lf 3342711) (lf 17181818990) (lf 9887797105876965343236)) (node (lf 11879620749) (lf 9371765723749927010320) (lf 11879620749) (lf 11879620749)) (node (lf 1044945627757707400) (lf 8265042170506912530496) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 936857584546742342) (lf 1957999) (lf 1957999))) (node (node (lf 936845489248239752) (lf 1143997876692082712) (lf 9003056057440805912656) (lf 936845489248239752)) (node (lf 16308920467) (lf 8265042148516679974936) (lf 16308920467) (lf 16308920467)) (node (lf 12544308434414017740820) (lf 1130484879725854732) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140753999134952) (lf 8560226073697495678984) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 118209782161559) (lf 12080930868) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564843) (lf 95668115193886) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 16845553686) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293461) (lf 1153055654555844622) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548871) (lf 3195173) (lf 9002758786880050085908) (lf 548871)) (node (lf 31337759285257) (lf 1144021519950659638) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548469) (lf 8265006123018195828766) (lf 1548469) (lf 1548469)) (node (lf 1826975) (lf 11007123492) (lf 1826975) (lf 1826975))) (node (node (lf 7305658333200028598407) (lf 3277145) (lf 17181229094) (lf 7305658333200028598407)) (node (lf 1368103) (lf 6641512492847125954576) (lf 1368103) (lf 1368103)) (node (lf 12027736550504451858498) (lf 7379562419573154644020) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274535) (lf 1130537658029604902) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365067) (lf 878285499884830736) (lf 1153029267752779812) (lf 87420906365067)) (node (lf 61026184060967) (lf 139647641436176) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027415695) (lf 123158724870216) (lf 14027415695) (lf 14027415695)) (node (lf 16309182643) (lf 1130537662458789992) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190509573) (lf 864780749256523806) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098977826827436180) (lf 8264852999531353325596) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65426781003799) (lf 698140415144149006) (lf 65426781003799) (lf 65426781003799)) (node (lf 141304358953199) (lf 135249326424076) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1335435) (lf 3178801) (lf 108861718052886) (lf 1335435)) (node (lf 1269907) (lf 109956263641155) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 9371954882630858309662) (lf 12953575583) (lf 12953575583)) (node (lf 827459) (lf 16846028880) (lf 827459) (lf 827459))) (node (node (lf 13490004103) (lf 3260771) (lf 16509747256) (lf 13490004103)) (node (lf 11208532105) (lf 6715326490739862650896) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874311) (lf 8265096207105371308084) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 1107982275759226928) (lf 15503777959) (lf 15503777959))) (node (node (lf 6420178585566483398790) (lf 9663963152) (lf 1153055656166457382) (lf 6420178585566483398790)) (node (lf 131404458745999) (lf 6641611576436974796824) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071978771065127054) (lf 1130480481410842632) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 69826975260759) (lf 1153003977105915912) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 117108525670533) (lf 1144001175226966046) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968418967) (lf 7084369465202851627036) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839167513) (lf 1044920335231418382) (lf 5839167513) (lf 5839167513)) (node (lf 3187075) (lf 1153055654421626892) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 792716001547780118) (lf 9463472261)) (node (lf 10551960965571011592206) (lf 1335372) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197744817) (lf 100067235512366) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892515) (lf 792723704772952100) (lf 1892515) (lf 1892515))) (node (node (lf 80396297311661228071944203) (lf 3342703) (lf 129756331606096) (lf 80396297311661228071944203)) (node (lf 3154468875) (lf 7084360451406527102992) (lf 3154468875) (lf 3154468875)) (node (lf 114912455614661) (lf 954863182198439990) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742763) (lf 1130517868833275972) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605734408) (lf 900803493190197272) (lf 140753058463800) (lf 10035389090457605734408)) (node (lf 1581233) (lf 819738700165857304) (lf 1581233) (lf 1581233)) (node (lf 14430150867) (lf 936833943771676680) (lf 14430150867) (lf 14430150867)) (node (lf 17114783927) (lf 7305658325498614562824) (lf 17114783927) (lf 17114783927))) (node (node (lf 47830836371463) (lf 819754099167117364) (lf 47830836371463) (lf 47830836371463)) (node (lf 499763) (lf 116558702215196) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 1130494775867523092) (lf 1810635) (lf 1810635)) (node (lf 3260681) (lf 6125057700878335901710) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617368583) (lf 3260743) (lf 11006312484) (lf 2617368583)) (node (lf 1400995) (lf 14362894422) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 11677564974) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 140754334023716) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321394720901) (lf 3375485) (lf 747687701855387684) (lf 86321394720901)) (node (lf 15906250893) (lf 8265006115321614434320) (lf 15906250893) (lf 15906250893)) (node (lf 5167996939) (lf 1008911876090331200) (lf 5167996939) (lf 5167996939)) (node (lf 17114718443) (lf 1130533262130511942) (lf 17114718443) (lf 17114718443))) (node (node (lf 5570224147) (lf 878307490923020316) (lf 5570224147) (lf 5570224147)) (node (lf 64325255864371) (lf 1008889885857775640) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206597) (lf 747682759690207244) (lf 134705007206597) (lf 134705007206597)) (node (lf 17181884648) (lf 1152999579327774732) (lf 17181884648) (lf 17181884648))) (node (node (lf 100615985488007) (lf 1144013269854871604) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466523) (lf 7379508364282998194206) (lf 1466523) (lf 1466523)) (node (lf 123160135106716) (lf 1130494776001740822) (lf 123160135106716) (lf 123160135106716)) (node (lf 3326231) (lf 90169885884436) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3326245) (lf 936830091722686484) (lf 548883)) (node (lf 10330428896601853558792) (lf 954868685058244672) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592311) (lf 7822320294045380313118) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818512) (lf 11812429872) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 40133852274697) (lf 3490139) (lf 114361021104176) (lf 40133852274697)) (node (lf 10846928735012479320070) (lf 684626313297985552) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430052551) (lf 105565196386356) (lf 14430052551) (lf 14430052551)) (node (lf 7986798663) (lf 882802294390292528) (lf 7986798663) (lf 7986798663))) (node (node (lf 96216999387271) (lf 810737552788455440) (lf 8781695104366632828964) (lf 96216999387271)) (node (lf 61026049810447) (lf 7084252369413516525592) (lf 61026049810447) (lf 61026049810447)) (node (lf 14966988943) (lf 14362001484) (lf 14966988943) (lf 14966988943)) (node (lf 7852679221) (lf 1130537662861443182) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516071190675) (lf 86866519416862) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772796967) (lf 6715398554930970476572) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 738675560569667598) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310388927) (lf 7231862344203410636812) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 7158066364012550996100) (lf 3326259) (lf 135249997512726) (lf 7158066364012550996100)) (node (lf 1279038238836817932) (lf 963880284506996808) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17114325175) (lf 7379508373079091216430) (lf 17114325175) (lf 17114325175)) (node (lf 876611) (lf 16846258284) (lf 876611) (lf 876611))) (node (node (lf 10268778629) (lf 3211625) (lf 127556503011396) (lf 10268778629)) (node (lf 15637733513) (lf 7822131135164449013776) (lf 15637733513) (lf 15637733513)) (node (lf 57729259986953) (lf 9371909858729212428340) (lf 57729259986953) (lf 57729259986953)) (node (lf 197919140266084) (lf 108862053597240) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 44531361898509) (lf 1144003925214478352) (lf 9002947953457562779696) (lf 44531361898509)) (node (lf 8781505959783715651726) (lf 7822203197156533583896) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388905489) (lf 9127026696) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826975162423) (lf 9127264264) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 7822230220957885309074) (lf 819750800632234030) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107989974220161190) (lf 7379562406379015110684) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510256201) (lf 1130534357884059662) (lf 6510256201) (lf 6510256201)) (node (lf 3260675) (lf 90169483231246) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 1044917583901818902) (lf 10000375941)) (node (lf 122606218043535) (lf 139646433067075) (lf 122606218043535) (lf 122606218043535)) (node (lf 1153027620231151792) (lf 7822284274044454305838) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990851) (lf 1130511269615927332) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3228021) (lf 17181573200) (lf 13624270987)) (node (lf 1400971) (lf 98965710602256) (lf 1400971) (lf 1400971)) (node (lf 114912455614601) (lf 116560447045686) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 1071964473856475204) (lf 16040943819) (lf 16040943819))) (node (node (lf 97316511015049) (lf 954852741401444376) (lf 8560226106682844512324) (lf 97316511015049)) (node (lf 1466419) (lf 9371765728147973521432) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1071941932593037320) (lf 14430134419) (lf 14430134419)) (node (lf 140204310421687) (lf 1107960283043135496) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 87421443301523) (lf 900818886352986164) (lf 87421443301523) (lf 87421443301523)) (node (lf 417835) (lf 123155772080156) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 882790749048438804) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 1153011674090078222) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3162443) (lf 127554355527716) (lf 4765048839)) (node (lf 1315106070263537698) (lf 15033172003) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 97926681115943859833552900) (lf 9371900848231422787630) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 882796796832153638) (lf 15638241477) (lf 15638241477))) (node (node (lf 702640716170477700) (lf 3473789) (lf 9002758795676143108132) (lf 702640716170477700)) (node (lf 15906349197) (lf 7822320286348798918672) (lf 15906349197) (lf 15906349197)) (node (lf 15772246155) (lf 9371900858127027437632) (lf 15772246155) (lf 15772246155)) (node (lf 140203773452463) (lf 1130537660177088582) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013723795) (lf 954852741669879836) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 9371900836136794882072) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364932) (lf 137998104985612) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056427) (lf 82472767504396) (lf 2056427) (lf 2056427))) (node (node (lf 6715326495144419672198) (lf 900819985864613942) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056347) (lf 98966650126366) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 882790749182656534) (lf 6510338079) (lf 6510338079)) (node (lf 3391773) (lf 108861583835156) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 8560172037099036901396) (lf 1204357)) (node (lf 84122707067016) (lf 963877535526600768) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228309039) (lf 963857187447865374) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095056) (lf 2056248) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9740205143286557491204) (lf 3408225) (lf 135251742343216) (lf 9740205143286557491204)) (node (lf 12282355879) (lf 9371630615761105649680) (lf 12282355879) (lf 12282355879)) (node (lf 14430036103) (lf 8265042163909842763828) (lf 14430036103) (lf 14430036103)) (node (lf 16577798375) (lf 936845489918836784) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745239183) (lf 864780748316999696) (lf 140748628885542) (lf 11745239183)) (node (lf 91277957943850287122169870) (lf 9371648634557661675544) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040681615) (lf 117661971955796) (lf 16040681615) (lf 16040681615)) (node (lf 13724904574675183108148) (lf 1152998479547695112) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136283283) (lf 963857187447529502) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508519) (lf 8264925057125391384604) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951430) (lf 792718756098211854) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445881521099197104318) (lf 8781388846397831544844) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 7231862349700968775702) (lf 2483101701)) (node (lf 121506572181645) (lf 1144024264971190339) (lf 121506572181645) (lf 121506572181645)) (node (lf 9371810785588483047582) (lf 98967723868206) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892581) (lf 16846323828) (lf 1892581) (lf 1892581))) (node (node (lf 110511187435657) (lf 3178861) (lf 135253084520516) (lf 110511187435657)) (node (lf 15637815433) (lf 6715398548333900709904) (lf 15637815433) (lf 15637815433)) (node (lf 7047028805) (lf 7379562420672666271798) (lf 7047028805) (lf 7047028805)) (node (lf 197919140249672) (lf 138004279394360) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 26939175837705) (lf 783709901133471768) (lf 891820483057057848) (lf 26939175837705)) (node (lf 35737416622097) (lf 6715425574329711493144) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101206729) (lf 1130493675550572552) (lf 15101206729) (lf 15101206729)) (node (lf 13798732086116386258998) (lf 127552476479496) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1237015) (lf 95662612439086) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9371810766343270563868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549291054145634328) (lf 1130538755930636302) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3326211) (lf 107761669537806) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 1153029266813255702) (lf 13221666949)) (node (lf 999903581552459918) (lf 14227767363) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 581699) (lf 900815588086579246) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1130531060825522212) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143932939) (lf 3211639) (lf 17181769832) (lf 42333143932939)) (node (lf 15771984011) (lf 819734302119346192) (lf 15771984011) (lf 15771984011)) (node (lf 128106595131529) (lf 9371954895824997842998) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742797) (lf 1107993270875504708) (lf 7315742797) (lf 7315742797))) (node (node (lf 792713258540826760) (lf 10939990040) (lf 9076843027138708570180) (lf 792713258540826760)) (node (lf 12148170899) (lf 8265006119719660945432) (lf 12148170899) (lf 12148170899)) (node (lf 7852433477) (lf 1130538755527983112) (lf 7852433477) (lf 7852433477)) (node (lf 17249001717) (lf 8560172030501967134728) (lf 17249001717) (lf 17249001717))) (node (node (lf 100615985504407) (lf 963869287243235380) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548459) (lf 6715398556030482104350) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 1071941933398343700) (lf 2056403) (lf 2056403)) (node (lf 3408145) (lf 936826793187803150) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 17181212708) (lf 11208302727)) (node (lf 1482917) (lf 1144037461594194016) (lf 1482917) (lf 1482917)) (node (lf 125908377182341) (lf 123156980039726) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676901) (lf 936839992360697894) (lf 15906676901) (lf 15906676901))) (node (node (lf 17043571204103) (lf 3383707) (lf 882795691481956388) (lf 17043571204103)) (node (lf 1062952877965000844) (lf 954842291477512208) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 59928820162629) (lf 9371954901322555981888) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986913395) (lf 1130531063778312272) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 10469531676) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 9371954879332323426328) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 936833944040112140) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 25502253116) (lf 91268860657676) (lf 25502253116) (lf 25502253116))) (node (node (lf 7896026205551489900678) (lf 954863182198366262) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575901) (lf 7822239229252087496734) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 936833944711200790) (lf 15101321431) (lf 15101321431)) (node (lf 3522845) (lf 134150351650836) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 548869) (lf 3490079) (lf 7231862348601457147924) (lf 548869)) (node (lf 31337759301641) (lf 12214362166) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559221) (lf 864777994974527518) (lf 12953559221) (lf 12953559221)) (node (lf 17114587351) (lf 1130534358420930582) (lf 17114587351) (lf 17114587351))) (node (node (lf 11208417415) (lf 3490135) (lf 114360350015526) (lf 11208417415)) (node (lf 12148056197) (lf 5756068777307456864272) (lf 12148056197) (lf 12148056197)) (node (lf 1026937276495052932) (lf 8264961099116549947444) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449944167) (lf 1071947981182058534) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961448974183116652550) (lf 684626310546522128) (lf 140748494667812) (lf 9961448974183116652550)) (node (lf 26941189349391) (lf 117657408552976) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124497688531337228) (lf 116561655005256) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16443662515) (lf 1130538760359821392) (lf 16443662515) (lf 16443662515))) (node (node (lf 29138736029701) (lf 810737553727979550) (lf 29138736029701) (lf 29138736029701)) (node (lf 846776247694688404) (lf 7084261378811794538524) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7986667591) (lf 1130538755796418572) (lf 7986667591) (lf 7986667591)) (node (lf 1720444884563509310) (lf 127552744914956) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1335431) (lf 3359023) (lf 96767089967126) (lf 1335431)) (node (lf 221195) (lf 1144019869408149568) (lf 221195) (lf 221195)) (node (lf 8523341855) (lf 117658348077086) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 13288824902) (lf 843877) (lf 843877))) (node (node (lf 110510650499207) (lf 3162467) (lf 15570108472) (lf 110510650499207)) (node (lf 127005875364007) (lf 9371648630159615164432) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 12080218164) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1071953478740197424) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671480967) (lf 954842291477438480) (lf 1153030367398641702) (lf 10671480967)) (node (lf 131404458762415) (lf 7822131139562495524888) (lf 131404458762415) (lf 131404458762415)) (node (lf 999913480043151502) (lf 139652339056726) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16443416757) (lf 6124994647185017716744) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108257235077) (lf 10603749406) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 8264952078723155656732) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 891797947900542990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248821441) (lf 1153018271025725452) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 1153011674626949142) (lf 2483200005)) (node (lf 8117414155484147122316) (lf 117653516156995) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702576) (lf 7822239238048180518958) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 2097403) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3244399) (lf 135253218738246) (lf 1006739467)) (node (lf 127555161342088) (lf 7895990169053459496976) (lf 127555161342088) (lf 127555161342088)) (node (lf 57729796874249) (lf 9371810780636921724982) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908937) (lf 891820488761327684) (lf 1908937) (lf 1908937))) (node (node (lf 10035389073414974177288) (lf 864780748853870616) (lf 1044943972181000248) (lf 10035389073414974177288)) (node (lf 12953460911) (lf 98966247473176) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 1130511267736879112) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 17180983304) (lf 16577880247) (lf 16577880247))) (node (node (lf 30238650327059) (lf 11678277678) (lf 30238650327059) (lf 30238650327059)) (node (lf 1405154423445291032) (lf 10469605404) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1558297153620230170) (lf 738675560972320788) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3358983) (lf 134149948997646) (lf 3358983) (lf 3358983)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 1153055655092715542) (lf 2617319431)) (node (lf 417827) (lf 14362001443) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 954858784151928878) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1107975678689460260) (lf 7315693637) (lf 7315693637))) (node (node (lf 86321394720907) (lf 3449251) (lf 135256305746036) (lf 86321394720907)) (node (lf 15906250917) (lf 7379562399781945344016) (lf 15906250917) (lf 15906250917)) (node (lf 1044949476249747592) (lf 109964048269376) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826438324271) (lf 1130517868967493702) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1204243) (lf 1144021517937393688) (lf 9003083079038570184784) (lf 1204243)) (node (lf 8929043885775664726162) (lf 109961363914776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470319301) (lf 698140415009931276) (lf 134704470319301) (lf 134704470319301)) (node (lf 140753999134952) (lf 1153035862943596552) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 100615985488019) (lf 12080144436) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564827) (lf 9371729702649489375262) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 738675561106538518) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 82473304375316) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 1153012774004375572) (lf 155659)) (node (lf 1677893641) (lf 900825483422752832) (lf 1677893641) (lf 1677893641)) (node (lf 12685058205) (lf 105563719991326) (lf 12685058205) (lf 12685058205)) (node (lf 17114587295) (lf 16845668388) (lf 17114587295) (lf 17114587295))) (node (node (lf 1122313) (lf 3293529) (lf 11811618864) (lf 1122313)) (node (lf 30239724199943) (lf 6715299469142098378768) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027664485213765386246) (lf 864790089602433076) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986864231) (lf 1107976778201088038) (lf 7986864231) (lf 7986864231))) (node (node (lf 96216999387275) (lf 734172510832263184) (lf 8560181053094384680996) (lf 96216999387275)) (node (lf 61026184060943) (lf 5829873772398985314328) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966988999) (lf 139651399532616) (lf 14966988999) (lf 14966988999)) (node (lf 9224480056519836713138) (lf 1130538761970434152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801187861) (lf 864777994370547742) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 86871887822876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 1130485979371716622) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304358953183) (lf 17181016076) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1597579) (lf 3211569) (lf 114359276273686) (lf 1597579)) (node (lf 1269899) (lf 109964249628744) (lf 1269899) (lf 1269899)) (node (lf 17114341567) (lf 139648580960286) (lf 17114341567) (lf 17114341567)) (node (lf 827427) (lf 15570526312) (lf 827427) (lf 827427))) (node (node (lf 84122371432581) (lf 3309923) (lf 2097208) (lf 84122371432581)) (node (lf 15637733541) (lf 7084261372214724771856) (lf 15637733541) (lf 15637733541)) (node (lf 44535120453641) (lf 116560312827956) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 1130538758212337712) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187857) (lf 10939924496) (lf 140749299974192) (lf 1187857)) (node (lf 7010555477762724118670) (lf 6715398552731947221016) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978770662473870) (lf 1130481580922486792) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826975260727) (lf 90169080578056) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 117110136348821) (lf 1144021518340046878) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642742935) (lf 8264961085922410414108) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510272585) (lf 1130531059349127182) (lf 6510272585) (lf 6510272585)) (node (lf 3195139) (lf 81373390077966) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 1153018271696814102) (lf 10000343173)) (node (lf 10551960982613777399830) (lf 622659) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115624304816) (lf 9371765740242601426990) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990891) (lf 90170355810340) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3482023) (lf 130855843250256) (lf 9597722763)) (node (lf 7181033515) (lf 7379508356586416799760) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147973) (lf 1008906378532192310) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 1044942876092203076) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 900827138058944536) (lf 7674737355146901635140) (lf 79724190736521)) (node (lf 1450129) (lf 7822239225953552613400) (lf 1450129) (lf 1450129)) (node (lf 16309199059) (lf 1130517864806744072) (lf 16309199059) (lf 16309199059)) (node (lf 16577781975) (lf 1153012773199069192) (lf 16577781975) (lf 16577781975))) (node (node (lf 47832447049751) (lf 864790095440904244) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 8265105201110486532124) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 1130500273425743892) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 738668407972724750) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 107763145932836) (lf 4764852231)) (node (lf 1466531) (lf 1144031964036055126) (lf 1466531) (lf 1466531)) (node (lf 97926681115943860034904130) (lf 1144009971320061998) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6778560549) (lf 792724804284579878) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731940485) (lf 3391869) (lf 7231871364596804927524) (lf 9731940485)) (node (lf 12684927117) (lf 105562780467216) (lf 12684927117) (lf 12684927117)) (node (lf 12175328511995280900106) (lf 12885524544) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 140203773485231) (lf 1071965573368102982) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 900805692213452828) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 10201169944) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330671253) (lf 1130494775330652172) (lf 121510330671253) (lf 121510330671253)) (node (lf 17181868264) (lf 81373255860236) (lf 17181868264) (lf 17181868264))) (node (node (lf 118208171532423) (lf 864791194952532022) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056371) (lf 810734799445983262) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 792718756635082774) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 91269397528596) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 1044916484390191124) (lf 77978150488493595035746308)) (node (lf 84122774184073) (lf 954868679756505152) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592303) (lf 109961766567966) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490641) (lf 16845766704) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9739988966106397196292) (lf 3539291) (lf 127555160834096) (lf 9739988966106397196292)) (node (lf 10847144912193109418018) (lf 7822104113566684741648) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13490512007) (lf 9371810779537410097204) (lf 13490512007) (lf 13490512007)) (node (lf 7986798631) (lf 1130511270421233712) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731956871) (lf 810727102260609040) (lf 9076843009546522525732) (lf 9731956871)) (node (lf 61026049777679) (lf 7379400274593406222360) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040730767) (lf 15033172044) (lf 16040730767) (lf 16040730767)) (node (lf 7852564565) (lf 1130538762373087342) (lf 7852564565) (lf 7852564565))) (node (node (lf 117108257235091) (lf 107212987531294) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796951) (lf 7084333436405832597532) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164759) (lf 1130493675953225742) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445881521099734106334) (lf 7305649320498383061004) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1089541) (lf 3391797) (lf 17181098006) (lf 1089541)) (node (lf 1279055281468424212) (lf 13423108168) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12819226783) (lf 810743595539005486) (lf 12819226783) (lf 12819226783)) (node (lf 942147) (lf 15973179502) (lf 942147) (lf 942147))) (node (node (lf 110511187370117) (lf 3260777) (lf 129755526299716) (lf 110511187370117)) (node (lf 11879620745) (lf 8264852992934283558928) (lf 11879620745) (lf 11879620745)) (node (lf 5436416069) (lf 123157382692916) (lf 5436416069) (lf 5436416069)) (node (lf 1621353597059760200) (lf 138001997414456) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 26939175854089) (lf 1143993478645571600) (lf 1153035865627951152) (lf 26939175854089)) (node (lf 8781505959783715618958) (lf 8264925054926368129048) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395921) (lf 10402988040) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826975031351) (lf 107761266884616) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7822230218758660702340) (lf 900815593925050414) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220161174) (lf 7822284264148849655836) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510256153) (lf 1098963530759962638) (lf 6510256153) (lf 6510256153)) (node (lf 3285391) (lf 91268994875406) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 140747555143702) (lf 11074117765)) (node (lf 855771350710796430) (lf 139651063988300) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140750441922736) (lf 8265006131814288850990) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990819) (lf 891802896575283236) (lf 1990819) (lf 1990819))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 130857453863016) (lf 7453250302387237781643)) (node (lf 1925291) (lf 9371756716550672252944) (lf 1925291) (lf 1925291)) (node (lf 128106595147913) (lf 9371900852629469298742) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 1130534361507938372) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697059465) (lf 954846689523949592) (lf 9002947964452679057476) (lf 114908697059465)) (node (lf 3691421747) (lf 7379562404179991855128) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 1130534357481406472) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310323383) (lf 140746615619592) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100615582834835) (lf 98961147322420) (lf 100615582834835) (lf 100615582834835)) (node (lf 11584834534455200006170) (lf 9371954881531346681884) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056415) (lf 891797948303196180) (lf 2056415) (lf 2056415)) (node (lf 3162383) (lf 7674593210272011567118) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79187223900077411688054791) (lf 3293515) (lf 130852890460196) (lf 79187223900077411688054791)) (node (lf 1315106069256880132) (lf 15033720928) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 125908377215173) (lf 8265105211006091182126) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 1130511269750145062) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3506557) (lf 9076545771971115532324) (lf 1171471)) (node (lf 846773498378748044) (lf 7896107262643771342864) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 59928820162635) (lf 8265105220901695832128) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911023) (lf 1130538759688732742) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 1008892084880957468) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 117657945423896) (lf 64324987297813) (lf 64324987297813)) (node (lf 990909030104334484) (lf 882790748511567884) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 25502318700) (lf 6051207673089068548108) (lf 25502318700) (lf 25502318700))) (node (node (lf 7895918115861830975622) (lf 900827140072210486) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227824150015983770) (lf 9371756724247253647390) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 1130511268676403222) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 114359142055956) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 9076680871163843870740) (lf 1335429)) (node (lf 10268885128) (lf 1008911880586788928) (lf 10268885128) (lf 10268885128)) (node (lf 4228309023) (lf 10603823134) (lf 4228309023) (lf 4228309023)) (node (lf 140752589668572) (lf 13153894427) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9740205143287027277830) (lf 3473761) (lf 17181311024) (lf 9740205143287027277830)) (node (lf 11745419399) (lf 6641530507245635469328) (lf 11745419399) (lf 11745419399)) (node (lf 8486466154191170060422) (lf 109963242962996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 1130517867491098672) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 864770297789153296) (lf 7305793449980110340134) (lf 96217938911371)) (node (lf 91277957943850287122137102) (lf 6420178589958019465240) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040845511) (lf 123159530176596) (lf 16040845511) (lf 16040845511)) (node (lf 16443662549) (lf 78074452492296) (lf 16443662549) (lf 16443662549))) (node (node (lf 86321931657349) (lf 963859941058854942) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508503) (lf 95667980976156) (lf 65424767508503) (lf 65424767508503)) (node (lf 999917328870719638) (lf 85221681070094) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9408965512754617893054) (lf 9002749775282748817420) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 7305649325995941199894) (lf 4630585349)) (node (lf 846763051944411276) (lf 1144024269602144328) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 9371756733043346669614) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 16510050422) (lf 1925349) (lf 1925349))) (node (node (lf 13490069641) (lf 3244397) (lf 17181474884) (lf 13490069641)) (node (lf 96768164659336) (lf 7084333429808762830864) (lf 96768164659336) (lf 96768164659336)) (node (lf 4899512329) (lf 864791189114060854) (lf 4899512329) (lf 4899512329)) (node (lf 15638257865) (lf 138004547862584) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361882121) (lf 810737553325326360) (lf 936856480001851448) (lf 44531361882121)) (node (lf 167129056133136) (lf 7084360455804573614104) (lf 167129056133136) (lf 167129056133136)) (node (lf 14027399313) (lf 747682759421771784) (lf 14027399313) (lf 14027399313)) (node (lf 13798700558169410289718) (lf 129751499767816) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 17044108140563) (lf 954858789453594670) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953558581) (lf 900805692481929244) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549285556453179416) (lf 140747018035214) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3350935) (lf 108861181181966) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 1153030366324899862) (lf 13221798021)) (node (lf 8191210140077751713934) (lf 14228676692) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 614467) (lf 7822320302841473335342) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1071946881670430756) (lf 7852597349) (lf 7852597349))) (node (node (lf 15944059559941) (lf 3252619) (lf 135255768875116) (lf 15944059559941)) (node (lf 11879669925) (lf 7822239221555506102288) (lf 11879669925) (lf 11879669925)) (node (lf 128107132035209) (lf 139650191573046) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315693645) (lf 1130538759554515012) (lf 7315693645) (lf 7315693645))) (node (node (lf 936828446616682632) (lf 10201096216) (lf 1153055658179723332) (lf 936828446616682632)) (node (lf 16308936883) (lf 105563317338136) (lf 16308936883) (lf 16308936883)) (node (lf 5704818709) (lf 140754333794312) (lf 5704818709) (lf 5704818709)) (node (lf 16577896681) (lf 1153029265873731592) (lf 16577896681) (lf 16577896681))) (node (node (lf 118208171548823) (lf 963869282075697204) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548443) (lf 7379481342685233922078) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 1130534358286712852) (lf 1728667) (lf 1728667)) (node (lf 3457297) (lf 1153029266276384782) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355786375) (lf 3178833) (lf 96768163708966) (lf 13355786375)) (node (lf 1351813) (lf 17046683683) (lf 1351813) (lf 1351813)) (node (lf 1026937276696404162) (lf 9371954891426951331886) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547845) (lf 1130517866820010022) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603766799) (lf 3408255) (lf 891802890870915108) (lf 25840603766799)) (node (lf 1062952877562298508) (lf 9664299024) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 44535388872717) (lf 139650862661696) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852679251) (lf 1130533262801600592) (lf 7852679251) (lf 7852679251))) (node (node (lf 29138736029715) (lf 13087506460) (lf 29138736029715) (lf 29138736029715)) (node (lf 134702322573461) (lf 139648178307096) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653250196) (lf 1044920335097200652) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 208914994790460) (lf 96766418878476) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 7896026205551422750854) (lf 963870386754863158) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 532541) (lf 8264961087021922041886) (lf 532541) (lf 532541)) (node (lf 1843423) (lf 1130517865746268182) (lf 1843423) (lf 1843423)) (node (lf 3359007) (lf 135249863294996) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p40327 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bea94fc6030c394a7606780f4a53708bc11480f48a9f153c38748d391d6234a94cc26d05aa00d294bc78d0df549c60349270a52b0e7414d52938f921eb63d6886709214a460138658a51f1a64248c45d09214a3619387930df54a2e22e807509254a2640888d79196235a943c35b07ed4a161ef83f105ed4a0e13586a70cb14a0614d927fa3261f2293ec07901a549ee04d880d901a49e647587ca9063237c41852778d6e0a6493ad193116549ce474882c9f1705047c5527188ba1244937c09b24db219c47487c8a4d70b4c1974de19d860dc46f0488391e6239c44152698cb21dcc38485e484f70984021866304f5499e1eb885111fa211a221c417088549961fe844488e3116c23852638d12498622e848ca4bf202c92ec8e910cd496e1308276a4b30b04164829f01851c163b98704a4af116c33084b908e149562ff861c8e0b1c142f2525386e2198c0238278a4a3198425e86b8a49f0f1c40b88e91081034e16980d302594936926814102663f02926cf6b02763e1291ac16f036548ce0ef860904bd48be307843b0f3946662199198a42b089420f81c1049d47ce20b92409f870ffc2f888158c2a111c3f8c8a11146216212dc22b04b508de300823688b30b4c1a18334846f1dc43d2842f0f3906ee1118561046d06d60da801d0375115e22c83d908ad1f9602e84808f6f15543d8c5130b3d1ebe00b87b10f5d1e7e30a8789079323ec44d43238686472a190c8e70fe1024e21c9238812319d423f400b80ca019c0348063012604f40488fbf205a424c842832306421a1400543af8cc609da005c2b32186002c00082ab24690c8603082b3218609ac005800105520aac1d89071218e198c3448814812304fc0328063012240bc2898fb0812304fc034806301220c847e091f7219d0c8604880630a2614447e24091827a04fc0498067001600040489095210e0acc86582ab0d0e48cc839409180ce018c917809124620acc2898fc2812348bc8f980910126019c031832124621a1c35886e508ca018435691ef07620ebc2898d931b223eec7e487e5093e142428785810b2a0f242f24321a45e47cc048809300ce018c91883231b22364c19086ad0d0e1ac4372846500c23eec3f2849f0a12143c2c0859b0b2a17947e483c98f3e1edc1e4843f0eda18643d447e5899a3ef490a82ab1f691e6621a87988f771eec3f2456d876e16841ad854d0371159e2b3856d0bc9211634386ba8f6f210442287ad0f6e236c45b873f0c561ae2909c00d0002484a925c36307ed4926393876aa48f1194269869f093d49161ad83b4a48701740db524187fe111a91fd21b108548f647488b2911b1edc44685bea47705bc0fd52398ee21e7a91bc8cb108947ce8f98393027a024c033806900c6018400580011f7e424c842832304d60aa434286a10556430c91ad0712467198c40a51f3827e019c03191f3210e48c62898fb6a3e701841c991ef027a04fc0348063068247ca917c13d027e01a403191f2a45b118c243522b88c609a402f8034a45315642df52278cf6121a912d21f0d71230e47488c2a447142428785950bc948866da8db30bc9487e90d88b4a43b1a0c02f8482a43723ac40652198abe2d8a90bc05b070a06da90ac6870cc2002c00088158d7222ec13b87bf8f7e205206bc22f01ad484e33086b923b211ca8f3c8cb11191ffe8f387fea42309fc01a520f8a26144419a47c5901218543e288a4a3fb47f43ff520d8dca0cd2905c89b0c2948263b882a90d4e1aac3cf520784d60aa2902c17503e9480e0b781f4a2ef17a48bb520185a60d0419a51ff8822090a8fec8fd113547ee0d6819b0069069e0cb81a7006947e61698334848717ac12151f78a2e148c86051f588120d3422751f3a12a3ee4289909284bb1834115812b04b947c63b8860b0df21e728f7c26b0d5a0aa23eac8df0fa9479611491e48fc7232c3f148bf91be22fa8f6c8eb10c147ae3f0889ca3d323bc44e51e791fa23b2443c8a3110d4796205824490c7218c44c8812a3c710248e051e18d8e13a28efc6c70ed91e663b88798a3bb0034000866108e2476e35c91d990c223ac45a51d7868e113a8eac83911ce23ca8e9c2d3066147463fd88f6a39f036436d91c0a39b23ec47651cb8812113a8e4c3cd0751471e1de91c587d60ce28e1c26d04de0fda8e0c2d305f946fe0f28218a33b10548ce51bda35611123e0c7c10fbe05223fac8530fc323c43fa47c38f861f828ddc27d081a0bda8dcc12504b946de0bb825a906f23c441b51b588ce11a42f251b382fa1c442bc51b186b646be169840d07ed46b61118236a35723bc42951a9881e469e0d0844aa34b10348d1c27d05fd46861228241081e06da8cfc417082a310a8cec3570751466e0d48220a33308ac0ee825aa32f19fc24251959016464e474881690b71f1442d48a78f5a229c31d51918152463e0f0821e9057233c415482791fa209a8c6c16f0069462e115825ca31315342bc518785060b12477c8f111dd4616428918391fa1ffa8c0c903100f228c40348fb91fa23ea8bfc0d905f945f6203844ea2f7103417c517991f623f44285177882209123fdc7c30ff545d60a487dd8fea23c43ee42438452068c121444b8452090a224c44b079611228b9c22307fa08da8b8c2250bea1064127516f818208828b6c3c3082a11228b5c4f10a49) (q (ReplayFast.packedGroup 6 0xd62168c82505a11ed641182d0819b1f4c06640778f8e01da00bc7b5002d1ece3d980168f571eac00b47b98f72005a3dec7bd002d4d3e114934ea66f01bc99b53c78bd24a7a992c07526490eee23283baa66712cc99942a984d60aa22a7c7730a9d4f163348276a51f01d49475233845648ca3f2c4630fc90c8e2158322a44f118c913409188c602428bbc22922ed05ee116817a8e1f1dcc38747978ee21e5a3cdc7710f351e763b8879c847f08a411f424184520902123c229048d120623184808db31dd436c449f88ca127a1b3c26f06cd155e234855684b308ac12c425f8456097a12bc22b04ad4f0e202877a8907118c241447f88c611fa9b9c60b26e54db6354936ca45f1dc491751ef811647ba90ec46324394f061f583e507694c2e437889911721aea246c68b08ba4c2c24653bf8a9a16729dec1d500694eee0868034a77312f4998429b8d1a098c9ce829aa76f0dfc1fb430189e6179217dc2fb07ba0c029dac5cd0a554ece02984650cfe120a980c4bd26014ec63a985a0a75f012498053ad8d124e7497e53ab8b9248f62e68526902f1a2c40b923d25994ea633d9342a36310c48d853a582de4e929d3c369036d2086427882090cf172c2ce481784c6117440b88670536124c1c9858103f54e961d881fa8fb3237c3ec8104a4ef098c1869276a747181c04953a18d164ae2998c04924a2476498047eda6621fb29cfc0a1273b49d435c539b8cc21a2c95d53998bb6169a9cbc6050b414c0622d866126014e5613582c4a7271fd4220538388ba4e0a2b7c1730bc915a62b78568a723098c18b829888e7116c239538f84c60a6a9a4c2630d1a4d22990c263266e0c5c990538d8d164a4a9c5c13101354ab6043826b07624ab29c4c68b092118a631486b6a70f00ec107809ca70b048c01a53838b12124a983c263260d4e063469322a6ff03442f2537d8cc21a1c35b537b8cbe4b329bcc6d10bc94dde36786e2a5831f4496086b6a6eb4b043e853738df2024a9b8c74101394ce693f80968b33166499c536f8a4217929b6c4650112166c24f48a98d921bac31d88c511d622a2975c07125d5003e0078106a6d72384465881d01414da602e8482a6af019c9ab536791c2232c464479f883614b62f9879e80271a3c364873f11ba2394475884f11521fb431d801303a514a629485d50a594d961ce924f01411f5e47487d6918f237c4635363a4e60cfa466c821109e23329b0c60b2369211e47e884707ad4d7e3628658a647098c99153118b124c429aec84f0fd9123e22e848ea623117434c931126b70e6c9925359809e030a98ec075263a4c929abc69701421bf49aac73f266220822bfc753077115ee2bd85cb0afd4d0603a9340a63b4c7441053538ea6168a242c46309094c469888492a6a3041c979886aa69f17ac120534d8bb617542ce5273a4e6205a3f3c8e90fcd4d2e1cf873e8c5f18bc313934987360a6a9a3c527268b176c2ce534388c601642415341a6324c44050531f80d24c7c04e40a184c6028299fc6c90dc14cf6325864d00694c46988886ea67711943388059099e120a99cc5930bc94cde3488490a66b1d0c32c533380d24c62998c84f11c94cbe47588a90c75236e47488da800b00140e9529584c6019c050c6972529027e04f800101414cb622d803f08e54cae34c9270a4f31f84400486185b60fda3a0d27910c11cf63a086310e794ca601f85a4a64f098c34b83a305354c96131869905354a06131820707364a0404f532386160a62990c86f26220a6298fc7d1263b213c438928ea637015491a531988ba1a542c38492a62f017410e53158876183c12d48bb91762082976d24f25d90b8617482e107ed4c4e8f68868a623226440f47ad8f5a217a987c64f0df54c3632e86b8a6171ae4984d25d11654c1e18682988b4b116c335855d08e5168e2d185d30b494c162a685a0a6071c0c33f8658a603157c239519788c6465a97fc06503a6001404e52fd87464bb245dc84f11761ad297dd2cd00d222e404e87cf91321f3a1ddc6a900fe127a1dcc3b907c60eea929c26124a54bb613192eca5f307ec0fc801d0236030a97bc263073a0a6c93a86baa5eb206c979c8df0fb14bc600e801903e94bbe00c81f6a5db1a34038829aa5d7098c0b4820307360a6c0e9881d0fd7232c3f552e98a8249521c8c74b0e9a07e21c6c39107b60e32973c2250be6109c3c39181049d4b9630284950b394b8e2f392e18bfa187296fc1df0c12168296ec1a30bd615e296dc5ff0c414b6631d873b115223ac46e51f1887247c20fec213041e3fc20fcc1fd004a07e23ccc74d0f314b5e874907d06ee400296acf211e860ddc79752d3a5a63fc41058fe6a5a708441029028a5a305bc0d852cf8bce1872966c68b0d7115a62b485e4a597048401a42a9886610dc15452c988620eca963c16f03ed4b1631e863f0df54b0e3d38622a583213c45d52bf86fe06c295ec68d00ea4aee35c92b98f5a22ca13bc261008609da95bc16f036d4ad60d7838aa567033c09652b18c0a17928dbc22b236e1792952c19b25494abe13592ad8d560aa222cc42b08b118962e48624a55717fc30e86258b9a1492243c4630bce121a311c6250b92188a426c3d710ba2132954c3a9254f240441fc8e7107d4a962f5844aa5470be418082d501e9097621b825c848b08a412252a18856) (ReplayFast.packedGroup 6 0xba6082904320e641a4449870921fa19847288e4f0d1a01ac06080bf0172128435c829b275a22d44598393220a47b48c9925d279e0a649478f93062e43fc88189070d52146428f82e88e1301ac25087089127128426888930d7a43fa449c06b0e13059c9a44105820a3ed2314c8b30ae349749474105a08612848398105208240e42b8903f251e497445984a10d7515c682090390d1a01b46f38de9018202fc05c84a109a240ec81e86a927a64ee492883931fd222d48f68629279e146428f8f7705d3233c2b885e5047a0ba438588930eb61e343b745718e121d6c2ab878d0ad61dba174c23d036606c42b882e90711233e01581730bca08f407a47ad8c1e462a082c7ad020a410c05680c10942242c72e8e5b221e43cc880806f26824a3c46793ff263a445c438911507261a8c41081fb03f20a640ba817706064eac30685e50daa0b8421d86fa9217128448593d121e1242e25090710d7b4a3c92e86bc8f5b410c05680c1094213443d64907a2021a3480247ada0ea1eb4834485fa3da1f6645a86ba8f5b1a34036906f27a64ee41c981fb02de3fb20b3d1930d79041682180ad018212848398f7b120e242c0b3885f020a43c43d690ee820b098c08287d908b6442242fcf971f223e54947866124ba22cc96647d9818e01b49ff81052212011442f41678942030448380ad017e02e40b382110fb23e5c7c88f7102de4ebc98e47d9826a031c54c90f1200601bc3458491258e21ac12487d895330414838490ba1fe43b40828f92920f443c87981051f31059e0b38f971f2201bc9a0868b251e233c98e8fa124ba3e741c986a3116607ec455930d00623e7c7cd86cf112d059e09a890b1532241c804806d27fe04140b3816f03f60e4c14d938f0cbe207488892370ae64e9c1e35009a1e201bc2c3868b092243dc92e90f911661d7445590f482cf031c0368105201201049ef839303f6059c3dc93e391721aea9efc04127fe01b40638135271e20643d7816703ee09249ef410580da031c09a928f263a21ac1c992f303f209240824f7ba08602b406080bf20e613447bd53d38cc20a6a42fd3cf10be464c3d5938f02ce4ebe1c981fa9ef73dec9e68fed042241b27bdd3e320de3dec54a5043a0860ad49d7904300fa48249e953d78cbe1ae29e7c045279d48f63358472a087410c9d793ef27ad410e7da9043275e48f49fe52f78cc22382821d3af07764bda40dc43304bd18a68209039208601b418b82991036464c46388b30c521baa3d9c7b3020d500e02994018cea120a9ffc68d0d32443a97ac30b25e94ff6838902520da22c483453fb8816112a9fcc43304ad4bde97b906ca00b43f480293b922014fde1ae817aa7932b8c0e78b06a75f41cc9e4907300fe46e49d747b3a5e61eca822c5d50c391eb6345806f008a1eb49e7503ba08240ec81e90452072198403688dea7eb120c240867f0af11af645986bb8d7a189c35d53f38c0609629f8d0710b1240928cbc573232d4fbe03f91b8a7db183c12f53eb9cae39642f251c78862471a9f4c5730ed54f9e3068258a7cb01ec95f4f7b89fe3dea9f1cfb5026a3dea8ecd1d927b54f8693a93daa7bf01b408292f310364e3c992868d221d4e060369380a7bb1a3414c53db8cc21ada9ecc6a5093d48f691e906ca7af0af415a93d6a79f13fc92b523d80f648f49e782bd056a46e49ebcfb520e241a4835935780de4d5a990d321251d4f5633d8482a79f48f49e793d39f6a41d483893d180de4c2e345930aa79f01ec9b692091f6a4bde83a906925ee41ea9e6c16f257d4f2e2e985db0a4d4ece21883b4a47b01ec83993b3247a46e49e4c4ab20e148f6160920924794ece15e93af898641d29d2c0e700694e7e3d38456a6f7180c8c553698f42188a9adc5e904814bd608392f505314d5e947869906164c86438882105314c4692a85ff27694c2e9858490a607197435a52fb8c1a10ec8c552f98fc6005a97bc06d11d54afe0fb81fb086618348c552778ec6115a91ec4c30956443a904c6ad093d46e634f849ea34349542ff923ca33b118c9b448fd89a24eca478c08125f123ae34692f691d312d497d48e784524682470c68d24ed237e346939e919f1a4499048cb80ce4d92458c075262122be1359208915b021c9d248ab89624dea451c063270122861ce93569133019c991462f80e218ba44bc4632605225603a935a912705c495f43af84c20eba125c22504950946112825084eb098413a427384c209ca13cc26104f108e611182388467088c1194235844608d2237c45b08dd11d622d847491230efc8ce424f844a093a126c22504990a56131829489271174249429984c60a6214bc263052d223e21b91b890bb12f49d7480990ba20223fec85d0ff920ce4518832819b228c066484f914622823e3c84f0f8d1ef642787bc8fa3213c3e848239132208a3dcc8990f71220644c888e90df2264437487d919e21f23efc8cf0fbd20e64738838904b23c441247d391e21f4a43dc8f110f520d647e883480ef23f403b483b91fa20ea43bc8cb11c11ed646f87b486b323ac1ac44ef91d213ba3d5c8e90f5518ee458863a90eb22bc31d484b915a18ea424c8ab0c75171e44b85c6906b22442e34833912a171a412c8930b8d152e440854a89df21d4277482390ee13ba1ebc84b07ad1f4e42483d686b320cc1ac47c7906a))) (q (ReplayFast.packedGroup 6 0x7642d0553b83464d3aa8ac40f2a2954e63a59372aa6f0a741dc551d8eb25472a9ac1a30aed54ce14e9531a7820cc2a97c1e3043d54b642d85c6aa5718043d084390f3954a62f491a8aa4f45e43c35525885e1e94a8851d78856475aa91c42b081654863d38452aa3f0cec9cf551d83ca0edaa8dc4270bf61e22a8cc6010c3d545e27980d6aa2b068411f55138f4e52e2a5ec17d29794c3e324930eaa23101c229520d81ee4832a87c74d0f3520f63e9883d074954362058f4caa17101c7a655098bce521aa83c7a323e154162058452aa0718043d0861eaa030d5ca7fc71b23a9539e27994e6a9fb1ee443a54fb8e224f0aa7cc41b0f0d53de214844ea9eb047419754f388061c6c3bd54f184fa0d741c354eb81de53aaa77c2d3068a047437c8439066953b613e8386a9d703a401a54e98f4252e2a73c11101ad53961a794e384fa0afaa70c0bb0441537e05d919aa9bb0d6c1c544858cf61212a6dc83311ed536639581bd0771535e8d5877ca54f0ea49538786a9ab06a42bc54d38bd245dc225805501d6064c01a51d5880647543bd54d1907e200aa67c67f0905533620894cc8aa315440bd54cd8bd251e2a65c0a9043d532620294c78db61df2a62c1a10715530e13e8388a91f10241a1948ea98315342cf54bf89361962a5ec711071552ee078823ea973150431154b78a824b6aa5ac34d08ad52ce0d4838aa963179c97454af810600d2a38c64128e152b62f487a7295717fc30f54a9889e529e1f291baa94b10bc3d18454a947180c8cc5481886e5202a50c4270f0e527e8c08250a93b060c8d651d5a3aa0deaa4dc3eb05f152662a68574a92f0f9417c5495885e1e9422a5493835e112a443c8870f1552464198902a91f10ac22a53fb8bd24feaa46c7370f0d522e3d3947ea9130d5c42354878bfa187aa42d47b0a09520e0c78232a90304649bd547f8bce187aa3ec35308ad1fbe3f78214a8f721f43fc4887910e240aa3cc0f104891fbe3f087eea8ef0bdca3ac2d70dc551ce02e93d4a8e3193c371546f885245f2a36c1bd0e560edaa35c29d065d51a62f491e4a09317a41224f4d8852114a794c7df10093c9e8248f2900ea01cc7934f29a0923d340388f28a09301940338069209149b603384b30d3202749368492a8cf19bc13b53ef89ae4fbaa32d40b06e64ffaa31c063026e025aa30c20d274e203404f545f8096502c43185a4847b01540dc8229047a17928c6c0812319517634c8298a8b709dc09e927aa8b31f3c04f4fcd81063f32a2bc60904b5515604e800b013d514e3469002a8a318043cd544f807e084c9b8d3710b494c0601d93870e824c0291ec5632479513601f88e8a8971a3435c54498d1a49423d7c1c70f5d511e01e94458f96510e90d83aea88300ec25f90fea87f11341fb543d86e209caa0ec683283950ee3368377012e50e640682789fa719bc7e954378c12462a383c70706cd50d63e69237078d50ce3e78096a8630164240542f8cc609daa16c6832857017c9165429a7c6026aa13c68b096a00f4a0dc6632835509601c9270a84700fc04e53e38f9e4f8aa10c1730aad507e3318687244a09da9c5c03900c64e2aa0ec05f0909506e960809aa83313349a154178cde43faa0ac66f24b5504e33a84d92685465e02e9196a82319b413b540f8cea4eea9b7c51b26dd4c1e3499306a81b1a4c44c540b86e6501a9e8c693007204c49e8540991f21dfaa03c66d04f150161ad83b6a7ff48fc1e353fd8abe43d29f0c69305314f7e349806702724f4618b809b24fe0a629ddc4cf09054ebe25686b6a75b01b497a53a780924e5e1b88278a70701c41cd938ea5eb031c09992f4a57701d43468661094e4aea9a8d21f0d754d2602584a7222a09e2990d03b11694c2e1ad8431076d4ac62e485a0a4af10348e051d983b205ea88bd32324ea494288ad21b116a4b32888c54d256144162a69396a207174c30e5101809619bc87f837110ca1efc13c50ff8abe11ca87ec57110151af625886bca1ef014417d50f58cde496c4318472a1e72bdc54981c3156143c6204844f21df0f9417e488d9f321624446886ca1db1a34821d2532083198c912503fa43622d435a503d8c0a167281dd21b04f140e6306825aa04b0e6c9e950098096401633186b7116a486c92d50038cc61ae27f4c68d27b53f4e025847304f215649d3451f8d1a147a7e8c067270d3f3e34c8075061a4c827e6c32b1f431a9c9034f9f82de4eec9634f9da3b24f3a7cdc433076d241e48392609f3301cc9c14105820a3ed2228c42908a13e5e0379337061e4d422a7c35b070d042e1b1854e82130b6c32c4009821600240844f958bb2178c2934f93861e1baa7c8c67126ed3dde2b9922c820b04147bb82b520e93dee32386e29eef3ddc037904309424c2a7bbc1051eee3dec15a910e9ef73dec8214f77a0e241cc7bb8105208613447c8807d094202fc09d906f20da1aec45a91ed10ba3fb49e6902504162a6a7c8c0c120853dde7bb81049ef7135c83a4f77856241aa7b8c42f08a939762ba81b6953313f492b490b886a0fda483d1e710d9233e0389348912720d43f94105a0861b1c08247098bce15da082c1050581147e9f0938082cf059c9c04105820a41d2174c6110f510416082904309420ba47e68fcf00e21a349a4839b103e21bc14d84a10cc23f4426893831fa5) (q (ReplayFast.packedGroup 6 0x2140458089004e38cc7378d9d1d4235c46f78e9d0d1a00e426393df27163a9c3e587c90f9e1b3c35291ed232622e49e792fd1d2a3ab444b93d71d51575673e830b1b5149be9378e6ea453125c271400f801e074a6f3c67b08c6132413585e3045a17642e885df045e0174ae1803527d6021c3458de7041216247cc886d23ce48a491655d383ca086aae8c14f02aa2432939c22d045e49caae7c22d045e194432980348e831d049c355cd80724e2c063810382061f22ae5c30b040e0e6ca31927f052957268ca925aab8f016494d55c589521242ae1c22d045e09ac0458034ab7f19bc025927ba4f6496a081c2630fae464c14c8295020618cc0e387aaab77131c346941aab2b0c2c56155858bf609429bac4af2b2934ee69d93751d95560e202877caaf7461422254679d4212d474c5363a85e20be417833ea5f30c349b19306a5eb4be40c84d2b8e9616724dcc4b311612496104858924d924864868e151ad204cc09e8d9100f234da486d5831c2a34ac49295c11372128426f84d5121a24841568d691c4238bc7138e11026619849a88d910a2e38da490c90d1a5624944dc84df094238546b492f50266145c6c8490d9a5626e405c83f1045a0f7c117890d2b8600d2486c9251a5626e426a95832b82030405f84df09420fc41ef890d1c4238bc713866105ee0f7c1f382ad1c22113c70d807512420f0c14d541f809619bcadd9466a5eb38bc6b48e0d283e38da4dcc3df07e234ac4dc805105ed49ce3218645006926e669583f107be26e415d82f6937335a4117822d2b8a00d423295831a562494ae08e150bc60fc41ef85d907ce0bdc156927313723b1c73a868b00ea56fcae08e750a2e4bd46d1527388ca3a04774869900ea49cc28b92f51b5949ce23285e307e217641f395be937311941f883e72b8e0cc4abd95811372129c73c8da71dde4e049399584ab8f119428b8a3b094e39e46d3868d275957161f883df2b8709a417b55c18cf6014c26d8482ab2f565c71055bf866255ec29755bd894e1a2c9ed55bb90c611c2820d041285d56e601a84650a4d56c60f295b0924b0fc41ef892505ed56de6d6830b1d01514e724830b1b29396e72493811cb528be3149452924b38ac117822d04d234ac02880352b6e38546b4822f045a09a40288035245638840a084ff0946249405f8a2eab6f119471355b587e20f9c117822b025a148c1985577891255daacdd59b287956ce25f84c51d9556c63a983b69ba3084c6e8533986e22d02999c09b24fe4c1a789c06726724c1a695cd2b1e2638ba937cd6d1d0e39e46ac8d989e2708bc11683df07e20bdc13495830ce209fc01a86510dc535de01c803f1aed3bce7798f13266e36da6b5c69124e135566b98eb51d62393c034866f28b535366c28edd28ce399a6a4c03d007235aa6a2c06924de4cca698c4bf09663b1a695c3f1045a0f7c1178d311a5635546a685111a8a130425a95ac9a8b35242538d449aab34c41f8822d07be08bc69d8d4da4560bda69dcd3b0982131c7654d3b9a9a12e46a24d2b9a621324ad88d2b1aaa34ec3438663207e50baad8cd31045a08bc91584c91a8a129c6a4822f045a09a42329210a84f3b1c7298069284d56be04d80691c4d55de2f185d90a494d4603a88e09ab3031c0998f969a6308b41178d311ab234ac6a2922b26a234ea6accd591aee55dc35d55ad8a223b1aabbc03911721f3ca2a8d6384263ac26acce15045a08a4117922b2aee35ac331803d0d7622d445c921b0f9e09e46ac8369040208241078d671ac656ae02e92d0aaef4d44117822d24564f8c01c94550426393a6acd5771ab14d469a8942e9ab3027ca2a81431af934c66988e149a7f01a42494d319c36198411682291a7e1ae49dc88b5117247b490d87cf2b5634ac698804528ce11cc2d28d3b0ab2356402d8385037134fe3ec868d0d1608b411791ed2436217435d88b90f9e56ac6958d491a7e34c4a33826b1a76016c2328034ab5700fc109809f28aa050cabb8d7cab531b3c94155a7817200d2ad2c53f02c9568e34486b8ab430a1c17b4f9d89723e72acfc0692b3b084c04e533d845a08bc99e559b901a025aac9d5932789566634584b10d6d565e71384a71c5d565626385231dd1564e40987cf28a9564625984c51dc93b863b18ee0ab1f39ac3b18e62905f486c417558d841a3ac2ac5c5131e0156261068e4eab0f019c983557b845e08acabd5585861e04cc19f558387be0fc417e537581364dd49ed5581ab020c3c1858e86ab03178c2ec85d10bbe36641869220aaff49fc04d557d88321112abdc157025955e63459270aaef0274a3180691ac2144c6bc557588d211942cf55738cf619e42ba5571a37a1df2ab7c6090ea607c42d0556d882a0e94222956b907e215236ac7750daa1792ab4c26d04d60cbaab3c5eb01aa033c2f283e1048955960f481ef0069558e2f9822310495586219860903e2096aaafc43303ba095aaaec60903be0962aadc60903be096aaacc43303da095aaabd1eb0c2955562ed85d50b41554e47d9183084e546c12886e501ee14ba9ccc605273214baaa8c54d0c0a1254972859f2a9f1cac0de92e6aa9b17cc2fa8c10aa970a841dc55498e9a10d4305879aaa8f06841c655458c9e1ca2aa1c29f057d5506302849d0a5d54fe21c83378e96181c3cd4333866e0f94199553d8c0a) (ReplayFast.packedGroup 6 0x164ad68eca90cb3564001832b08ca228cae1805900aa015c43248a39ab2000c0b3832b114638cc116822f1a7648ac6c590731e023a7473e86631b2934ee73a8d3b00ce3a546d181371afa026a6c5c67b283135f674a95811b4d228e719801900c2022c042929b11460bcc0978d7d1dde394a195c16700063564719846b1b160cac00c8061010a228c288929b025e0bcc04d95bf1c9a514c6d348a39d3a228c73e432b9b16059c001832b1ae3144473e80671ae2144429188a39b5204dcabf88a28657362c330846b02ce000c2328d59011e0cac73780671b76015c1614dbb845a08bc94d8035025e09a4adf8e4c865734ecac0832b00c6369c6d9c1370135369e3e487cf232622e49ee8e86865736641958d9580ce238269dc08f01ee56d4195812f02a61a1c73e80671a75362e0b3800308ca3564ae180551b2a385409b8da71bb6144c6c54da79b4e04dc19586872661369e29185111d3a367609b8da89b2b356400184652b86015c02a866102ce36746ca8ddb26fa14446ee4d958e061f2c8f6885c9ae3144474e4703841e027a195c5e30bb217442ef958b2441059e0018d5902ce0cac02c805500ae35c46ca87030a46219433086bb1b3b22d445c91ed24361f3c239809f1ba2369cac448659ca637543318ed50d0e1adc45a921b24a63ac2381c0591b2a015c02a84651c6621947298dd51b46198c031809b0f961f3c90d88b904f21adc1bb86890d0e3b6476e87031da9219602c8d9500ae01542328e3310ca36cc3e587cf243622e41d7937d27b6371c344923d1b3936ce04d80631b212196115886523da1f4445a809b013e4f6c031806504021a246c68dbb07624bc26d3c18904f1367672f8e671cc61c0e36787030cf24a0a6cac14302723a546ce85231d4e1a1c9ed8df9116935c61958019000635c40978143027256d46ce4d719ab20cac02a81671ae2026c04f8067041e372a6b8cd590656015c02a8059003e059c00187cf117235c46ca80672b7536563e788b90f9647b42328e331cea3a1c6e586cf0d4a48f49ed8e8b0d1219e474787030cb135c67298fe91c910cae00184652b8635640478e3305e60b0a0b3c00308ca35647198001006e00f46b895c302860bcc72492f91b66059c2918d94800735640478e330006375c1958037007e00f401d8e811b4e14c41798eb51ca5369e7198efb05e6394c6e3867b245a15cc6f38e631cb649d4455432b845208bc1958da7025e03d26d3cec7065655e47198ee52536054c6d382f300c6395c777d44501353b1e0a18ec70f9656ba763c1431c66178c2ec85d10bbe486c17983af2af24faa75ac4e727510cae02b801901de0cac90d83af1c190cae19588692712389a195c22f045601a403380631cf2369c195812c9baf38cc74c80691bae35c404d87cb1bf3486c71982f3075e39326ebc069045208bc0978dd7006e03d26ebc12f045208bc07a868b00ae3ad472640039ab2000c0978dd700d21a2c6fc929b006e015c72f8eb5875e497c2484df98d1637e494d803700b2015c8028e529bf31a2c03492b926f9375e777929b2b8e00dc02b8ec71cae4df46bfd21f075d000e6ac82291ad209ac6bf80032af23bbc3438f9726fa198445a88b923da1f3c239809b013e156403282011bf23ad4106931b1bad3e5e719822d045e3b1c2318059006a3a04030941a9df708a41178d9501ea054c1799072800709ac719822d045e00dc001803f007a36cc7408f971b2a020c01a846305e6509a740c5e30bb217442ef82f327d536ce1798e5e9b2b0bcc6ca4d7f9ab238cc6d98d71807a0bcc7264d69811e0b1a6acc90d124201846b88d590106020477d8d691afe3a046b68e791bd600e4345809b1e131f24774d25d1f313a064868d5901063bec6b88d691afe020403089210d1a3a0401c8d67250235ca740c68d121a0184490809b0f92464c9ee8e81061a49c474c4e818d1a24849388eee9aff243403089211d4235fc7408f0900724cca6b4d2851ad212cc7744d69896a35a277dcd590a2e24346ac80831ae2248477d93751dd235fc740803926554dd66b88d591df638cc367892126ea1a2c9388d770cf61b8a9bacd71121a018449093d09df74dd477d84b51dc94f467748d791dca00e426394289ab335c44868061124238cc942867d1ab23ba474c8da71af2031c6b4938b0f921f5c083830f25274ddc7774d698942130490e8ec69ab3243403089211ab212d434594250d1612d46b092931ad136b634c88989ab338cc7508dad1afe12cc6ac8f09250a4bde33e93769d5b1b3c94b4ea9853e0cba6fecd95266e397a6d9d4671d323a84753868724e135c6486808f011635c41614d7d899a4f526b8c90d010a022c0308d7d0a2238046d98ea71d2a39bc6ce8ea11ae213049e84db39bfa3aa46d98dad1b324bdc6d14ea99ad21f243e7919311723a1c451940d1e113a1e7408e8726fa39d2700c4cd243937f6250921d099236de25f8ece9afb24344908ea91afa13242628efa9afb0214044808b00c235f46bf8e011b5a3a04adb95cc9afb02142f185d91b6e14aa081cda91bfa35f473e8d690072031c18581029b6f009c71986cf0cfa00a43528659010a022404580611d5a36646c68d610d1a00e404d87c90f9e464c45c92fd0d6e36ec32f87031b6d3ab60458d690f92464c9c08e109ad34e2c6b44ea9921a)))) (q (q (ReplayFast.packedGroup 6 0x17ec713824f0e5606f42d04e4d8c06187a724c44b048a033c8fd4e37835a091a719c35b256938be2fd88ed11f2460c47d885b04a2546c18791f29c4f109c3c34e0d880a1f8447791ad297a4f0a6fec1851bf310148d64df5853a4b226f7c5f7291937ae30084350f35379e2fd918311f6093c1cf87869bbb10dc095825e9bb71044a694dd786ba35e26eac0f12a2937460e091709b9710cc1ad81dd1b8f1d341db4dc383e24fe26ddc35b081a53b26dbc2511e52052a6d4c0c700824bd26d3c5f90386093a6d1c11b02bd367e8c18851100620fc1e1833d2392110222ac35108a936763068d998236462a1e4c3c90f0d3656218946a9b1b183c21d879a9b1717242e9872729a91fc63f886149b13077421983b29b0b0fac1ed8d7d84fa0be26bcc331066a033ca574d73881a35ca6bbc40d04fa35cea4d94c28e931bcc3a487969adb1d2c3b44d678f4218046b1c74b0f2d358604192ae890b01742b484849aab1bb432c4d49880a08e26a2c0e1047134ee2178ce69a631d2499a4af798c6339c56ec33d15f12b1e21d93ec872b0f5420a844106330e5418c4ac18cf256a2239c03f0cc223a43458661259a00fc45a88b323da497423985ad1a7d2ace154825a8e0f00f433188e882e305c43834a8ba3da486c7e949b780ba3dda491c4d72805228e025866f08e5219603d816f042e07ea0b3c22d045e059a3e6d39d0531178e1cd829a89a702040ff41038cc212f44704003800634dc08184d300f25742269ce330206178c05284a10f9a243426993a91c5612dc71047af9c42129471345e382061f342f1822d0bb208bc052890d09a602fcadc8e151b220f9c1359569136e0c2c70841038f9a040c94d890c820702b471983f10bb20f9c2ef8865121a248403f807d00f201ec197859f0206228c4918ea11d3237bc3d7858915ed248e432890d12420f9c03e83f100f20cbc451810300fe17642ef807b0b3e38cc11595b70f5e248c05490f2924737ac1858d8c8f5f565cae084c30f5d228e03f85d90bbe01ec2cf8ac1158e02a42d98a8a82072194486807f1c6634ec03f810290cb4a6c3e6c019009a24323d7d5d51d39134e0ac929a8657012ca0a41038bc6176403c852e800738cc001832b0206134c69888a32b21134e19580031c66178c1f885d907ce1194ae184d3121a021419788650a56119419595c31c66000c08188a30f5e12fc73a47af8006385408184650656570c2698921121a021471983e707e20cbc43288a31a8a12fc76a8d631e25134e08184a11c664ea425f8e2082073854195800307e20f9c08187af08ca570c2698513065e1444ac08c628207040c3d7c7cd1c4d040e19581032b9e000c71986710dc5040e08180031c664cec232832b2b8638541f883e700c20214197886505e61eba432c0270d3e119433888648f5f35543d78e5f2b7e3b523d7d2f91c9256fc73a4103820638543e6890d1242018471980030ce235e401c809b0f92464c7ca80831cf24c1c9494103865638543e6890d1242040c03080291c66000c338808f07e20f9cae18089010a4eec19781611aee026c3e587af1ada359c6b095cb1ae51ebe1f683e7076608ac6a48e751bd6366422d84ff018e248c55987af15b935266c28d491bea35f46c64d859d62367c6bec4ff2b2935261f383ed0736572c1d98da309fe2b72081c06100523b94ae18089010a040a432c6cf0df6362c32c47cd90ca36546bb8d49285a000c6ca8865007201a44908d730426027c3e4925d2632361434e87cd23ce464c719832b1a8a24342448e150ab216fc2c48d671b1202040438d7d1b4d3656432803d1c1a0bcc7194d45807a00fc4518d7705e6394a432c0690656000c7198d4510ca3654451929b02a604bc179809b0f9249746fe95bf1b464cdc76a4d9590ca55da6aac1431b39353601492909a8b243424480031c6634ecabb8e33000612244868d3b00d2248404d87c92326385419588a31b2a369c034809b0f9249741578dfd0f96486c2448d5528163bcc3af8d451a99369e244926f2b0251726cac0691242026c3e49193121a020c71b93071c2134ee01380290ce20fc41f386cf0d3619646c586fb1a76145c7544d8b8bb20f9c1f685df0e861e6c3b1870e9a77178c2ec8d3b0df535f62f185d91d5a34ee0948526914713649ea432b9c2a0064486805900aa0cac4518057006e370c70693fd1c41228e00c890d00b234c2432ce331f22000a195c08f06560a34432432b80060064486805700aa01641f883df0bb20f9c2e883ed0bbe0cac70888a309a6491c90791ef0ea60e1c2d0857703ca34ec6b88e531d62358c99c4d71841e4862451c32b0032243402b805500b235c40a188a29ae3000c00c890d00ae0cac02c80371a76083c04f87cb23da486c6b88eb1282e393a6b8c019121a016402b80371ae2394c91e958e9ae32a7ca058ee11db135663379460953f19bc9d34a8d9ab22a340c28a9e9ab3063c0c48a869a77006448680551b85228e7658ddb20e6440475c48658032243402b82be865712fc00c890d00aa01646ea8e752b1a0064486805700b2394c02a8dd5006e0fc41f395b30a26483c7588da323de0dc4a3183932869000e00184c90006356471984a1275236da0b3c26900ae00d2001ce2f011e000c2328167006e570c163416782ce000c6ac832b10ca35c423284892b86) (q (ReplayFast.packedGroup 6 0x3a5461583ff0836111c42988ef0ea251843f0826f07c60d74998841b088e214447d8baf12f237bc5e792cb246553b618e8d28a34731fc8f9885311de1f8420683ff17ae38346a4877d07d6036436d91a2a98b0684a7654a18eea0b5c1fb53d3881a0a243928388a77b105c19e83ff088e214c47792d986b63a86a9e877a9b9717ec9e94c7791da23e45f1cde726352f2e0ed93bc8f5b09f4a62431d863a0eac6e5835b1d7218fc20683ff088e2144429918311de38343d687511d411eb6a508b9c863b1eb418e8977985603fc63e431da7be0eac1ff844710a623bc18e877b0e2209f4aa3431d98fa4f7c1d583ff088e214c3f088ef0f5a21448c1877b0e22182c5f186e50efa199441387812aee43d418e8263059e55a40be81a9235a2f2c5c68baf12ee1c4c125945d05224b641cd90ac97c74f7c1d583ff088e214c477885123061dec388957924721d2cabb8c7725ea2f8aabcd3df07fe111c429840d07c638345ea557790a61f84428918307fe1d2ca509331a66246b23d6c43b081a08ac3b891c32ad206540d287ad14f64b2aab8d0ff235955a69ef83ab07fe111c42988ef07fe1d44a1450f5882e0c7c87a91f2aacf0a24392838caa7b1c4474a47c18f822012965c1272595547613e94d58db61c446b954c5870e530e1c68d850ef31c4436d8778a97b477c22054af84fa0b02a50cb8d28ba2f3aa4dc54d25b90f561ea8313074d524e2118250a91b23bc3be538582524e12a3cc22d06ba46baa35c40528aa46b2a33c7250ed5506e092941aa8c30a1c0d2838ca8bb03fc21192f4a8ab47449e14ccf975e35146674c6b973a35146355453850e4a72a1ec60f233150d62f685e4a45706640d58034a3bf461412550ff8fea111a6cfc1dd06fd1e668c284468f1f4614128463f882e10645f14395a45632dc694863f072a367c3a6872b0f221e3c3a5875d0ec20eac1ff93df088e214441d91830f32348c9ef90ff018209f416288af915e020c3d650ff99b62deca0a90fe9b3f4ce41d58c7d1856105c8f980ff10a2460c1258251037a17e47e88d228f3331f46158cdb1a4603fc9e843ab867a31f21cac79927be48bc1ff8c7d1856336c19e80ff23be1cac3a58d230bf2073c1288d9f100a200c8c18b7b105620fc428839507560a3436380c104fa0b1231fcd29196e48ac31f878d286950ee06c8d4895831a9c1358ac10cb20b5c1fb82ff00aa573aa1ac3ff18fa0cf48f9885311de1d44a13c6c70ed54cc60be94288c7f509c32186450c7e1c9499854278d8e1dbc39094270ed950a613e838ca84f1a8c376940ca45734a49158cb682130fac1ee83f1021150961f583dd0711506e08f8034a36f096c8db81faa82f0d7c387541599b60f0c5bd540d94ee29ec32c522b8df210e41ff877124561b6ca0a86430c8a19e41448671071a05f4a01940d0efa23dc3fd91ad17a95036206838906b62ffca0654158df248ac8f886db08720ffc3b886e30ca2194ca0193730ec21d345ff940d0efa23dc3fd8d171a8a2f52a06c6db05a60ffc11491af06ba1df447c885b088e0cec8e9833504fa0b2414f91bb019e569aa01c439025648029d1c74b274548ae1a0922aa7fb13c436c4d7d881a35f29fcc35d0069497e20691af23860d7c32c475780aa03ac92f47558eae1d523e1c7c310b14fb62ed85248213470c08483f697ff106420a8bfea7bf105c9ef524d8fea11227bfd24d1efe425409a8fb8a7bf105462553dd827e3dfa8fcc43923f14f4e07f8250a7a3073c125438fa4320e3a9ddc3f723860b5c32c53afaaf648529d3d18508814e6e02c922ca6eb03dc0de8256a693182c3cb533b850e0bea7e9c40d06760cf463e827d1fa54ce6307843b24714cde0d78246a66b1bd432c5333867a47ca3aac7550cb139262f58e48a6631dbc3b486c31a614ca63a69372a64710548de531b90b61112980d3c325f305f4388857aa5eb17e412852b98832094295ac0ff0382092a949c341213d4a4621983f6a50b06f410d4e67881e399a940c1cf24eb17e4127526f835215ea92fc88f0069491e2bf8d24a47b0d6c14e83b4a45709f4169917aa44319643a382a7076948661f582fea4130d6c74a51c98d8e1dba88bc713265d1d46388877a8e8f1d1c3a88658a1ff07141d483551d2943d641388509f370d6c7cd50f384fa0b22802c6050a553f4e16982f89fa312542d14f97808e50ea7bbc68d222d11ce25384729ae312fc6b84f2980ce572a789c68d26193c0611495669df70ffcab84ef380ce5672777c4b32b3d3b9602195929dc312f49804edd8cde4d2276cc68b275d147e25c851e9dab12f49e94ecb894e4e6a719c7271c65115621684549d8f01a4ae24eb9886a547275ac5552a793ab62a695349d4f17eca504ea1881e531274ec40129393a6601c94549d2b1034a614e8f89923f42745c04728793a1e02590f48093012487f454b80da4c8a113c4610a95033611380cc8f8f099c3e3435984ce0d62168c26505a11ed613287b49047117c41144ef88be13ba713c5fb1c4d37be2108dee8e93182c3a44e818d463ab273ec07528b939e625f93289ceb012491e4e6f882251e2733c5eb2925398e216937a911f08ac4474ddd8816090a1bfc60d1bb905c61bf8170936f19fc4db4e5f88ca570a72dc4dd2805395e04592089c9f109c8c188fb1c9d394e216955a9c9f) (ReplayFast.packedGroup 6 0xa1c7a55277885a114a88ac6a70df51dde39581bd2985008688a9277085600842188cc3086e303421c8cfd07ca0f8c206827d06823a541c382f90e221b6ca2a8b5d252620044778776abc31754aefc0eb01ad576e2028d44a4ef008493b8cfaa8ab0684aed94551771577696593e6abb705f40d08df9177157663888388a4ef445421483e507c610341a6927704fa3a5417c867908ae1d8c164807d1ef6481aaebc5530e8a1c84a0b5277869a44541f1827d1d2a49dc160546d884e17eca36951aabab42341ce90ae8ea3109c3a855d18a46168a92bc40524ad573e1ad83b2ab9b096c040918aab9710340d580f3047d571e47688fb1bdd426683f8fb9062e4262ae2d2cb04ad565e2e485cd0a5d531e03d81f4a82b034c95982fca80712543028524a7db0fac17b5115804244549f653fd84fa1034027804d28054fb6206844f19f54b6602680c2a56b18149f65259803604b26aac5611b511d2630587491aaa1e72912c5f9084e37bc0e7946c8fdf10143f791ac86fb0df41fb51af90761fca8c0c2d727f945360be821ca293183412d959723154476206828703560e1a88ac021069a33ea7d0c35b0e9a0ed27aac07b03f53d2e02682f68f171cac3c5475185a60cbc8e980f70dca1d44ac24dd7851235ca638c07d255d318603e8fa0915f013c1c64751a302546a010c43f00411bd639586e50f090e5621c86f4863b1d346c64021872a106c3a883ff004208a418e88af11f2216c2228a7714f6468ca0a48af868209f4169840d298d0e56097831d06d20e543a882d3004208a4206827d06820be48dd80f324b219c437187750ca2194c3678dd7235e10e4694475187fe1d441d5841b088e214c47792d9063a1d443c087a916f6505413e83ab06d2441c4578f4b225e3d5c15e82b1229a4474331868d207e09d2457d10709421b1c45782c5229a47bc3319149222a09d2457c4a1225e0af4158914d223a198c346922504e91d46010840d063a0da41ca827d115e0d6c74a8387035e0ffc3a888f910b64ccc59b8c610b7231c2457c31d282a0eac84793df07560ffc22088550642214c47788511076460c18e8369072a00845bd88af1e97025468648af84fa4ad45bd8cdb1eaa22bc7a552b58ea250927aac7a90ea23d5c15e876e9e9730ac95a8c7c915f1dc4114840d0c1e10ec45783f704fa571415e8f571e961d8c3b0838d1eaa05f41d18214ab8b0d54ae287510ed55716395874b0752071469151a5a84a4692adcc437235d531ea6382f8ab5b03cc17b55778ea607c41db556983820ea2a01d1bb07d60e1a99bc5eb266d4a4e2fd9214a46714043be4fd3a796167a010c02106760eac7e98bd505a646ec36d83ff2aed468e1ad93d323621dccad64ea1882a0f0c222402180423a8418e802108361e04adc88530f520c741ff90af179e55a2750c35b08360ffc223885311de3a825e1d5bb03f500860108bc30f524a4a5e1c0210ee210e45e1835b236248cc2ec874d01260c941da4bc380420c7412e8bff2b72214c5e195690682423a5e1c3ff28052b06307843b115d0086206831d23461dc45e1827d2b8a0d6c3a6843527a63a541c383b7076a1c9c390816f010e06cc0fb80210c0e2b0491c55c58c7e0c74adc885110a6460c1ff8bcf16322e745d792b51719570e42991f2978709f4115831d081a1dc4307843b04b6470cadd8bc306b61d341fb93d31d2a0e1c99c83b505ae1c9c39086a70cb200840d94bc3881a09f418e843b0c1e096cadd918b01024f7cadc81fb0e962f0aaddc35d02de0e1a5e1c60f0876096c0de918b17864ce2adcc449088e0ff4ab44bc3863a214c5e195692b6f0ff45e7556996320f0c5d74bc390aa0c84429831d06d20ffc1ca8bcf0a4655a458c8bc3214605f42598214ab6b0ffc3bd55b38eb248e22e2c5c50f0d56be0de8fd0ab1f563c5ea43d587aa1e12ad6c35b236210c43ba9220ab4f077c10d559f8c0a395aacec72703520e3290cc40d24320e1a37ac6f50dde497aacbc1d525950b6e16d93fca7db4fb42cf559589e21bb436c5593892a138aac8d0ff1a89563e1fe8cdb1a2e10549c98d44ab1b1cac9b9558b87ca0bfaac4c3fd1a89560602c8576aaff4c6c4825579892a14a2aa3c1e30932168a6ebc3e307d6375aa61ce2728db460412753bd9c4e51b412751a790a6111a3d6c26f27f10c76206831d07fe4ef4a6181a114ee29ec13e87ad234e0e1c615835b18ee336a3d6c40d06821eb2a61c31d05a60ffcabc93bd0f021ea4949831c98ef106c63b51a7881a10dca8a91a701d603cc2e485cf111e51e401a520daa364834ac2437f83be0dfa919ce1724654ef69de8d28a8070d0492b53bd863a0b4c2068771087251e4a61822923864ef419d8fd314f609f48dd954701e619e46bc86ef0dc54ef6a6181a1063a10e43b88229235e46c41ff93bd04ba2ffc223885311de500aa61c31d05a60ffca61957986763f4c5ea91bb0db655de06c877d29db47446a454c3863a530c994841519b5530e1ff844710a60c749de8bd524af23bc3f08d490efa036436d9256a80709f4a6153bd86820c72998c6f9280548ce70a91b0863b0c7463e4bcf91de1f848d693c312f305f43889428863b0c741d583ff29da106c223885311de1ea44bc9515213e0b943a8954692f353b420d83ab07fe111c42891831b96214c47793bd0ea2))) (q (ReplayFast.packedGroup 6 0xee407b828d18d61fcc413831b18f931ae6a28c6b21ea33b2a44ccfd06760084b388b8c96bb2cdc8f98b5c971b2e343f088532ce9491e1e083a899fb0f5c66ec409069a529265cc6db05f52f5e20e94888eab182c32c87550de648e21ebc3d72c5252745eb825d185a33f40108cb9248e33741df9632a48f33f420c8341004232e4169829d1b2a03dcb1996611002094412585f9037a491ab54d1cf10a559ce386855506cd58a61eb949d2c5259cab18c4272c610d8e1b183b4ace700843d490af196e30acb3996a786820a742188750a76b17249da56a586820a7421891d2ac4b106cb12569b89aa030ab3dcf81214a0504847556d86ae55b2b32d69f0f113eae7d5814102863c727d5cfab027a3d9aab6c3bf2ad958a612e83d68ecf1ca43b343658ee60d941fb55fd8056007407a55fb805603d2a61d18311f648328eac71b03124752a4ec32307ad2db62008d45293a2db25f9c5450a4d2e36200949d16f52df6372878287af34a463e8b7d07ae18fc010833d171a2e9c5f983fd29852e361eb833d16fa18fc1fd95fb29862e32afdc63f07f60cf421f87a9088e5a9442943d79a52591c5be8c7d19f62f541a68409080257ecb148d49235a03641eb95fcac531fcc8c195fd9b9630aaac8c3fd2b212df6b488b7d2bfa58a2b2dd1ad278605f4b3d5629804230ec62b8c4b077e2e741fe83ab2cb557f65be9691004259945eb8cdd197233f41df87a907fa57f419e844110a61f848d688ef2c524f0c38883770ede0ae48835665ad221ea4b32558f99b60efcac75665ad362df419e95fd00422f5465b83fd088e214c477885107fa088c66d8357077e0f549e1872b2cc95a960108cb72cc242bab4dd69119f5570eb2b91d129e52df6b48802116fa570c5eb8c7f197233f4b14c33d2c525a6c999569f880a5a7ab51c3c52bea3a72b50c27f016a0b22ae1cb7d2b855a7e47f89052637598498d569d8ea61db2ae1d6910042570c5ce8c3b18ae10041d582912c525a6eb308852ab875a4401096992c52570c65b5699875633ea5bed69100420cec3d4969b17ae31fc65c8cfd080647cc42987e111de59848d68e9d278605f45be837703ba5a62b4dd6910f5259bcb4887a9067600840ee969d173a30ec62b84010836111c42987e111de5984b4d569d804232dcb48833b2d3a570e5ea8cfb2cc2570ab4ec1dd2d221ea419d8bd519f610048f988530fc223bcb4dd1ad278605f41bb9699a20e0adc10e566fad2259bab38d671196d5a5e02680f4ad2b18f437d5693885a113ab48c34d2d1f10b48e5568d838a4aa2b45c361076d5a2639b8890ad0f34a46f78d22ad0b460c47d95852a3603dcb424d258bf23492b42c6e5067159c6b388cfa865348bc19492faab6710d4ad956838d3e1962b40c3db076d59fe02d82c4abfb57f4625842118fd59f614e91c6acf31b1c163553188620a741a39679100e240c713951b0e561b94a985679868e109c2fd9585049e03dc0de96791b2959ee3889188acf30fac6fa5661880a5982b3bc3611be959d62248cfaace7336c1df8cfaace30f145bd566fac8e2dec67d83c5215d4aa62108737255237ba3dec18103161ef2b36c2a5065d59ae8c188fb277a0fac90643d385a6473c47f880124190c7e0c187ee86370c7c1e9831aacd3093c2c5878687af10141118801100e23bc3be93c30db60dbc17e82cb07ad599e33b82faaccb1c443b4566383ca4412b30c7e111de46b4b2fc37527855976448956b0881596e62b93df0882214c3f08c6aacb30ddc9e156578802063c8d654ff831e53fab2ac8532ca7105422251cf880a1f8447791cea41b109c9065651809e06c2940c41f2501473e6a491cf0ef9593e1b780d90db6211c16582fcac9b1caca7c564b8d3a1d6a3fbc7f710720de2a68c1cf0bf20ea4a68824eac934f0c47b87fb1d39591e0108cb6ac8b1c8c32c5409880a50246a45643805a007c07a564188d2118c2ba405780ae01541c3563f82723cca99ac6ef266958f629784950a8958ee368852eac730e2c02d83889bcf10846f387f2ac6f17ec213824eac6b109c6f35585884e5612b19c7a9215d58c62229185252558be20391d6ac5b12547e9c6051fa558ae37280f7066558a63d4912e851706ac145838cac4f021c1995625aafe1e22b11c2d92a2d5886136826b0661587ea8d84270bf6527ab0ec35b0e4a1c8491048618eea218237bc6f10dee1962b0cc8fb2c32586e372951aac33107c112918311f656141d080f7108e0b2c19a561783da079c01a561581b2545a1d0c4210bf6389c1d0824eac2715542f254bf8a5614a427894beaaef10ccabb560d8e4e17acb0653bd8bf6109c8c188fb2779543e21a950eac230e1c340838aac1f02240fd529186b64a42a61d4c3052158360d79188ac170b04164807d240d53f636282c48523106c223428f85220a3ca7e5609810207d21eac41d11f620ec1ea8846ac0f1e8c18e5605885e1e8ca885603a356111ab00d1ab278557fe216918aabfb10742128cdc905718348cc4319900220143e9882b063150263fe9408abf7108c2128c2cabf31fcc21291831b9557de12e8c2aabeb1fd422255f38a8a4352af8c2d306820be2af7d0d10aba42caaf6c7dd029957ae9598019253957a60ed93e6abcf03dc0a455e587fa578e0c291aca98746146e55455881a0a1cad64f4b881a) (q (ReplayFast.packedGroup 6 0x10ac8f756cd80be5b32b71ca890b6e2ad29eed6cb27b90e2e20787ad07160e24134922aadc30ffcabe56dfa55a16729cac26927292ace35592ad156558fe134963e849b17d43e2824cadbb120c00f8658a91b523440051d986ba4762b6dc419088d5b6607a8f1aadaf3ee409b813b1e755b5600d801902595b4e305933908764db412d53bb881a4eeab1fc26b057d4e6e33d847e9ed719ec9cd4f1b9ed63c6c7c281311e753c6e09a81391e3547f68fe824e9ed73f047b5813f1e3d3ee67dc963f2129242e3b8835b12155b4603885e2ad9f06940ca92caad9b103402c805d071d5b2eb658f85027a3ceab65c14102863c6a9eed09527ba3ccab64c1df0b3d5b1e04080832b9d4fe68e193f907ed5b16187830b21115b0e4278614ad830f8c91c56bf87fe1112b5ec7112c070ffcb0195b4ad7717d420c96b98c2a47f412856b78bb614bab5ac5b715e956ee13e95baa41b23ec8c182d3068a10c490656b38bd639bab37c0bb0d8259bab58d65724f24a02b22c11b2ab90c46211822506211c7e38f9644ad5f10cc6ce4c2d8836106461656ad82364beab55c1a7044132e620287e111de35243be80d919713666306842d1b315a66b4c84568623460c41d884704960c441d254f5853a53d2b4cc35306362c22aa2c6791ee35514371497788ee15d23abc1e1054a0ee218dc97706760c6c3ab91f12d32102c7b856878346091ab37c2a3058d493620f924c9d5b17ac7565549813a203492d54898bd60912017cced005e196292cc07924b2030a6c6c29d278236525ffc087240d25de3ab91f112ee1d5cb378d8d0c1652243cb879b08260084aa48cdb19f630ac5ff83ff215a11047dd88511f9a460c84083a3049525de6c68976aceb151429444d3acd6134aa44c7570e9655246c68cdb1a4652240e78c2aa91359bcaa48cdb0e560084a445609acd65822b37c31b0eae102c21784529b1b59bc18d875714f608a4208843b0ee2470c6c655ad84fe56b2a7ec0f3033e08fa18ec43b063a0cdc0fd548999f60ffca444175875a05d2a44ccfb196e466620a94889b1b10ec8a4827f1b1a1d0c3079199245e4bec7e6843b22921d2405a94fcace3013494e566b80560094096402f9a9a00bc096565d8a46145c27056598cfe1ca20bac1750e155526aa487568e171c2c1b354d186ae107ca6854838802520ab27c5cb25c9591e33c8728ac7b075cb3b444387fe0efca7991ab088558ce39394b2a553073c95455f783c601e410f43d3881210ac1a183d29c6f17ac20880f31c6d36de07f8db69b9710946e555e9886259aa88cc75303ed303618b911886f70fec1bd47579a5257a4606802117fe1d5aac7c05b05ed1d5e60695e92b1e0c6cafb8021196e336c1fd965310a2214c47d88ef2d0e53cc68f854d0eae30acb14c6051c9d1d5e0108cb729e6347c2f583fb14f629dc30484110efa1dec36d8711238246240cd8756abef0d04ac755e9ab1e303418d90af08620a7421f8021196e59c41fd95e905220cec3a895f6abd310c414e885110a623bca798d1f0346312c615877707d65a12625c1dd0435171661d83bf18950f5647d85c507a9563e8578c0d06360084ac78cb70756106c1fd844710a623bc8ff94f31a3d563e21f80212ce155ae1ff877caad31d142a9859ca93b0c141d253a3a59657a401a52698d5249a2926c803107e43d61ab83c12ad133f631e867d2c1533de302963d2009330e00d802b036d3036a5a8cfa8eef10c414e84270bf637d43bb83b4971b1d4c3b44b5d8e0a1ca2413c40b24ed0f5e1e2924d1d390c6e1eb8cfd0636209c37c8b5d265200845c68bff99b60efc65b4b8da7462ffc1ff844510a2460c6158cdb2502348a5aed329068200846498bb9181a330c37c841f06ae10e49d191d319ee0a3494081cf1002200cb30883f074922461ab84152ca655ac1d3482787ae4cc418d463f8dca5a9218dcbd52c8e0c6c41388910c7e0fe41d58b5c8637008465b83d70c1e0c6c8cc882707f233f467d83ab27be2d7622388530fc223bcb30908f05c62cde8368829acb246b218dc82707b20f6c67e83d7063633f4b4c8b5c86374bec07b874d26720ed4372828d06360eac414431bad320c6a414c31b171a43d41e28b368637315c18d8b8d2cc220a2a44c3bf2cb9209e4138bd4a5ef0a0416048279122209c0108cb718fa0cf420b83fd088e214c47787e110a2088c6a491ad2786593c3be51f7a5ee0bda676c02d004e04b23aac4350c161d543769238904f209c5ea4ccf8e964c12413c021196e209c67e833b2b1e33ea413c021196e10141eb84350446209c19d88910c7e111cb51885110a61f8447796611a9246b43be93c301b2037c36d871906de211c16582ff056e0ae479a90a7026204fc474860b1f7647dc5b6c74d2471224667e8cfa904f2f540108cb719fa209c200822306762db444894891a9246b406c8cfb27be111c428885311de1df49e186db0e220dbc42382cb05fe0ae43b5489188020cec395949d1a8a35248d680d902fa333c67693df06ae1004111833b088e2144429883b108e23bc44882cb0efa06f436d821d056e0bfaa4ec40129131f84429948918ae4f7c2235489a3e633ea5b6c33b16bb33f45b687e110a62d74a44916d19f5522662591f3198531ae1df8440904f008465b83d719fa1d3499c86e508020ceca4481dd158e) (ReplayFast.packedGroup 6 0x1dcc13484630d061962237c6650aba13f42374f5f8616148c6d74f4f88ca3a0c75e877507e617843b983f50bae0fa42e783ef04d21a0c26892690cb23c3c1da86a5073a0cc4785830d18853d26345868d1cf53cb677695c11dcd3c8e75f95c11d753c767758ed109523542736d19506551f36036830b0f9939ae33f97329aab102c11f466b8aba19ac38e48d38b0e1a5439f47cd8d1a1f32445c5092221218e20c83fb06ae11041888850908710642fa8814872b1dc41ca484190a618c63f088ef03764f0a317c603085a096a287c047280d0986469888a800b1d840028261056a4232130c26109421d84431850e8b275d1cba58f628a1f1d843af974304c20014ba397490a1e12fc7a3450fa2be44947af9153055e0acc289910d22663f7c01e9463101a502a002c76104c242fc3b084a1094a00149b690c8800b1d8425f80050a1e0aec7a340058ec21d7cba18261000a129425f828d22c645a48338f690a260e6c15e93ef1fca44ec288875306160ccc626450f8ec25d0c13084a50aba143c889905f06e618ba287c7610ebe5d0c13080050aba19ac25f850f00960dcca05862f101620448328f2d2326235c28982bd0e3a3ecc82786310a95143e3b0875f2e860984002828d1cda411c73590731e920e6c10585130a1e0af49f78fd521f614443a98593061614241998c470bca2cbc2f380bb19ed001625085312e925d0415d82b527de4db42c08843096e457c886914520ba21041cd807104161f9c0029464908712dc8924261ae861d7c3b082611086355425084ab098a3c8c7b68f4f26da3c727a7c2bb055e3d3a791d161056a449a78ec923098a3d24a0783732dd601747914d55894245a489582b5055e0acc8b08f672aa641cc89b936d281e084ca058f1d00b2204c0328fab2865210e130876110864352317c20b0c5d210e3b0884309564322421c7610ebe09847b68d550942210c262921d20e5210e49187610ebe09847b68d55094248747a4462f87360f1c4208843232618ba7b6d169098a248c7b44d558ec20984250936d1aaa3c72421c8431082234c8c9973e9e3b419426289231e5935563af86c509425d0c78e839b1aa93c76b7584829aab5d0c25086c50ec23c749f78d5509053c8e791821d168d3c76ba183730ea632226aac03700ba3c8ca324941803e120a130c4a12e9a1d7c34e89232802006402e805f04c2127c14682bf01225ccc1a7854484c35d344918f1d0942144c9b694132e861d7c34e876100325bac02e805f093e3c8c10e80912e6615147b68f4f225a412c7ec900f21f201941ba816904c225046aa4f6d8566057278ed74d0a2612849b694132e861d7c3b08fad1ef23db4491820b00d63c74ba78fa5055e0acca078fa31f4e017409b8f971ee55d3ea0987612e861284ba6936d1ef2082c3af8fad0736500401b805f28ca3e8aba6ce5b2e9a1d8425990c8ae9b1d847a3524fa49e4c928b0d74d096613148b0574d9ece12ac7b14f23842608447915741ae82458425b9152ae9712fc8a948cd861e1a4c14c88cd1f255d26ba48f5f096e3d9aba4c4c5097e456aba3c4a509663d7aba0c48909565d02ba2c03d01355d0e3b090aea5171a649455741a2b612948b05145a28a457c886905d224a082c1cd8373078d5cfe38e863127054a26944827888eb012c23a501586ee4052b9ec04b04f15cee21d825aaa4f106c2fb95272de95c26b8494f8ae73179c2ba57378bfa5302b9ad73515f214cc57f57358a7214dc6804f5796e62dec2da8b66879317cc1e4486390c6084c25f914490c73d7c7ab84a504163d8c9b68f2c88eb218c23a5113a226129488657338bce46221c7c40d04fa0e3a9bcd5730dc61dd49bc52799bf249e412757319d3a49e46d3568d86ae5a32b97c53d24a95cb62f983ff0c2a226c44e88fb11de53e43bd872b0e221daaa59c35b29655cae1a6840929ed588e20091acac43237439f553590b611229e8c5eb2a693bbe01e8eee9c9b107c9e84e33881e38ca378c5e71c991156204845487e3048cb1142db8de20b6a1efc3f100061b6c1ef82fcaaa700f4839481780ea205a6bcd6211af13e7e2fd955299c702047cf4b57ae56338c2db8b56ae5716ec2da8b5aae531084620571d87fa5c721b2c22d06c9375e3398dd6ae4f1d4c2ce4e2f882e38bab92c41b082e10546275723a32e0e1ab90c1e526a55c7e0d28287070d5c76afa8238a3b306548ec571b8be617d42f88c28ae3319fc91657178be617d455d57158832369a8bfce0d1a920fac8bf526588324992b89c30f2b09524e07f9492ad6f18142cf45d38ba65adab88c089093d47f68fe8614ade71ab432c56d78bea1fcc3f09183113a094409d8614ad6b5bccb5a4fb99f725b5c78f81431f815c3e16e86d8ad9b5b34240570d8be62052b85c5db0b9a15e2b84d6c312050f261e48614ae0f33a42da8cf4ae0b0f8c1ec8388a68b4d1429757038a063e122bec7270af905ce0b981b2adef09a4b7b5453881a0be4a2982fcae03161c24656ff8bae17842925337881e4cda948c22b25215ad6b5a8a92adfb1f14ac256fb8be61852b7cc3fd04715bde13682f8adeb0ffc14856f38b7616d454b4b23964616ec60256f1952216dc57556ef8db6000a8ecc55523b15bb690e847f0fca19fc1c656eb850601741c656e9977a33c40708af0adcf106cb0156e58852))))) (q (q (q (ReplayFast.packedGroup 6 0x4c409f8daf1dfa144c28b86ae8d6b134c2f1884505ce237c742865d09921ad246fc689108a4a548c988b326060b9c71a46b58d121ad44fb806711bd27de45c87cf11661f9c6f6839f040e162c97f4845857211bc6a88d411a664bf48c988b3103a21dc1ce868d0d6a18ac2c5873e8bc7134c15c846f108a178c6a88d411a66357434688cf0d52464c7b188b324a2351a2f1c4650eea17841fa85d70b9e09a42f18e831bda3a4403282070d5249a47b186811cee3a346d58d868bc7178c3548f0f1c16233c103881f0f9e13244fb4d878982508a2f1c06708ca1dd43b982691ec6196432d86811b0e377c34680670bc61ae46fb8e091b37366c45a4ddf9b0e380c7688f0d040e00fc9b84dab8f96366e8f68e789b0f132425f8ed0908b134c15c83ef07d20ecc23788451ec623347938dab1b0e35446a090251a8d361e6d58d9b1b0d36ae3b987711c06382c6fd8df71e921d6c2c08493261256f26cdc39b040e366c44a88cf1dd5366e3b98771103a207c3f587cf25fe02742c0803f0eb63b7a6c3ce831bda39ec73b82070cc25132422c46f09a60ae434288451d0635046f68e7b096a3c2410384b51d3235be1728d6e98934f5c77488b2908b11bc26982b9108a1a8c7878d5d1c163bdc25a88cf040e207c51fc7cf13ef3a641728d86908b11bc79384d305720fbc1f483b3108a0e6c6998e031bf612d49d08a3e908b175c2ee859f0d0a4e3c8c988b3057227dc2378eeb1de221142648d4a93ef1a149c7919311660ae423789f7147f34cc7018e07096a21124fbc58919b1134e23782c70d8209a41f783e9076611bc163867709a61dd43b98f630cb2119446686c70bae177423285a707de0fa41d9877113ee28d451f87371d8a3a441cd8e0a919b23346a384b31d91233625284bf1a95134e3ba87730bae1dc434e875b2aea1962237c7750bc20fd42eb85cf04d20ab415b846f09a6366c6248dab08ca1aa49348f630cfa36e428888cc9b9f01b47bb48cd897a130c6fb8e771d2e3b4c76b8ecd00e21b2428988cd1b4936ae1f783e907660fcc3b985d70ee217742cf875b0d460cc46de84b11d3639ec6fd8ef1073636aa6dec4b11d6d31266cd84d308de0ab415d8c491e9212842d284b1283a3adc73d8dfb1dee162c97593e91bb131261568d9b08de128415b85d70bba01fc2d093d9189136e625e84c31d9931261f983e90662175c2ee85a107de0ecc70b8e1d1c8237947098e39073a162c1868c489b63130c7164d9b9b3611bc26984bd1c45366e1f982b7055a366c7b186a508de1284341936d09a60f842618db12b824d0c17e4db187e60fa419883ef076a3c1c74f8e7f1d763c0c1ce8dab861a31326cdc46f11e2134a6c7c74f0b3923c62588e288b4b12c425e8ec88a97570478844d3857638c2237c2bb08de152c2698eea8a9711bc15d8f67055a15c474144d388de0aec7b391931d7a0ab474182b71d46134c70187730ee216946d7830b00da152c14a80a10d0a0e4c6d88f0e8b4b0aec15682b708de3a8c7a784651ece464c75e8e830eea0fcc2f083f50bae0fa42e782690a460cc47858693061a0a5c2d2839d24d23c3a2d2ced10b9e17743408f0d0aea157463944d380e222541cd93071dd60a547af8f0a88df3d9c92e9193056e0ab41f483ef1b9e1aec45a91ed09a60ecc478868d270211bc0389383260e36847608f990a463ada237c7730bae1dc42ee8df31b1e1694705846f1bf6167c03a875b260e1a8c703446f8eea17841fa85d70b9e09a423286a924d23d8c33e86811bee3814704846f0a2637fa2d2c39d26820a5c6fd830d0a46381a269c2ad0d7622d48f684d30d0a1a342d28f4889a70ab415b8f671b9e464c3b9877109a623c49c0938f0726366c6d58db58d5236c62cd875a9b5749748c99307271e0e4c3b987711b561d6c351928f1de136ae2c084931c51366e7b39193260e366c6d08ec10a4615c475b4d9b9ece464c983925d014236f478b8523251e3bda478c2ad1c251696156846500a21dd43b985cf0bba09a47b186591cee1a041428e8d1cea373410b816f1cb9134e15d82ad056e3d9c6e786bb116a47b48c987750bc21dcc1fa85d70b9e1dc4134800109a623c423286a90b364db49348f630eb61a041c98d9b1cee16947464d9ba7020a5c1868d9b1b4a16946dc4d9bacba38e2478c2ad11e1134e15684d311e338a403a8e1289a70ab42698e131c3a0e7472044d388ca0fbc1f482ad076a0adc7b38dcf23261dd41f9877304d2134c19788f11b364e041868db50d4a3d8c32c8da50cfa14448ee8db109fa36aa6cdc4650eea1dcc1348d9b061e3a243528f630cb239dc33e851123ba3a1427e8e7e91e30a5c6218d9b09aa02fc73f813b1579134e1568f672326134c14b8e1289a70ab470982ad056e3d9c6e7830d07de0fa41da85dd09a61344972852310ca3b5c9dc8dde89a70aec156830307de0fa41da846500a21dd43b982690ed61a0432c8465093623c405d914909a5373e8c983e907de39c4749868d119e37c435d88b523da3a941da8eaf073a02849928e9b1b9e3a5c2688cc89b9f000402893b9242616946e785591d560e1410b92b69d4b464c74986bb116a47b44678df124ba1dd42f083f50bae173c134928f1d361194354936d24d23d8c26a867d0d023a5c74f8ea508de3aaa7b3c8b305761aec7184f638eea) (q (ReplayFast.packedGroup 6 0x158e744846308ca42c42b18df7096242d2744c563094a158c73cc4651bee12f48614df788ca37dc73c90c90ec6001486290c721461bf425f8f39057641c41b98d7a9cf312946fbc46508c642fc8588763000a42ec85e90a10dfa1a542598f37056a420c03a839d1bee4e3a71cc4ab216138b637e8d7a9bef207443b88d29bdb37dc6fc4daf9d0a576a2e1c26504ce1f4a2b1c5c31b5e297c6f685631c5937ee1ad8e0c9a570d3c13e82fa94af11942348d2a8ac7158c2e18a57113a1f844778d490a06560a52bce390c2a17cc2f885ef08ca11a4536859d0e962a122b1ce390ac618542f78a568ac7170c231889d0ac637ec52245c39c7228ec6d58e790a7e38b42e18a5094af119423486150be217cc5248d2b14ad170e49995db01c21fe43f0887d113a14142e186149d0b0384a424e8388ca118c738c6c7018213926d5ce711b56118c30b86191c4638848da4e7f82fa37e273cce391ce3118c8594e399c7228ea72ec41b088938e6298846308ca38d636384e09c5b194432586430caa5032705c501216d381e53685a914bd380e29b8a6d126616c405e89609bff10143f088ef246635226fdc7e111de4c046fc4df7a3a2560a2b1c7e111de37e42b193c29bdb118c23485e71bda15dc6f8c71102fa51aa6f6c46308d25ce26efc6db01b236d6a7695829b5f15742af946a9b57118c85f4d9b8cd255226c0d3cf0972476a6bdc66d00964a2433540978262025a103c0630272131c04d406580ca081a6b7c069007a49ea103c03d040e02726b2c4ff283d011633380449abf357c816858b218d357e2c48587206935466a88ff30aba3ff26a8c5610abe42ea6a7c577299e15e269cc66924b534b669690cb09624302696c4c30956430a4fbc6cf2d2a1b8a474c405237a560a446c61d0f5111c60379388808b011423847d584162232357c8b324ba1a063458ec688df01a401d820d013903963ba8771064a4452008c8d111aa229c3ea801101c9028623780a1055e1a0469686ad1ec61abc25e84bf1aa11abe6a384c91da11a0669686af11d20284157826914121a044fb4d3380ca081c6c349f79c6227dc71e4d2f8a223c5251fd3e3013d1abe71186af014209a451f4d2d8d5e38a251fc6831c5228263ba877308ca5bca4fbcd9b0d751abe2378d390d5e02841578e3091d71dcc3b886ab07621d6a474c46f1a7123362618d4e90bf1aec250921c8cbb144476b45e3810248ea050c5e3014238c22f1c6c104d219dc269865d1c3a11bc3ba87731ec619642f18ec9007e233442f87611df1217e73d8ef70d7b4a5435ac81f0f9e3bca2f1c5e309521b1c51d45e38bc63b7c3b08ee28bc7178c73b465d8142387423782691aa219dc36087750ee6196432e8d5d0ec2357a32ecd410bc70fa41f7872b073a0ed450444d38eea1dcc232968281433874269846f0d620b1c32e85e31a82351c95d8d4b014201b4697868d08de1ad42898d4e8d6b11bc7ce82e51a59028623792bb1a961a343b98771289222cc8c980a1271e35741c98db48bc7178c357c4b50d7612d403493a08bc7197423786b1058e387426982690bc639dc033868d0d5e4a548c988b326060b9c76946af9d921dcc3b88edf0d5e166c354936d0cb61d6c25083930535178e260885f1c3a1ad426086610bc61f3c45c944b0d79237e1098d868bc700fc70e86b50bc61af673c8e8c8d6b130433087730d021ad434486b9116a47b4996855904fa1ca235ac681098219843ba85e10ee60fd42eb85cf04d21af4232865924d21a1435c88b5117247b43e7932d0d6a15641c287288d7b1304330803f1cf6512c45c87cf0bc51ad67488de300ce08346c346af8eea17841fa85d70b9e3b7c764846524d1197670e846f0d620b1c35786b50d7a12d432e88df00724f8c77946bd8d7a15cca1648df88de1ac416388df0cbe0b946c148df9c3a11bc35882c70d5e1ad432e84b52579197632e80391add1976173865c8d7b12d403486bd1b9a4f8c9c346bd8426237c17286bc8cbb3a14109865d11d1237e25a931e8d7b00e401d8d648d6b1abc23786bd1a811abe7b186850d06118c23786b1058e38743ba85e107ea175c1f485cf0ee20fbc13486af1a82352c13192690d4a0ed46ae8d57073a0b9c66f8a071aa619743649303116a4cbc396849b19b11abe23786b1058e1abc35a82e71dd91ad63578e1d08de1ac4163868308c61dd42f083f50bae173c134926905ce3a1486f8067099223aa357ce1d08de1ac416386b51ec6175c341826908c6173c3ba85e107ea49a432e868511be1abc70948df9ec61a142648213261a28fc45c46b59c3a11bc35882c70d6a22e43e784c904263a641728d7a8d6b3d8c34293028d5f22ec94a45e389923bca269c46f09a60ae42f18d431ce63af46f980670d1a1abc76286b511be3acc9ed88b90f9e08246c348df88de350c15c8ebd0d6a019c3ba85e107ea175c2e7826908c61a0c9348eb7274211bc6a182b91d7a1ad434682e7261a3afa422c03b12491ad626084b51d663adc3548f628d5f134c15c85e31d7a39cc6f992fd232622cc34682e726063afa238c50308e1178e26982b908de1dd43b982690bc61cac42286b51d06380c0339295040e207c3e788df1da200fc04e8f1d08ca0a04357865891bf0ae47419295103e1f3c103872b1ec61abe15c8e8300ce0b946c08039012e) (ReplayFast.packedGroup 6 0x1af67618e8d0d7a3c624e9ce8d06e6517c4e98e770cea134a52fce1d007a297c77a8e7b14db502c4068ef294bf00f40348eef0f961f2490d925d28164c643b08f18914338c43b18e468d3f1a7c2598e288d3f38c451a8e4705661d8436287730d3e1dd46a691b90b021d8c70e8e131c7a22847204a359c6228d452f4a659d660dcc76d4a5f8ee61dd4014963f141928d67188e4701420f841f78a350ec60e2251ace471c62396c3b18a350bba173c2ba8e231c7a157464c89d9094a38a436284d294af0f0cb184a3586d21d8c50e804f0b9e17743b08a35042e05bc0db8e5b0ae928d63b182b5014228d45158e0e946b17742eb85a107de0fa41db8df31ce63b141d18a338b163362515c3731c7928760508a1d1ca239941ba8dc8943b37841b983771ba528665c48bed2b863052506c6c126bd27a60508e6906e2378a446c07b0186056c1a9888c93a3019cba249cb807a496a4d7c0a10cc6197c73248cd899223324d4c5cf0bba4fd24c1c0a107e60f8417b93a914a125c60508e0e92db19fc504496782b24b624b0c13326c5254e027807b042e030a4a7c41907fa08e43f096d7234d252e1e28fa6921b091c2bb857900b2533a3d7d333230a372a32ac02905fa0be4067921080af00a421882d306b646c4a3c822f07be015c01a96c72cd9190e1f583dd070d17be01480ed2749158e07381b08a4b00a433e95a882cf00a40b3890c88cf00749774465867657a2231c5312d8500a678a8a330ac637dc014846512e2295c231898288cb119c7ea802914ae259c4a784638d8e119423184e10a625cb2233c4670e2200a452b872712ce17ccada88ed11f653e47528e0688cf1c4411486430caa1ca42f5896114ae00a4ada88ed11ee23e447d884f10b63c5c23385ef0be629cc7498a0c88cf00a46fb846508c6185429884671c6a28d2233cef70a4900a62b18029129625b42d885b714ae287450c8a2b2c1a3f542f989d10e22100c3bd88ed11ee460c42784670c2914967b68a8488cf254c23284670a621494302860d0f5d259e4b385b714c9264608c843712ff0b4c1a283348ca30fec328493386760cd23d7c029129628ac4c88fe7143919461e284448c971d4ca9b458f8c1213fa234c08f059106be1fe8e5c806703dc81240298f5e29ec0148a57150900a6b4889a9084e1ebc53d85f5006600a41a8895308ca1854296889b230623ec128824f1c4e03dc0de872b08b2272c187939914da163c84940338052254c23285310c4a39bc4bf402992fe00a43d78a7b12663eb44d789530ca2192c32184670caa08a4019802f19ee185444e88ef08d227a40d78a5f0f5e29ec2d48a6c88d3100ca79877b14be1c447ea40338812254c328864300661954215834305a61b8c52283f72d4a36141b340298f5e29ec52b80290f5e24cc53d4029950a1ebc53d85f31cf2185444d88fb00520c8c4e540298f5e29ec2f9842d08121194019802908d210943c3872b0c1a096c1a694f70b3a07ea73cc7af12a639e482586510c96190c23286552d2200bc74185289fb710a4a024e798812475c32580291cf130367ed8c0d2271412e215834323a5411e84590e3062e3f22812d6c52131403e07882f69df317cc77c494f9bee253a7f3c4271b4d3a0e741854494e717cc2f88a729f13530c9054e39881653da528c3f314a128ce3d78a7a929f28cc2db894e8f0717cc3c144ff823238e227ec4ff09fa3e227f2c0f701b205827efc417088d3b5e20494949c0742ccb8190cc94a3028417c4a49817a058a11ac17d01b208d24d7c5f30bea26ba522c0a107e60f841a182f89477102c8eb499786863b5a4a9c6e51f5a194432586fb12fe28ec12e87af14f6119423384631fbe17cc5288903100e213c4a986150a6224cc271811d1c06181429349538f5e29ec2f9846508c611a44cb8427049e06f4b5b8a491b4e254c9e885a914893f7e7d68a8494a3546c4d44933926614dc5284fd58bd659027d9c40b089d3eb63d78a5714f53eae08c92fa94af295c78a89610b6229b27d3d715230a55f251ac94f0b6228d27d2c3fd10853e8e1ff88428afb10bc2be4fa18f4651f22bec7a32a090c7618e973a835f06bc2be4f9788760cda7bcd1eb1d39114621a874d2d0211426dbc4231b6d3dde393926e9ee70a741604f6d8ee24d827b4c71b1ff93d9e0e08fe68afb118c23485eb0af93d8e20394dc9ebf10ecaad4dc786b610d46e34f4fa1463cd425a90a69e9312a479e4f278c125b2278ec0bd04411fd63fa91ac9e2f0ffc7504f159d0628ea2afd0bf0abe4002787c89d1e1b23bca794f0b8a6e2052784c4351f413c0e3d487689df314dc30a4ef7a9f23a963958ea49dd717cca7c4ee98a2e188a771c34323c528ee6fb8a3a9daf10ac9354e79ae56481a6fbced7096239e42318df721693b5e2318e7908ca42c273cc4a51cf13b263018ec78bd2187a75ec5c908953abe34393029d57181c2f24d8d869204746c64ea588ca11a481e4a578c0e295a751c39d249d3a7e2528f369d3717d420f91fc9d27119423497269d1322c4856497f8ac625fa71cc43723151ebe2b187af0bd225fa3d7c7af24a936ae2f492548f5f14f451d846508c636ac74487af1c713a262328e29094e37dc7184e399c723a242328df71a593a2623384690c2e18642f24e399b56119425290c89b5736ac23284631c71))) (q (ReplayFast.packedGroup 6 0xa41ca49718052497a084c029021125b601491a2920f00a472448f1805235e2475c0291a61233601495a8919700a46ed48c3805248823a3c0290e8d225e0149564834f00a40d34741805247ea35ec02929d51aae01494d28d3f00a4671468980524a6232cc0290cb100d601480348d0b1a340338663007a1a149c78689013a0f04990944a8d13198c96046858d1a198c9ce45d7a88e27422d2c6071ac50046008871c8b0f014c26884828ac704e493844d3828628fa249c74128810fbe1f78e9f1e710fbe25f84b321610396029848080c31694344826b00c2282433f80a107de0f841c480e5193e09ac504867f0d7a25c2030c0290b4a0394344826b09a61ac405087750bc21dcc2eb85cf0bba158c9f5868b0b0e1a141b4869f0d56196444b865b143a4b3402e88b324ba3e6469f84931bd234f4030806f255a0ec40b782171b2e506c901469f8bba178405085d70b9e4fac2c38e510ee61dac33f91970e5237242ac8211120e16fa342c6890ac617742f080a10bae173c9f5858709a6169407286b107c20fbc342872b0b3a326cb91876a8d0b00a434485630bba178405085d70b9e4fac2c384d301ca09ac3ba87731cd21aac32c865b0919161e05085810b0e162473488eb1bd1158e01484d30d121694072826b01421dd43b983e10bae1dc41f785dd0cc6158c33f91970cb20e1c34286ab0d72167445a921b0d3e328464d82790546011c64187371bc51a7e01484d30cc61a2407287730eea09ac2d285630cfe19648cb86ab0d3e5c0475b83711bb11a7e4f48ec48ac700a426986890b4a09ac35887750ee6158c33d86590d561daa2b1c4d30cc61a2407286b10ac63afc7768f110d164b341b988b51166486c92e876b04f23e640008e0509261604475456381420fbc1f0838909a6198c34485a501ca230c34f8a1d0d164b3402e88b5116622e490d925d0f9e4f147cc8e1d005209ac1b98eef1b0638246ad808702de085c01a85630185230e05083ef07c20e240728c9e914305bc10b804f151516962d289708cbb04ec08345a581ca134c35d88b524360cac711454ba4360caa072c68909a6391c05083f307c20fa41f7854b0e220e2446580e51b72169428984c9097a351c72a865d1b4a0ac41b98e97241e0c3c61e40e59c8e134c07286888d5b1a1c90f930281cb152c38880a10cbe132425884c30d5a39644508d4b1dce570477680e51de21a1c4d440e581ca260a356c4c90d6223c4356896d11991ab60458e570d5a02841f783e107e60fa43b885111186355a478c26b141219ec0458e570d5a132405083ef07c21ac41f983e90ee226bc6a988f11187014c158920f111a230a4d7c6870992232c2a580a10cbe25b469e837313534c0c45a921b04e925b6158898291971ac405083f307c20fa43b883ef1b7a232c26184bd00fe1ab472b82b11d763acc907888d00a6230e4d4960a8a9709ac2a58dbd1d8612f4504867f1d65152e264896d04d612c426184bd135e230c2a589d314123cb42d249d38cfe19e4769454b9e0a152c76d49af897a130c258826b135e282432e867f1a5e3c1232ec65d1b7126be01487750ee6169477a8ef10cfe4a0a461c4b101421a1c46185a51dea39648cb8dd92606487c92948c3898613244b6826b1412230c782867f1b71230e15886c90d0e144c98188b31186385c7c98d92935356c4061496d84d6356c25884bd1a9625b46a3468989a61ac405086890589232e2648d4291770efcb29468989a61ac405086890581223622785410f511a262698e470bae173c3b888bb119622343ae89af1d22373434493b91cee014c4d449af9c3a173c3b885d7119622344b88dc50d1a198c929821106e24ee4408921b246e22d41e3944b073a130c3ae8f071dbe570498190de9197384c70e8de5073601c476a8e2300a6465c4d448bb89a6391c05085d70b9e1dc44d788cb1ca2392c34689d3143a22346f488bb119d274e0508e511c96274c6f4820b07364bb24e9c0a11cca0fbc1f083890d6217842eb85cf0ee2177444685791b92158464c84b10ed64db49f548cb89a61ac472385d70b9e1dc4465888d143a1dac9b689d2911b013c10b888c93a7134c72388cb01420fbc1f08389193e175c2e787710b4a014c44682171351232e26988cb1c3a274c4d78e132da237924e9c07f0bae0fa46d8853102b6144412d84bd13a639cc7608eb31be63c8c3468071260622d4459921b23264f1414c8d7506060c5c9598da093a7384c6f2868d04160e6c9c1881d232648dc45983c714ca0dccae093031e2123c62618efe9197134c4788e291c3a384c4588de4914312c434f44d39c6228d415e84d28d7b28ac70e469f9dea0dcc75b44d39c62391c51a84d305661a7c3b18d5a8d3f35040508d3d1a861dd43b983e107d20fbc388837307121a7c3b08d5c8d3f00a4395839d076a273450644d39c6228d472382b301421a7c26988a10d7a3992269c0a11c9639441f983e907de131425f84b320e6395472c85130a2219d43b084d31b2e0ce473083b51cd20c5c1ce89b48d7b028472580671ca217842eb85cf0bba513c72a86750d7a4fac9a087611cd11af60508e4b1ca20fa41f7876109a60ed4734839d13e51a7e7188a351c8e0acc01e869f11421d8435e88cb1d8a29b474848cb807a297c3b086bd01420fbc1f083891c3a084c4e983731195) (q (ReplayFast.packedGroup 6 0x491a6ecc3bf29a136f605a827f057d36ce040808927553696011801901e9360eabd824e9aa73ddc90e959c835306a4b994d3f81c25c723ccd48b0e511e5e20c833d0f32524a355c43726f514963d086010e961e5ca8186230b963692235c41907fa23fc48189050fc2201c42d82392b0a04cc22344598836105c66f8fab18990cd63558cdb08b20cd42354365861e3f2a19ac33515c611642928b53017654ec66a871b0d56336c22c8dd9198a0d946268417066a2b8cb01833b02ba059407b811b0a6236ca292c6ab19b6378c2088459291111ae6449515266e378c5a94365866a2b8c08e83490d56336c1b280bf017633242dd8b5286cb11640ae433588b237646628a0508d60cec19e8c4d08220cd469f8c00866b0b4c17b827f07e204ac21b83350a4a0d946a9446b9bb233143558cdb1b063004668853708d6106c6de446b8d56336c6ec8cc507fe3f0c40a8cd90be6337c21d846b2ab62d4a235c6ab19b6376466285b719aa11ac19b4d839bb233143558cdb07fe35046684d6382364f9a6a5c4370232095a22cc4591802352c6ec8cc51ac60cf47024d639c0a33446ec8cc5082e116460080d90d56336c29b8d6325f603dc0a487df10ae49026b1cdd91ac6331222cc0d90d56336c6ec8cc50bea11640788ae3067a03fca4988050fbe37ac0a4445999a211647024d418a6e210a69fccd108b31aac66d8537189a17d46ec8cc508323e8c30a96bb0676226c07b8da911f6337c3c486e508b11aae6ec8cc5140a17a4a668ae31c0e337c3558b531a825cbc6648cd1082245dc6b180eb01e6112c6268d4d180234fc66c846b0b7233526a6c4371a991aae208824319aa381c66f8d83180217ec6ec8cc52a52322420d8a0529e623b48c1824f0d5606f4a654d839c0e337ca668ae31bb233149e38e0907b210dc8248d83189938263018a052b9a232a703c5e92a0537de72788509be703fc0de824a9bd33f4c29481bd0dca51b26a0c61f0c0617f46a04dd9a96a37dc6f98cdd19be377466a8dd9180237a4a8a91e51912172ca7988ed11f6389c2da872b0b5233249728cd89bd337a4702c0f115c537de3d38cda9be72d4c6f985e90bd6378c66d4df39bd239bc5714de99bca336c6f48deb8a6e33426f4cdd91802379466d85f50c2a226c8c19493147631326f2c7a7296937665028dc91bb2336a6f1c5b719a9372620585e9209237242254dd9885a102c5028dd919aa37863068ddba31657344834dd99bb216dc5a94dd98816090c7298cd50b5233626e9c55503d216826e6c5ff0b46168428885cb0c3537263178c151cc537161ff94d7088d36f620b8cdf266231326dcc4952d6d36ceb5d8c008a4b0b4c19791c10a4a0bda6d8c2d301d6048ca8b4da58a221672519c6010f4a10bc3cd4459989a116466282d3066a10dc600813b07fe17ec30a889b11f6389c395918322e206f409786111b4a28cc9cc8cf70a1243526d2c43f0a6e5aec42180f701fe0cec6268da91b4a337a6d4c6f923f1369630887810f5136861fe87f5035d365e3f088ef2cb515e60be87e11bf115d62bc95ab0ae911ae2f5846a9ac70cf466f841b07fe358c66d85f31e15358e66f87af180210442f491770896036407980eb1ac64f1a3e1c5350f85360e06c85310f5e300419e8425140a5bd442988570fc21f7c6a48149176203dcaae93e719b2076c7e188cb19b5358e29e8cc90a6228146a6842d198a0cf43e18b53032628fa3e1c0952dea1f0c0a6446b887e15342358b530346526c756875d0e464b7c6008d630f522f2c9ad941925c1358e2a686070f42358c2d08cdb11da06f46bcd18322e111aeb068c89078a15342358cdf0c0e1e843a58d6319b6168447688f9037a460c42d91710ca2300420b93390df23132235c54d07fe10fc3c0841b0f5211142fe885110a6393c4778c01278e11ac6bac7112b6911ae11485fd0a9a38742f284eb0a620ffc222885310f615d42358cd10a0a03648bb4d638a9a181c3a5859d2b6a1c448c485750ed606b4a074d5d8a9a4b923cbc6070f2d35066008b5319b2070c6a04d5b8836355e1fd96a29aa700d44d78ea89a9b180c9bd802904b5352e12e8c4c9a8f14f43114d418bf6109c12788010fc2350466a85ad2bca33645d88d438bfa3b1a6a0c5fb084e093c4038903230621441ff8e27088a1cac1e287690e4e322269fccdf0f4e34fc2d68cd49a7f3314b8a88071206389c39583ff1296322492486c70b66332269ec7e111de37e48d9877a9a6317a4a8c4d2f8de61bb432c4ce3807a019cae4938e9943502c37e880b11b61cfa64dc0b7015600d2641d3cb25c9305606780550051230e8c5888787b20912323c64706b6192431e88c290ff1d346f547e980c636ca382c6cf0d4a1962365c7050ace1ca229dc41b0bee221c2c84139a1a63f2409c8f44828b05143ee823882d705ac1cb83590fd2074a065c6cb019604ec27b853b09de21fa5f6cdf91b5235225e5c5fd277d00a6014918c951700a4b6e438b80520e2a542c02927751eb601487ac94f700a4b674a7380525aaa536c02927f12996014922a8e3f00a438f4a5f8052585a51fc029274528d60148bca8eab00a43aa4a2b8052577250ec0292c391bde01486f6941b00a499a49f3805252fa3a4c0290e9127a601495c493a700a48a449af80524e124d4c0292595260e014941a872b) (ReplayFast.packedGroup 6 0x38244e2463b8a6e29321dec317219d0ece49480ff0f810416135826d04de38448468e13287d00c638c87150c75007e4bd89e5003e00c40828201078a060c0d88ff0820b0ef44f2897b07fa09ac1348105076639947248963136a214c4df43b3886a38a2082c26b04de04143a689b2820b0ef44bd89e5063a0ff4732971b2d3e27344b189ab020a111422396610676200444e82510c2a39a409d83b2820b26acb8d8e6507fa09a4428885310b2460c3f088ef109e29f41289173105218540de80f702fa14c408249cd93ca25ec1de8e65063a10fc13489bf10a61ea44e649bfad3e3bac39583fd04d61114b3083b9100206f48b889a4877b27944bd8d8908660ef44df8eb30e5629bc4b1841b2d3e3baa537cd5b0b6229ba759c26b04de0ed24dfc74d137d3aa6ae893389b1309ac1378d88927f1c4449f4e7987fa111c73c96029d4b0ff440091831972214474fc33b088d3a5e3d08e93a45e39ee77492fa9cf31c44429857907190c7618e897a9ce7046c2a09310863b10fc18e8e05881a33b61378269181b0e246f88386966f1d4c9724a8b8e564b92530c74b1ab928561df89fb87fe4c8c3bd49d9abaa43aa4e7c601259d0f4672c83d123a9270e1ab91d4937f09ac13789b3886a0ed24ccd601088924e61158938930f0ff4afa95e492eb5614b15951a92ab17d4222971d10a2216406c9183109e094430a80f70a6205824a0c5fd0c3524fe0be973292731dc421d91c2926b23ec42383090f1124a62fa9492923b1b94606830f061a3f6248ac26d04de1024b7b96ef07ed243e2ff948a8eef0c743d389b3063a10243bb89098ca6191413682692c861b8c17f4777aa260c763bb81f7063a2474a588947139e191400f80310cae1ca40db893914290c7618e81f7127d0c763bb8645003e00c432b81b112121ca449489e5063a06240c18974863b009c0188ffd0e36270c3d0887f063a07d44fd8f67133124260fb87770bce540ca5889151212243c6ad8934927f17a4974892e927306247b4488b8bd25cba0fbc1f70c0608ac49c87a1127e18744c389bf00c21e8449f86530c9a191432b8a8b12aa222c4a049bf8eee009c0fb860312721e8449f861d0a6200c44df81fb27e6096c07b83d90826194c32286e304da09a4b7b82ff067603640a487df10ae490451149bf825e24e43d0893f03ee255432689870cae194c3228a8b00c21ddc00f8027018608ac0188433238610440d889d90af5261e49c87a12e5e24fe322801f090e179c2f4893e92ab1ddc00f8031036e25a44aa4941a9321d745e541f78c8a007c0fb84872e5e07dc322894083ef288c3bb89390f4225744df812f03ee17f43d087770ca6193400f8027006200b407a929b0bd2104422581b725c252642a6875d0b42480c73d8e050df633b41f48e8283ef07dc4c349bfa2ee26fa4ecc763272926fe49c87a1025e1ddc00f8027006206c449f85e70af65cbc3b189be927f00c43bb801f0362191432b893e937f030c9ca493f8e5224a46a8893e927324e44d9c5ff0bd21ddc00f803128fe06dc4b4c411089524e649c8e7312ab00c43bb801f0362191432b8729125224fc9168d50927f28544e189d892731ddc300947f0c8a195c3948031003e06c4134922d1aa24b5c4ec49298eee24e44aa431d804e00c4301831c8f330dc449f47778f3239e4137826913660ffc4b489e5136a214c99989bf077e24a44d28a81140a1ddc4e349bfaafa26924dac7e111de598459b49698f3226cc4da896913c926d61ff897b0bd23a44a81833b1cca111a4b4c85311de53cc4b483411d2525a64da896923fe26fa4dac9b30f3239e44bd85e923fe540c4cc87af14c126ce73c825d29461e6413483ff1d2e3a7c65c8853266626d44d989eb877e27aa74fc7991d2e0ffca51864d0cae0cec5028415088e580c42987110fc237e40be822104360af40ef876f0ed61e843ad4e978f320974a518e93067625ec8ff8a0513ca271c2218a5a9d2725ec748c6530c8a1044746c6e32ded3a0e91193449cf709ac13793b29ce717fca3f47999446191432b87a7273e39cc15e876f0bfe1e62739c7a7044239cca554e79925e39e405d892e9cf308849748e73803e00c47394e77a01a15748054e738bce17a40dc4e69817658fa494c645003e00c43d086012a0634c443f947f090e27ec0dc855e923302ec10f43b3883209ac1378915077e246472489290bf2093c0de83b3077210d43958e27126927fe942963693d732e4b2a49dd925e03fc4e34105820a08724e6c8ef0fc2100cb308829220d270e4ba8d5b14c1267e3d08f9683ef0804018802703ee09ac1fd83c51cca1114428918311f627344cf8a6f2a365614b188e270dca03dc4ff872b238e24a43d789c2939b0fec4a589a4930f0804018802703ee09ac1378915139e261c4ee89eb0f5e48944d992c91399399620c841b135539861ab94fe877b09ac137843303e21d4c1de4e5d88363966a798e55a356194249fc37328d524e649f95c3127139467f984a51fe9392e0de96369c9307942bf4e3d8bfe14f430d4e358b3a167c39581bd254d38c6268859c999f181c6674e0584d6009c018826f1c090a6e33186bb053622d4000903a9c5309ac13787530769388e1b8925304224ffa53ec9ab22e229f2707c1311e8d382607f8fba9c0b0ecc88c83b49bd7082c7924de386ae)))) (q (q (ReplayFast.packedGroup 6 0x20c81a8f45218e2114845415582aa41ec02f851b218d175e15c909c80bf017ca07451b82aa41ec15d8f45055e422c7ff820f0076146a290c7270ed105567ff815521160acc84e852121a6504c2898f8d218e159e02382b51e8a04f403490ad0426566a290cfff02aa422c29082b3213a175c2b38819811e050c262820f04422a4a2ebcfff0a420acc84e84dd1e8a050c107916f153514860238675025e148425084dd099e3d14863820f00d235ac6cd90e326ee437a290c2b30a42159e15a8f448a4304bc2988047011e13141078165013e4ea43e590df243634e20aac277213a0af47a28521218e133c8dc851321a642b426281548a4309dc84e82bd1e8a011c107851b89664c7a0aac277213a0af47a2803d00ce084c04e87cb2436502c87387c924ba19d471f8e410b024a2c86384cf0a42146c2b3847e82a305547c685d71e8a130c03c8277213a054402c868d0cc61adc45a88b32436464c2b890c709a2030c8569253270620622ebc1551f1a09dc84e82ed21be00f42638d7f1e2505560aa8f45098e04fc2eb41558d1a198c13b909d00f2055441790c7095a3a2406090ad1162410c81a8fff02de205a744c053018642b434688b120862062517c2171ffd20be0298277213a055403c868d0cc6134406190ad0986410cb6888199ffe085c81a4277903242f413b8f45145e3a348634819903220bc869481990323f2451790c713a220647e482771e8a28bc8638693096e35947c6804d029e402486d84d71d11274629190e2905f20647e48a2f0a26431a40cca2f218e01b4417813b1032434a417c30b105e0caa40cc51121c639b4983427784ee42f425f8277217a00f40338a2f218e3b147e4851321a6050cadf427780ce28bc863827721b61a3440c93072702438c2918fc8903300f440c919324363b04a178d3909423e3414cd3a921bd09de01e8067145e431c2678eb713a23f2418587e90f961f2490d91931a720a6486f8627275209dc7c649d1945e431c289852321a627448714eb7898a3adc8694ec5945e431c19580671016204c8c987cf260e1fa487184bb0a22434a75bca2f218e144c7e494131f1a3adc761c51121c53ade34993ac945f3adc51784b31e8928be75b8a2f094a42f2517ce5b145d3ade7618eb71e893b0e01e8ec521a63b0c7c6813d26553b1601e814326553b0e01e8a2f282642f433785711016496a517d0db145e12c486d4ec18cc622cc35b4eb79d6e28bc86d4ebb8c523b6275bceb71f1a15c4405832b217a13749d490df0cd234e4856804704ea3ffc1b9919721cd3ade87e94111d67439c3b190ea9d133adc744807b0186085c75990ac9d13431c74490349d6f0a3403f80c3215a3adc81a83b907362b6c75d90e30a22148c869813b1f913aee19d828d0dca0c3475d8c4321a63afe28983329d773f3c86389d11e8a01fc349812f02823e340268e8d217a402486d84d7018642b475b90351cda4e0a75bc2171d6744047ff4e8d867609c41468923058127460a189d124fe561a734c661056e0ac4856907b21165b448809449206a39967ff88a11169221e12c82570b92221a714c03f097e4dc2709c4bf289d07ee00e801903f538460b4839f0406074a704c41b0be65992702c34505a636526ebc0f70a6258b26e9c7532cc5268e1fe885110a6460c3f09171040a46b2448c3fb112117562ea89a292970fec4a54d89880e49da67ec22b2b7111463d1845099db0f04b464a278862289a4a0c5e71281320e2f38e3c976318246e94a7d8bce5262238c4ad08e1143e337973c86ef0ddc287410987ca0422537c335176121fe3d0887e94a30f845284a0984d62822147c4052cb5098e131828e8633107418c4a4dab9a46da1eac41d07a922461df8890943b10c450e49f38c0a27ca522d39b2d99289e1a494f4943f0fec8cc4a0387f655b24f7c67119f927ae021945a93c319c46eb49dd883e43d2084c3f3021127662a68db8939b57a442849c590a219423cac42f0f460cda3c9c79308120cec3ca49bf8a6e3a6a4c6c26d04de1dc421783f6928f09b4134840905ee0364b7b86db1b6a25ea3c9c7931446251c4e3833d125d251e19d826904da1e443ca897b081a251a48ac0e11b691e4e3c98a230ca6191448a86e3148925ae21c83f68f271e4c4bd8269067638144a3c9e5128e0c7453b801f1409251e1fe89ea8f270cec74847918822403a193d585061e546a14dc32721ca0f6414d844d0f290a6e193826b21120f6414d84350f22438c502839d21550a6e3d4877705360c744b5429b8eee17a4225836904d241dc135908904de42ac1c487630eba435c871839d0536128425e919721710c9e1ec86530c9a26fc193928d0f261bec3d484370862251c748831c928f1ddc4c689ef144e51b40e089472a5225ae676896a937f194c326842f25410c9e1ec83270f2b194c3228e8c864f194c32683270df610d43ca826b13b228124dac49f0a5100ce01990991f8a0c347db437b877e0d5c1bd478f87fa10642fa8fa5088e04d43c7491588560d0c48a49b3949a56444bd49ab87fa55c24d1c5db0a3216724b1c9dd134924ae20d970c905310046a247c1892a320a096c6010f3900b67c184bd1f0d009e2268027086a1ea2013c33b089a0d3c0138a23134a24bc31d8fa2804f287c501892b004227841df83411256268c013802d025a) (q (ReplayFast.packedGroup 6 0x437c173909c813f09a401c908b00b605bc01a82b9018a4274185865c813b011c863806920f600e4845852321c6561c2eb404780d241ec13480392116019c01490bd007e225473e9325206a0c0c1c9809f10e21f44023809d01363ffc100812f00b605bc06a89a92c110356034907b1f9204dc2eb409f80720eba034c029217a01a42a587ca812f422c871904727c101a601c908b005242f4032803f1de5019601484bf217900e601490bd056a3d1425f80391ffe00a485e82af20f619bc15a8f45215a0acc84e826b012e431c03489eb1f1a01943e5921b013d019601490bd007e1fa403282aa813f00a485e82af01330cac83d4097805242f415a8f45007e42b4157907b012e1f2c90d940b1d65025e01c8fff005242f415a8f45007e42b4159909d055e41ec13587e900ca3f2481a8513182a434c6b28f8c807300a485e82b51e8a00fc85682b3213a0abc83d820d153e204c3e794631f92011c863851321a600e425d8d58808f12a42374039a1a63d140a182b3213900a60148f450072436c02382b52115011e01c90db00523d1401dc2bd0576427413b907a8073011c83d80291e8a025c26d90d3094200e4863868b00760264459925d1f3211c481a8fc902a2422c1358c1520823e3204cc04720f6198c04b84a100724b3486340478076026404b84a10072431c3458047189240d2023c0291e8a011c156908a808f00a47a28097007605bc10b804721ce197c03d84a10072205c86340478ae6485a01cc0291e8a248c26880468053027c86d813d20f600a402f90c6805300ec04f90db027a41ec8568e3f00ba055481a82af211605bc10982691c8212cc2348fc9010230540148f8d01aa00e474c926d0f9216048c99325072607fc12a8569285911a609e907b013e436c157908b096642b410985d71b5a04dca2c881e82ab027c86d813d20f642b40aa90c713720abc8454155813e436c28d813d8076027c86d805d281e431c4db90e7215a19b401e8eef06e650e204fc13d21160554863809f20f6131c383409f827a027c845413d812e1284856813d0d0a427483d84d308d20b947c644d38d1a025c25084d3007511a601c84a11de504f609e833b0d6235a2155d035182a3f2209ec09f06761ac4234409f855642740aa90c70d1609ac04b84a1215a027c7c68039027a49c204fd0c70d16025c250809f206a1f542ac942c813f00ec60a8fc9026e431c3458097094200ec109809f09a71f3c4db88b927ae439a155c155218e42b41098707055641ea0aac26b012e128401d84cd21a60554871868709a64274155907b007a400c45c87cf040e3f24856821300ca3a6481a8c151f19134e04b84cd21a6128426984c7842642b20aad0ad012e133486984a10076084c269909d05560c9483d91ef007a0e4ca328099936e439a04bc6b1008f00ec8cb876a807742b404c90c7012e436c0238f45099200ec84e8fff02aa41ec34290431c46422c343839321c60c948f74155812e436c0238f45099200ec84e8fff0556422c9f18e8e81333ffc0238f45012e436c2648069215a4e342374047808e41ec04c803b213a025c86d8fff0562422c87690ac8133025c86d8fff0962130c86390d32b82144486f90e3215a1ab4929404780760adc84e403b812e011c04c90c70076055483d43afa51e422a0aad0db09621aec45982ad0ae2422a04cc047012e23f43b540479e8a025c86d803b20f6011c3e788b910bd011e04b90db007641ec7ff804721a6380490e90c7094201a49c34047898e050c381403b80763f2404b8fff008e0264138833b0591026686d83af243622d404c81550d06431a0aad0df21b6148c0aa40998cc619ecae090d31db2161c863403b812e436c01d907b0cc6026426e8f4509a2136c86390d308e24c2476c44dd8132128401d907b012e436c7ff8047288a1fa204cc03b20f609dc845809721b63ffc023809906060c3c87184dd21be159c2b18f448acf31841c985668d07198cacc4567a15a025c86d8e231ffd158e04b90db007641ec7ff80471a72204c3e784c90fd1137601d8097067619ec2418053059102664b08f8d2752026486f90c71a72203c90d8831116a0cfc09d90d30a22055675790e281331a2c33193a921be40fc69c403b812e436c7ff86830132010401d8f8d1e8a0ab48459381103e21bc0aa90c708e2434c26d9342813302647a282ad01323d1404b90db21164e0440f886f02aa431c23890d309b648720aac6830b0d026604b90db1ffe083c90e84a10132431c26684d321a5026690e84a128c61f2492e80632711025e7ff81551f92025c84e809909ba431a28dc05f20f513764918f450076017c83d90ad04263a2c40694628133025c84e8fff0132434ca0984d91f1a1374845921d0ace41ea26ec4d904ee487483d4099812e427404c82b5211609dc15d907a892322fc46a40999ffe025c84e81551f9201bc09d809902aa025c29881631e8a427440c8ffe8133128426e8f4500764cac107908b01321f2c3e4921b24ba124431382af215a4e5c83d4299895e158a04bc097057a3d1204bc1551f923ffc04780630076083c15c90ad044241ec1b8809721a604e426280990a361f2c863921b099e09e454986690532057a04bcfc900c6504c7c680970f96486c139451b80c602643e4925d251e0acc84541559ffe05540408079010a) (ReplayFast.packedGroup 6 0x197604291b8820b5c14ae740d581aa041203ac075094a4c6498988a280bf0e6c736805e8cb30154afd81b28caf0d046ca46558c0611f412d46538d8209f48bd89e11ae60b5c3908150868f10a41a38df52a6e0a741f5872b16fa0cc2326c5f30bea3092323d0ff0471191619e88148c773bec6734629806a06c40db80eb2911189e20882448bdf0f8c8e245d79fe2161e2c385d7162e063c5b145d7830606245e04587974a2d040c28c98852b1b3cb1d415982b2013403c929d02ae259a02fc30b00da0a5200fc01f00bd011600f80448ae7007c6f04569803e30522b3c01f1935158e00f87048a97007c697451f803e353228dc01f0c8d13f600f8dda89bb007c6e44057803e015a26dc01f0ca9135600f85ee89a7007c53d44c7803e29ca25dc01f14c9124e00f871e88fb007c52f4473803e28fa238c01f146911be00f875488d3007c5154449803e28721d7c01f0ded0ca600f8a0c863b007c4f94319803e1d22159c01f13d10aae00f89d28537007c4d74277803e26a2137c01f130509b600f896c84d7007c4834269803e23aa12ac01f0e8d083600f8896834f007c0d34207803e1d020fbc01f0d79055e00f88ca82ab007c34f4151803e196201ac01f0069050e0389326827b172412d4139840a0844826413787f624aa096c74b2671007e096801f1d2104b600f894712f6288c09683fd003e09a43c984471972214a096c137025a288a09bc01f0826472a096c413003e1e4c70b801f12f61934322865704de09a43c98cb920d638544298a8508921e644f2410589fa3e0a00fc34f003d035670184fd1c15027e8b681c123bd026e0e083c3297900be29b892a804f17d43cb401f803e0ffc1a68a22803f24bc00f8a77004e288c18e85e903ee54a4733895d14b616e4b978a36804f007c53b8027080e1dda013c6530c9a191432b802704560f9c1a1802f12c6026a013c01f14ee26345409521125e0cec329864d0c8a09ac32b8429085a10ac14d8a05005e26944b189c7044a372c7db8fbb06260c6200fc01f144624bc31d86450ca61b8c19d826d04d2009c114840b131a041454085f30c2a227c3ef834305fe271c06c8149084a0c5c29640278812242200fc92f0676007c21f8611013e2a0406a8fa31f862694534843b066e009c4d940d58c7624ba04fc63b1255007e21f86110ca619343228413082a105c20d8419140a271c54089a50ee208ac1948971003e009e20882290f521dc449c80272385027621c812c813736446c991c28133460c47d963729b2389a04bc2812be1017e38f805e80d33f2c7078f8e80cf15a423e927280c71534302849b1b1d017e2f587412311011e14387ac808b049408f803514be59da01fc65f2da100ee02f803f0076434201fc2bb1e760abc8438067214a384c02f90b2807742cc15d82af1e76421c85284bf007e3bcc3e49193252a1d7c014403980d6031c3d940298072436c01490bd097a00e401d8029008e13a40238f45005242f401c90db0cc2018c3e487cf24ba22e4340804480c7011c7a2803b0072436c01490bd00d2144c24a84971f92018c7708d871ffe080410493cd206901a601490bd008e3d1401c809721b5019675e825a808f00e486d8029217a019484594490076011c86984d5218e0194314908a808f026486f8047213a0194845827720f600e486d868d005242f47ce8068813300e486d806521161a34023909d007600a485e86610d6e1f3445a88b31f9247b42b890c709aa434c54c800111c22742032c03921b600a485e86bb116a486c1568098808f00e486d80291cd242f201dc03b1e8a00e486d8029217a0194023809788e6431a032c03927c6436a023c04721a642b401490bd00763d1401f803921b619841038d331f9240d429190e30d0e1ae46c088b51f1a47b4a208ef31ffe422c1358c14808f42b401490bd00763d1401c90db008e22e435790c70f9e144c7e4806311bd011e01490bd0072436c33092cd008b1ae4863803921b61a1c761403b8072436c02290c70d1600ec8458029217a0ab483d90ad008e56f48218e64808f40d4039803921b600a476590bc808b00a485e803b21160ab483d90ad22023ffc01c90db2b3e395c02288a10fb1011601490bd055a41ec856945f21ce00e486d804b0cc24c142d08553008a22d490d8d3904f2437c1b49646808b00e435d90da807700ec83d82b7213a0114863804726ae3f22023c03921b600a485e8661007641ec15b909d008a431c9a890e3008e145c86940478072436c01490bd0cc23aea022c03b20f60adc84e8047008a3f22023c029217a00e486d86610a3e01b486988e11d85011603f803b20f6011486f82b7213a014401c90db0d1a00a485e86610a46438c470937d00e222d481a91ed05e63e347ce90d302ae012451780c2808b00ec83d82690072436c3468029217a198435b88b5116647b48c980451f1a0adc84e90ad2702233c7e49035182a21747ff403b8072436c02388b50075011e01490bd009600e4a2190da807700a47f490bc8073011c7a280390076422a023d0ad0072422c01490bd007e019435a804680d30bcc7c6404780d241ec01c908b005242f401f809d1f92011c81a8f290bad011e01c908b00ce00a485e803f013a023c02390c7012e144409c809b0f921f5c8698fc900d241ec044809f1ffe124c31386671132))) (q (ReplayFast.packedGroup 6 0x1b9438f472388ba1c8a467c46108be386441a4897906a1c8e24a8e248d9717cc230845f0d960894213882511fe1c8a365c6cb0842106c2128897131e0c8c4c24897aac209044fa46cb8d96225c733854d0be626244c98605092a19b43a9898b0782232e1ab8e348d9717cc365885111f61c8e45187868d97399c465824113aa194450742418c12399c2a685eb0452233c8c4844b0aee090439183d907c211e4365825b01a20832467c6090a9a066c0d683e91e02083401a84990d3d0fa6304854d0bd608a412c918b118608341f4937e91972624328898e91671044a5d48b1a6ce1cfa451c72b0cd922866cc8936913f572c13b489983be068410d48978c1218ba44ac55503d206649fb4893882208fa443c1d703c21352089c887021b044c0868034910b10b41554879886e09bc12b48718226556242fc4332071206e52a8def13f1203e307862e8e93081c9a746ad8f520c6a317c40b085a13f22c8c60d0236206a29dca79046f08dc2c8889510e214ec40785ab147a34c44b74237901e164411b874910e214ec2d58a3d2a4a21fc4ea96b113e908de4d38591112a1ab43a48871085a08dc6cc951114aa24dc4f680e110be51eca4142378e92398c29d8237105e145c356845d21811646438880f10f2088c44985ab0bee199c442874910e214ec4c9862f037a16442d689f529462532449c80f0bee21c443c82230cce200444987f3112a1d2429d88972502595c4fa950b13a9225e40785ab10e121e640788710a7621e42d58a2c90f3203c3a488710a7621e4112889709ba16ac4c9489790e214ec2d5896e90f3203c356874908b6117c44988790a0a0364a34897c912b1e9c3a446ad8e921e9c356480f901e29aa449c46108be17dc41a48718e92243c52e485f88b6117c0708504901f1d2422d853b101e1e9c85f95090122120486e805309923d1a42ec45b08be36ba422c8931bf120c64ca8e5312a11d263a48a24905f4bec29196d2905323bc3f08df9127e4f0a40fc5fd260920663a388178b16389a406c7530cd91fa610693f28fb301842f247d588760aaa3a4ca4f0e92381c29d8a3912fa1f5449894e90e911f462418a7c8e931d2440687490fd22a0c8ff853b12fa52c420d846108be088c3ec85fb0fa21d1c41988250b8e06f448188f710b220043fe951b1c4e4f0cb7a95852b1245cc395839f061e246c1ba89132616245a406ca83134e257c20d85fb0e8e082c3e847498c061fa42f3853b259e14c42a089310e9228e44be8e6723fe38dc208895f254a112c2d984690c5207bc53547b1aaba077c2a687b08a3f10448bb80eb089603cc28f47e98fd22974406880f0b7216ac498895f14d61f54aae897d024e055a407c53b1471203629d8a390b72257c2d5964514d51fa65418a5d0fd217a4974845f08c2269c11285fb104a200441a887910a214ec22d8a39126214d4ac2850502665bd23ecc7d913251fa620d853b08c2117c51c89a712fa16e411285fb12be20d43a387f3037a45cc0be821a8fb324443eac5350e911f46112846108be54b4b7047cd80a601fc0614703832611ca367c46108be17dca488dee8b830ff41e293931d39150e1e189868a77150c29d96ad0d9d150e2e089a68a7717044d38a830d9e358c0de811b2d5e150c381846108ba39cc8d086e5092a281c53587370a751b3e29e86ce8f971eb412d47c9838a287a3d6c5e9082245dc3c9c56908951b3e49886cf0f261eb4381841b0b82269c52780e12b2236d452e833b067a1b6cae18a511392279c3d9cd8519f91eb631187a115051e661ad95768f27179c2e0929f134d1e361ad8eb88eef172cb5b475588360ffc6d0893f13311c0e29e87028c43180c2f486208e93116c22f8e852b111646230845d0e6e16423a3c22508c2117c2e38809049d17062e08d468e831adc07b82511d4e201c39589032c3614f438fc495269a500a2e0c7a70b821e843a085fb0bf229c44458981092a28a420c871f14c6261c0c283c328d6282c3888753284d1c7e538871f17960f0c3a98a0a8e8317043d086cf044a118422f8405106a20943f9885111da20046fc95e31d3a1dec90a817d0e221d043a381c3040655f450b973314351d1eb1b824f083228a23a0c17d040a58dc4f68f6314151c7e2028999088a1c4442987e11bf205f4b998a6a8e0f17a430e47058e964b9237bc33d2b2117062e086f70a861c0e9618a248def14f4b9786230b9617342f486f70bf617e4541853d0f4a1c0c50d46f7844a118422f88350fe61bdc4be95db12611bde9618a108b8317046a346b9883218dc31988ff1002214c713824f269655f22e0c4a10c221bdc2e08881117229acb9785cb094218cc316845d092a4b943b086b921851c0ea01878d25c91bdeb9785e90bfe14f4967822508c2117c2fc88350fe623b4ada86f70f42298c4c085611bf11bde22f822508c217e4412880111fe1064b3446cfae5e17a44be46bd844a118422f85fb1bd2209407b88012b091aee05e821c8d6f12546f446b58f421d2c97285cb1c791abe060821e8d5b14c4311469f8c125302346c35b2c220954a024687a30623ec19346859df21a0e8f588288d033a748d78de2803f018c2f58229092a007a336c0630c0a17ac114854d0b3a4b9400fc49d00c2444427884f3003d199e22f84611049198621895328cbf428485384a72145) (q (ReplayFast.packedGroup 6 0x4f0c333889d0c2a171c3fe82390a0246b442d88090c7218dc00386330c5a18d420c845d00221112309c17d108900360068613040214ec2f981d308c2117cab1889d0c2a088c41988f7120e1ff447f87810d7246b411c817d24661b2c4188995148e312c40d46cb83a6117c230853b0d72184c48387fd235a05f4ab1880113fd1ae620281d28c27074c20281d30a76241c3fe82390c2617cc230845f2ac6227430a8223106623dc91989508c2714ec0e985b7120e1ff474e800d0d72109c21086cb1336184c4ed89fd03e22382365c1d30a76241c3fe83cb047246b40be800d0be6118422f9563113a1854111883311ee1b2c484923313ad1b2e0e9853b120e1ff41e58239084217cc230845f2ac6227430a8223106623dc91989f88d7314ec2f981d308c2117cab1889d0c2a16ec2d8853111fe29ac38f8a38801b14ec2f981d308c2117cab1889d0c2a14c447f86b9001a1b2c4a487230b6216ec50d8a0f0a9a55bc4f884210e3d1b2e29d85f303a6118422f9563113a1854111883311ee241c3fe88530c7218dc00386330c5a18d41fe841b088a45ccb7c844702824f0c91981bb00230dd4008400d8d72241c3fe846108be14ec0e9956310a6244c1fe841b088a45cc108800d12751ae610086cf1226269c006c53b08c2117c0e9956311fe3bac2f983fd0d9600343f686b8922714ec2f981d308c2117cab1889d0c2a14c440088ff131e546c36595852c6e389c3728a1b01ee06f439587ba8d9f1b3cb5786cf08660774512853b0be6074c230845f2ac6227430a8223106623dc48387fd10a623fc1fe841b1dd611148b996f9088e1cac0a09405122e0dd4ada46cf922614ec2f981d308c2117cab1889d0c2a241c3fe88530d9e0ff420d96f9088e050449846cf8a7617cc0e9846108be558c44e86150a62088c47f89f1123e1084367853914361c7c50749138a7617cc0e9846108be558c44e86150a6223fc3068d630236367420987890dca14ac2798471122302bc0778da2921f366449849098e4e3d8a483c1d30a76088c230845f0be6171a47ec74f0e8a054247ac5b70a7523ae2a6962891c31d4c7ed484583a6088c230845f1089237e210868091b30ff40e785f91b05235620c971c916b154ca0b489983be333a37bc4170ded225e0c9846891071044078824690fb02d4b1e869f815200d211dc23b035a0fa42b4826b010a1a7a11bc609041a097a0e9c23703a629e2413ce552ad520667548ac683a7074c4be480f8a661852309c80f0b6e184a407c9570b622962406d7350c291eeeaaa90048e47285c2db89488d7b067c01a46b3893a5ada266c66d003e553cb5b41d38d7a074c26646138b522562266c4cd12be16dc52e44cf84165b82266c4cd0816184c2dd85b1099e1acc4d68a71044a17d43338801242a203450546b38f2a1e8c4d08e431e9a17d43338a0110024852309c40b12ca1e543d189591c86209c7a685f10cce24ec4a188012501133e40784ce899b13344af85bb0b62133c535860f04821d2c2a68565905e1672267ca3d048229c2266ce6708c2117c26689ad12ca28a44f682250bea106441a89c4899b399c266846108be141411285f5106a199c4288801099e25244ac91712502162c4a1874d0051141649d85b11341133e2d88a1b13be0f14b7044cd8e9619b222ec5f507fe106430a84470276094222dc7bb11b21c720e9c1d323fe29720e9c6bd03a62a0c2be8a2483a7074c0be81a113ce116c230871b29e6220c2b241d3949e0ffc2d485b50ab2116c230863308be133c47688f510fa133422e8e3b2176074c41a942d0c2641e4820850488bb117433f922d08fe02dc110445d88b6118422f8e1f106a086c53585f503be269a0e9c45b08ba431485d81d321b113362da845b08c2117422f87110e3615846a88dc11fea20d430985051fee0364266951513a9133e2ac80070c6618b422e877b29e61c442b08d511fea50b47f68279243622d43598ff903a7133c048400d802a0034230845f044a106441a874710a2074c1cf84448d7b1af4535872323fe29ac2d48a5c8e4716c44af46cb88c2117c1129491084e206235ec6cb23fe1b2c39185b50d7a394c0ef955b2ac2104c44c8897092a275450789f5119f1c6c50a48978be6118422e845f0b461cac3c388ff1c4a209235ec5b50d7a22260d091d91103545410d822103c6013407580348d7b17cc35e846108be27544c994f3044a536a35ec5f31102226c476861529e614c44c484950d792206230845d08be225a051c1a123b2545426a81e301460862391c6cb0be6118422f87231102285c729899b044a20d444d86150a66290a440c2010b0217cc00a800d08c2117c20d83ff1102266c11287470d7220d441288e510a223fc9ae84450f0e0e7c0e94881883617ccab0889913fa276c1df844510b2213c30a96450a72249a391c6cb040216042df888911021f9c46d88b9146208042c085f308b6005400686330c5a11743918a1707fe1ae44cd81d103be40ac81684cf0d6640c235cc46108be089441286b88e4717cc230845f1ca61c8a365c5f308c2117c4af85bb0b6e1b2c51888cf0e47266c1128427106a226c39148cf8b6e55844fe84210b7628c42f9845b08c2117422f8723113620d44678e251c3e084c2688d348e4717cc230845f0c2a14c4391882511fe1c7e3c387890e56) (ReplayFast.packedGroup 6 0x67c0798d54813f106404f49598f4e523a04dc09b16ed255e2fd841907fe3714b0184470dbe1b7442888fb29f2546c4a8c68f0dfa231a4a3c0e1124d235e364868f0dfa1b7c463c6eb118e2122425c6650e3b1c7446b884a916b1dcc925409b916a251c1c7809b0c6a0ffc6938c2714ae5a9c66c494d8dfa252639f88771095251e12e809a8a3f17a428f48bf8512054201cc8bf1091001e00380388063001c0184943800e2fb249fc007222d098e0038262802f001c00b47ab800e1eaa009c00700252126003884890eb001c43a493b800e4cba425c0071095229e00388a68f73001c3dc447d85aa11f204dc8b501360e3a49cc419082e2f823e1c4110ca9026e04d8621960e345437b8c7881372c1c31083ff184e31e421180ff0f5e0cf4693887f013629ba310cb070c422f442f48411048a0364b978d1518f2349c685833d0f85188643f87a117a210ec3b886030bd21884526850d25f522d645a8b76926f10242169520916b22d449b8cf89063309c693883118f1035606a8e02926f2f441c789390f4e24dc61383d323e2349a49ccb0717a20e3c63c8939106224dc61348319062372a49cccdd1a4d24de30187a71b1251fc0da90010306061465547dd8fba051a498c18524f1249e8ba8d48916b22d467c8927071d24be1a68e38924f309c20587a71e9a07e481b81c10669248ea1887e526b5241e2078654916b0e3c26e8cf8871f0e3c691485d882215ca1c7c38f16ed18de99996f518f50e3e58388f5116a0e3c42e8907025610dc1ff93311a4e0b4c31b879e920f0ffc5838907123f31e4693833d1255241e21d8c79123e105c2088cb31cb2241a48fc5b71cce347245ac8b519f1246e19d8d76922f13ccaef490f8eba4ce21c7c38f16ed234644e88a52cc254d21c7c85d04ba31e458388b517a233e42028417067a4ccc2e096031b8a55c442987110db605f43f096f901b20e3c65948b59a46337442e8b77085a2c1c4688409121e23d448b8bd3196a3de445a49178be6185444e89138fc232cc74e8bd0921f349c47a85f30c2a32cc44e88ef29e6241e2b98d1c91a3234447ac5371a29234621688d111c30d347d948d197a222d444e87e111de1ae66a48df927861ae4ac148b58c2a17cc69348a9829a0c3c0a3485d9a46217445488d1184e17d445a841907fe2ddc9948cd911b70f0c9d748d190ba22a4181971b184e22d41ff87a91a4e2ddc5338e451c8e295c66c91b111a232cc19d853a91a30b4c583841911a214c429b85b711b603dc09d8fb91b8a5bd436d8851230623eca61897507b20ab417c48db8832561475388012306201c4778851120656d4ab586512a361bf43328491a67e124438e48d187fe295c16984190c2a226c44e88a5298623bc42d84312b6a55ac32887110db635dc64248b590ba33e2454cb07184e33e41ff802718f122861ff80268f1f253c3c7889982660504b5d485d9a46206e40d95071036309c51d88459a4e0f4c5e8481b960e33746138d271036226c8c18dcb18f120c640084050fc2351468a481b9df23452404c89b1df11fb63d28d308f7b10dc355825b03aa09ba32ac5e92092112c02a84330caa033c9bd47478f46115a09ed5cb235254540d085cb01d611c409e83e302f611ca391c80110061f4c41f949c8633182c18c46cfa49a485218cc79b0e860c62365c40d04fa0d6c606466784fa32e231cc34d1dad18de49586e5126518d63d091f08743109c112918311f60e8442341bb86b638340dd462d920603dc40395848a77001c2fd842707f6111c42888fb0f121e1c34796031b8a1c5438c88a88a0b001c200844710a61f84b018dc51a9237e436480c70f7a00c2230cddf2be1117e213971d1bce5be222dc41104fa57c41699455237606841c6838707c60d741af86790ea2233447841d387b24ef20ddc80111fe389cb1b872b037a3f6a008c7a71e9900362ea9110800f0034541800714ba23d44af80111ebe001c0e9822308c2117c20281bb08b614ea003c62d0a0a004431a8ccf03e2001c5128f17140d18d6316853b0b6229aa316c1d30a76088c230845f080a18b45278a6b0be220d4319c7f3113623b46a492330c2918b6008889912bd1416282895f0a7616c453586330c6e14ec0e985b1001a18b431a855910a61f8474e88ef27861c7446888db0e761d2c014463594ba141447a895e8a0b2144008843b03a614ec111846108be20d42f8955b14d5116e2f88a6a802300444d34015916a0542003c6350f2a001c00886391341001e0e986350a0a080429d82230c6e005400384610c5a117c2f885a9108a20cc47b93c30e221e8c3b787692e860dd422d81908c6b004400686668a0b00342828a550a0a003400889ad0c6a2282282c0110a7618e43ca85048c7318e452746b981b205f438886db071d199e4d68d99126e18d452a4639921e18d60e9853b0a6e2172008c53b0bea074c111846108be004420281bb8b8e20cc3fe88f7278606ec52e46138cea152a008c0110a7617d4309401183a610140e9822308be118429d85f5106623dca6481d30a7617d422f8461044620cc47b85592b06074c29d85f508be118411185c70ffa08e406c8667113a18542808011142218d42118ee3137918d60e9853b0bea117c23082230b8e1ff48d68747037a081410d89508023074c111845f08c214ec2fa883311ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45c4b7081bd1316087c43e8c3f1b621a7a43ed4f3077e31d466b8db110f9268617188890822090c38985f5192e33c467a853b8a6e2682171c7130a760b8a458c89b113a22c4452453b882222244d382430f5e08042c0891f194e04ee21389a90276580c29d871b148126a6ac28ea71002201c47789032b6a55aca79951b0dfa1c64364933f14821a3c01c491f8bea1e7c48f8614934f08044d2c5810a6e3be43cf891fad76226c44e88a501fa22c6477885b002723ec713918322e256d4ab596e10dfa1994b1a801285c70b8c38948098bea524c677918310110b8e444897b0822090c45889292b0a03dc48f82d3122e0b8c3a98757131600d2171c8b12c6e06f4ac280f912520b8c6758c8f0c0a16d4a798ce111da266e24a8e4f0bb63e7a171c4270a6e3be4296889b113a23ec4778e270e561a3c2d182e3192216d424a8c8c85c7100ca79877b0efa284c66087190e2a1b74171491f986631544cd8c52916320048c188ef11363be467594f3191d1c4e4d489a5123e30bc389854d1cce106c59488b117de194442888fb0b763bac5458c129163106c77c88a510b619445fa471393661c4c2db8c1a8e27269c1148ef9114a216c4dc89bd06063be444d88fb1dd6229442d889d11de14dc3cf85810d1e55acada8f170dba1c4c45849b993723be24decbf11e2e09b45fe49b9914a216c9998be4934f106c3288859109e16dc4d349b3883617cc5938b250a6e3be41ff889d102a23bc19d956b2b6a53cc36d87111aee2c824d4c9a5181e247e48f89a912fa26cc4de95cb137126f623489b9996216dc5a449b392fa558420889b905a609bc079823f00b626ca4dcd7251372396469049b996762dd45aa833d088526a648f897d2ac210444d480f32b9608fc02d89b904ba00ba4dcc41112e20b4c4d9c34105ed26a648f826f135209bc4be8469005f26cc2db8c39005e328a4d9cb43005e2cb24d7c3ff125526a64be956112e30fec20d85f3135e26a45208ccd18ce2dac1df8a15104e589438c871512e126be4cd85b7119e2d324d4c3fb083614dc77c892b114a0cf442d86511669247e4d4891f2b96325248fc9a9192a11a63048895113e11a448f83e52b9a1a22137c609086e462c12d81e904dd26a64be9561135126b677c8ceb0b6e2d624d4cb5f066a25b467949a79df2306a4d2c897185e22245fa84110486307c4cd8c2293433c3c30a402f87fe0cf4017499d867a2f924cdd4f323d23be24cac1e32995264e24e85a2931f16d4602498d83b200d24c5c1d90326086a4c4c49509c9261634483f6930700d42b3952e93030bdc17d867128e925f620885eb0c4e08ec225496d8782270a4b2c8952b9611a413b81ef129f08343448916923f245c106489f912a227a042c97b2aba077c2d18bb125be02142e58035019e189a44bc97b03be225cad3490f8822531247ac5f50f8a24a2464c025003206da44ccb770b6e3472448cf8f05da427a323c3fd0c8d206e19d853112551cd60798034802f1fac00b43298e860ca21d9c1770aad0e2e9688ff081370e2c1d9833b273e026a375c46b1c4d026e375838b0766026c583825d060633e41ff8a67184e206c5e886351a4e5a9c2358cd91c4e546c63b872f0e6a55acada86c90cca231a40dc33b23fe055c14f80a9058e087c363809101120fbc68546eb960e23d41d9438b9a461bac1c583b3160e206c204833b17a2309c44894a51a4d22462fa84272dae35240a081332df9206e204833b2d251bae691809b07162574442881a88b70ffcb30957c87170ecc487838b160e33e46918bd1184e22644a7438b8462243c1d9833b01362c1c46488f519f20ffc6918c27083217d41c58d2708b65a9c6598a6f077e27ec2228efb0dd621421c5cdb1046210e46d493290df247c49b9812914de1d748e9872b0ec20a34b508891071632ca43cd5db23d63be2032c43705a610444bd806510f209bc23895e1231501960ea819300c9243e58383b304ba23d663c88c9867a33e2418c401047118862a5890e876718844188959076520c631083b311922c1c49b8639106123261d98621295a2f42310c3b30c4218d467c830304ba349c5338d1512ae309a462c9b7043918de2f4897b0822055c22580230e05188631b862119f118de46283b301362c1c67c863710ae1f7c4648c271a4e1ebc4e0895718d123262f4862701b2055c94f81db0a62579c9f948c59c0e0ece1d98d228dd723ec3328eeb0f121bf434786c90dd62314464893b10ee09944ce83a10e7d0ece47a83b312ca2c1a47ac25d11e922c645886ea91eb348c1d98b0707fe25b41d98b0712fa0ffc47a891e92fb0ecc04d897d0c4318845e8497d88760aac4bdc41129f925c637486e712df00e499f496d98f2009c613496587fe23d44218c2692c7098c1d34875816a0882422d1cd29e505ee07585cb08e611c40bd43b38766211467c4823904621d24b0c7b910e9211621584090686523cb498fb30f46211461348498f720b423ffc9290ffe53ca3dac7e122fd1a36206822b06b60774219955f2942134c34642e387421ed442442df85be0b8c1fb495f8ec21b142a593388afb57e4aed43b3960e348c67c8c791a2a14dc4af8c2712520ecc8c180e111362f4477c857d1a4d257e5838d230a6e257c5e880e12bb6249c3f080f7113a4bec77c8d2692bf10b404d82ab12bb) (q (ReplayFast.packedGroup 6 0x68c48f80eb048d05be667874b0c0e15342ce80890bd6583471b841112d2066c314400b804e1d2c0b78eb50016168c4f5849d13d91e4e2fa96b88017009c3a5816f1d6a078c316800b13ce4b92005c0270e9605bc75a81e30c5a07940de8f5f040254e43088893033e085c48f86892a2e1514b9a87e501ee3cec85996cb1f0a093425f800b131e467c71487929127009c3a5816f1d6a078c3168892931f263c6044793ac0630120b7c0270e96181c30889db0f2605bc2a2973513fa022450080f32862030c7fb8f3b1ae242ca500c02713b61e4c0b7889293fb10442ce823f0aaa4f2c040862c82df181c308816f12a627f4044862d0a8a20bc9018f1b0a4656ca4fec74b0c0e16744f385690a8a4f2a3c9c74b08224b942e5862710fa1e4c30384952ad21d2c9a6861119ee27e6376854b0d7e519a4edc0270e96181c2d189eb0b4212742aa89ec939355a44e4836713b527d619e8b3884bf14dc12f48cb83e607ac01a425f98da228460f42418a6e33ba013c0270482097c57d88cb1c6e27a42dd8a9c919716d4582425f84be090401389f913fa232c71b89e9099a233e55885bb1511232eb5a88cb0ea60794b908e4913d6022c75a89ec9197232c46789f507fe17cc63b89ff0c2a14cc57a94f3159d27fe20d889b17c622924fec97d004e090444b96b493f317cc12f8241004e2b9c57485330c2a2274477894f13f2133455749f9804e097c2f98ae904822b9c2998615113a23bc4be894e93eb2b7c2da8ada919f2bf42da8af289332ac42da8ab488c754f4ada425f8482583401388892d690906208824104860904013825f15e22c1444b9717157610642318ad729e61c6c47688f7142a460c4278ae504a218540f28dd688c72224120425f8482009c12f84630e261284577849913ea232e55a8aad119e2aaa24cc72b0ea617cc7758903109e1854482885b11fe23bc20d83ff2b6a55acb7a84450932089475380cb1066156c56883bf15bd126655a94f31555118e120846309320684ab3872b11fa3bac16b88ff120a23bc42d91d903421044ada956b2dea1c4436d833b28c20bf4075891f113f159c10e446388c60902389c4952e41118e0138aaf08c61cac24cd5472c9e1c4a231c5f31d4e389c07b890308c61ada12fc8970483009c208825f0bd638dcb06889f15e22a7456b83ff078a0904b8b8abb254a112c20c86291b0612640de81c126a62b9244fc25f2c1a38dc2f580270822227c952844b0c52126433685f32c1a15343a98605099a2abc5568aab08360efc465489f8482097e25080272de2277c12f96e3113e1cac4fad5af13e31844b1b880111de56d43888f02913f089420d85f307fe3a9c71392e711fe240c48288ef109e216cab595b50c2a5bd422280cb041620942ad8a9684bf097c4f880272de2106c2f986110e561e1c47f88ef2b6a1c443d491c884bf009cb78889f04be106c2f9872b0f0e27ce482885b11fe23bcb7a956b2b6a0ceca8e494f95d653cc566425f84be2704208894f2c9e091a12fcbb10c12104412f85a32aaa27ac1f284990c5a091c06b84ba93e321f497249ed8c5a189a4f4c9e91d591c4e20881a123b21c4a4f5c5cb256127a6a67949a93cf172c31349e58a9a5ada4efca9d0b6e2c124edd4a10d7d275e20d865093ab5284371437d81420df24b8c6fb13ee25c24e9c41b084a5ca24a7c1ab129d270607589c0929f07bc0f4894e93a309dc2aa936f2d6d2726921804f09c91afe35f86c302a1271e24d874f0b4527162dd85b71a11270e2a985a0938303cc10649bda9e633ca4dcc5cd01ad26ce1698341134d26b69a684e517e525c616b82fe805f25c401749a9a6de169a4d3c4112b59174e2e996b6934b0794985499b868209f40549542931b1254738445d91da23dc47c9183109e216c22e464587f6191245dc3fb1175007e2a6801f2d6d247e0f1898c8e6b18142f986110f3e5aec30a889b0dca03dc72785db19ed1c4e123862d81d61cd229cc60518a6315477c85b51136266c62844cf8d6e18b438f40278e26009c29c891f099e399c5bf854d0bea181433689a50e561d4c30a853719521b3c66944cf8e26009c29c891f0bea2dfc26785b70c2a14dc68949a5883217d444d88a52306216c8b892150ca206f49d88c8a8a772dc45a4853b16e9247e2fa822916c233c429b8615113622748c188ef1252485462d8cc70ea609b43368c9729e633d229cc7130a7213362a684cc8a731c4c0138539123e08a44d289a70f5e0ffc52b85b7199a09b463349a79df2133e44d88a52306216c2679170934b26945b7491f90fa1814213813b1c9e214444d86511df216dc651487d8822172c2aa8627089603cc0db413b8f5e21f429b813b168521f62c0891e8a731c4c43e8539100e240c4518e268a73561407b89a10a6214e429b86b719c126862fa861511d6226a43ec0270e2626b444d918311f658dc713872b13410b8e4d6889b11f6546c3728e270d1e1cac8c19637037a561407b889d11de1604171887c934306f401385a3092a2d5a4a4c07f2d3521f659f9399092a16ec64642e3880653cc3bd877d16b633ac50986650e2a1b740e08948804f1c4c171802713411a7e2da8d0e804f22242088243004e14e429b8ca91a26340c38d8495142a5c84669402787fe009c4bd8411048617d430a889b113a22948c188ef10b6) (ReplayFast.packedGroup 6 0x43241eb886900d256d203ac0270f322b043a5933925f6009c3cc95d70a962394291851705121c94b9a8a45218241cc86890b30052421c2ae8074916f0cf45cf4821916e002c41088e30e6b25ac4f48735171d27a65ec88a510b6226c8c1874b2a723f440de917126662e02471c00b116e2f34410800b004e1e64aeb88e504ba238a4b5c537178d238e452885b113623ec4718eeb0e563f440ef85b71635239624a874b25f610eca9c8fd11762556c4f448e3a6662e82469d49f0e3d22de00588b710422f1c29b8ef90c2a17d45c58b910b6e1d2c0bb8b0e916f20840058bc71df22f342db8bd916361d2c0ef8fd09043002c3f5cbc50b6a2f3239dc33d1fbd1a5636292f68c57063c6d0456d8be65c222b2ce9b198d14ee6ba87688a3330446788c5b098314dc47a44b5896a1e3c61086f717cd12d65d088a11721123e6758879176d1236670887917690ec661285b716550e4602993d4805f125486484a107264b946dc83b1263a4232013c02f0a9a15640058581004e0c5c250849525ca36e43a9839121920f5c43691e70b7e080497883cb25a240021ebc48f251e4984037908d0d223f2c7e690e4879721b48f385bf042242ba1c8c54d25ca1d4c6dc84950942018c2ac85811e4e07a40f7825d2192481c846928f10da479c2df90af0422084c80096511e8d0c5e3088316804f00bc2a68611004e1c143d440278c2218140178391037a153400583bd004e0794b9a85450f5218143a59539005216748f7908707960b8c55c43cb93da42941ce8bf917ba2fec37b8b848723333c3d440278c225cd42a68605037a1ea41c895390b3a0f2c46785f50c2a226c8c1824f22e2009a1e5c089037a18442a2973508f656cc2918fc107ae03fc2fa8615113622748c187e1049e45c41e58c531a8a2e5a1ebcbf5171e2c8c4ce83d7165111ee978960903ea030c01596d8877b15343d483778e96159218bd7352be500be017800b15aa2c0cae18aa485c717d430a8e9b113635e456c41d183a20b8c2538f4885c7430c2608f3883a342c485a84b51e6d04ee1169612816f014c98b402f827600bc00581d11b72155410f821b016e06e20e8c13b0c0a0744017800b0c22391472382e30b2e50d40ec84950c0a55a427884f311fa1afc2b3891f08f61392171c02f02ee04ea126c74b0f51074630887a9005e04ec3a58177818226343638221136e1daa0b7d02f0b0200a42d191ef02de421a09dc6110a8a5cd486a8611005e002c3d486110a8a5cd430285810f021d2ca9c80291d6a04ec81785a302de421c8f78435043e086c05a856c82df01c434b83a30e7a2394410938e827718442f68f5f0a8a5cd403081e5027616d463981771a5a05bc86041779c5618142ca91ef0bca4dbc8438519077a3f0209dc1bd0c2217b4030860502764d3429380f72bd609347c28b8901c2304a09dce2b0c0a16548f785e526de421c28c8fc12472433c18b8d3b186a317c5cc8c4300e70efc730402f801618440da8177005e238a034d1ed243639d41bb90bf285a41f2024cb290b6e308a017c00b0c2200bc4b5849502ee06d430285810ea655a445b80290726128417490c90d2a4984434886d23da21dc31588d2805f002c308896b092a05dc3d490c9036a40042508581005e40dc0b4820500e6123c43687eb03a217d429d813b05c500be00586110bda25ac24a81770f5243247228e470c0a55a4250858100d200bc0fa85550b3a179427888fd0d7e196c24690dc805f002c30885ed12d612540bb87a92192391472381b520021284302858104ba00bc39d90eb255a165c84685e5251e13c4279886911fa08348f6865b08f6012485f473b8d2a4984434886d23da21dc315873a80d33694040807b00d100be12e802f13b733cc2db8b5e8c5718ac37e804921d2596485f48e393ce22de3d4900082ef002c0bb896b092a12843ac80290c0a56cc37683930f0206d42c095690e7a1afc2a588dd11c621dc8f6886f116e276c7fc92631fe9276e32d84a100521dac33f95a3009242d24d6cf4f00a6197a0bbc96b092a128400581b50c2218143a595391fa24b949a6956902ee27a497d87c119ee07d429886ed0a9601ec35f865b135a276ca1689e71fda3fd46b78f2093d3582499c82770a2e1bb42a5847b0d7e13824edc74b1fa24b940bb81bd092a1814ab4934d2a7206d430892fb19ee07d4376854b1b4a01ec35f89db135a50b433f89e913db093474d80ff189927a65fa92d5041e2ca24f3ca8d15422a5c0c18ad093b7276c7d7496b801625aa4edcf2102623dba4b5c611036a5cd42a28ff70b0e18442dd8f5682df024425290b2801710440b7800b0a9a17ac71b81a313d2091c0758969923e36e24a7c4e709c6224e33a922c8d7b1dc4169896a8933104401a862d0931184e24a94032b26184c2734499833e091a013c423157d002e0b780270e96181c24c800b2bae0684ab3854b24720f8c48744998e963ad430384112b6610d4b9081e52b62148c2ea849d13d60fac31680d70d7a091a005c02702de1d2c75a8f5f00161264aa387050c5a279a24cc2312e6a12642fa8615113a2294477885b129e5b8453783bf15a905be013816f13b6002c01386070e96224c4b484950e0a55a49a685cb0c4e21f42b489f90a5d25a600596b4912725a42e592e52d69002e0138411001617ac71b8ccf02de))) (q (ReplayFast.packedGroup 6 0x11e36a86fa803f07cc00584570c22002c00f81f304f6102422783e307ca53dcb1787952b9611a4444827d1d2a011c3ae827884f71024a544279a56602044c942738b9612546dc92e527561d4cb04425facd65b540db424d85fa19f417b401f803e09160f98457001507ce1a6800a8367153443e401f80160c8c00f4177854a07cc2bf402f8bba59cc1fb401f801600bc20492a50bd64794316801f0cda021c03d8761069a0b1a091c0350c5a035a01bc2d5122d00be0058409005e0d34a7b402f8c0a00dc0058c7304521024017895d1316048c24a89832ad203ac16a891706ce09146aa85cb0b9e36e497283f7042e1d846b0844d058d048e2da8c62805f00dc079802f18e6048c43e85f50c2a226c8c1860500161024308834d089e0f9420989a70f26093c07b81bd0b3e127424a854501863ee2023c605008e0be48f789ef02df0a5437141238b6e2c7a07ac5532ce652840a840f38a6e31b2037c8fd0e16528201bc02f006e14dc60f8d110ffe329a01bc00b0f2a00bc47a806f006e03cca16898d140903ce005898b12ba10241a688e107ca0bdc075862d123e532a037c037183e0ec477c889d1e1a2fd2034d1ef0ec21a845ff85a2808f0b0415f87610d8e1b042a29259008e030c24e9346808f03cc97889710f7500de32686151136460c4948c22805f002c216860904b627046aa84092b9a394c0f486290c5e462cab082290c220d34027840927ba151428989c8804f132425e8f5a801700dc57780470016153401b8241004e303c18b85f50c2a00bc6dc889b037a460c74d8929024647c462040278c1200dc1208047004e002c2a685812ac20c5c86a84a1092a167486483d710da21bc8f388b90942156439385bf1042137cba182131e8d002e0378069008e002c12e953f006e0c5c126954d048203d430a4107880a041a07ac89d0fc22eec6798dfd16bd01a601b8aef006e01a407a8519181e202429c40f5801600dc03489db01ea011c0ef898d018223148e440f581ea05ba034c0470016009c18b874b02ee01a20b7c48d19d1011e02382e8824758dc2b24047aa72011a083c63111fd03d62da848f2e0d03166608cbf08da32f2037c03715dd011e01b8aef0c221ea401b8241008e3d7c60785f50c2a226c8c1892918b1011e0238a61004e002c034c74b2bae0ef43a58fd10c0e575c47281b313d9011e3a58781006e090401386110a8a011c7af87351aa605bc0de898f1d363312023c74b0c0e00dc01395d7001618445ab8377199e097c1de847a806f011c43a953f004e575c7238e4523620b4c181800b00d210341b485810c220c5c25084950c0a097486483d710d221ac437921b25e622e413c806f006e03142a694c125ca4de40de872b0b9a0b8c2989403275636cc091832d14d9031616980370c0a391c20683690bda031414486e30da222ac14a40c5a0fa0bdc2878f6b217d00de1b48037050e09cc83e406f881a0be417e9453050e03d47e580c500de041a13cd0c906761a2c173889120fa010c13d850f04f2437485f865b0d7e13641d7916a8d17128487082db0d7e4374345930c915704ec14d487585d254e402347c5aace152a25ac1a510e906ce9789234808f011c0d98317049b26348e489b722dd06ce308824d03650b8e2b682e3157506ce013804700d206cc6a984b48e6b1e343d441b382ee011e01387c5008e15343938581062e128424a802f21920f5c43788b91155011e0348027008e1cac3a58734808f01a4b5a80472dc63f440d981bd13e2277a3e2c7c50e960ba23e2c8e30a9a011c03486110f52333c0de92e52e6a233c2fa87c522e1238e03496b50c221ea40d9c0272bae06cc1dec35b27a611ba0d9d2e50aaa3f443028047004e575c00592f1036627b2023c027008e0ef43a5872b2ac201a42c083170942125486483d710de22e439a872711571b1c410d0e91156437239ac9df13e63baa1dec611049a011e0058069004e0ef439a956125ca15347cb89df0be65c94304822b2bae103424a8fd1269a07bc1ff89f30e3e1e2429886e5160624acb9686150a5e16dc19d86bf113a094c0908a872942011c65c437786ee1ea239ac3bd2ac2009caeb861111ca1ea21dec069062e182430883bd2d69145e24a92b4896b2c0c2da8af884bf15342ce8089260901a6308800b0a2e01a4a9c87a9062e097c1fe878f13fa307a12fc96b17b21cd4b7d40698a2e002c03484b504be20841fe878f133a24aa034c6110016145c034854d004e181c667874b0b3a02243828727241211ee2a28d5308f5145e12e802700d21e6400583772e4a20841fe88e30016009c3cc80690c220ddc3d4882107fa5c94393854d0a2e55c4223831702fa214c6dc857b0fc207a40f784792df21a2401a82772c2920864b588b7135e2f621bbc6090a9a1d2c2ce849506ed01a64fc806910421e3ca9c8a01183d281e20d8415180528162da8c1694031e3c1fe89fd9a8a1f8444e8ef9185d27e603488210f1e0ff44fc873b17c927e641080272b6e214a4f6c40d04fa559c1c3854b2d8101a612e806893d309f490c407584fa39e2034c82107fa009c3cc80752e4a01a4471c89d114a1f8442d9589088e0cf46364069804e1e6403a972510420ff428b8069088d145e19e8c6d1df23202034c82110a61f848b988ef00ea009c3cc85810c221ea418b84a1092a) (q (ReplayFast.packedGroup 6 0x226c44e88a5230623bc42d824f037a2ce47d183ff2ad61dec19d86db0e2219442e98dc71879174e6bb85d28ac735dc65342898bc218bc32685f50c2a229442d84190ca2226c8c18dd1049e06f43a596bb044a0a2421a8fa307fe0c1c4268355076d0a2630a889d1fa20a242b18a6e8c9b16040b5c4190bea185444d9183049e229442d889d11de5aec08082251f460ffc3bd96e1060e2134380836d02d518be0b38b290b7616dc60b8a611845178662c81670bc2303c21185f50c2a226c8c1824f037a333c6e385f50c2a22744778629937a32522f0c3990bea185444d918316be4854662439982ce303a1b2c53f2af10c265c38e9d17d5059e00f81670236370c18496ad1672320462685f30fe23c5a184c1672d5a0c2408d86110f520e643cf8365135d0e662dd85b71a1e348429f806300750c26b5681670236370c1ff84170c221ea45bf8b530be61e7c2b689af0c2a0c24187889b114a36fc42d884707321112144c5bb193d059e62c801f2d5a046c6e18cc5083a18443d489db0a9a059c67f834f0511174e3288f171861158e206841707fa205419d80788a173c5c5ca44f5972a22ec5c944df87fa594a23dcb73168e110c53743e9841a096a1cdc1f723750b9e01d874f0f8106aeb56801e81db17ac30483e901da230a073c609112a06ac07680e7021a083412c41ab8c1222540d58113041a043416341ab881e06ac11f42c7a3160f944dc88c284bf575c3928150848b13d4b87412d8a4604b43d441f5a58a158a0b7c2c1058e0144061401f80160c8c00f41678c0a011e8f780472d6d01e6477807881a7014c9164079a9921ed2023d1ef2dbd007e122800b069a1024a7b801e807712547ca8046803f18a4005834d081205bc00f8083282a0b9c903401f8c5205bc005834d003e102401d807924fa4acc06991bb02ce030424a960913b2097ca1685a30eba3544581416780160d340b7862924fa01e495991bb081250544f79735001610240698167282a59ac07b801f0dc6193c1b394a108261e4c55c403b80160d3415f82c72cf20a04314816f2daa007c30885452e6a120c57c803b07dd05be005834d0c22137c0b791ef18c20ab415a8c7100fa582c0fa80b9267a1814294959719ee4e642f08e8283eb31848f786112ce905be26f839b018218a4005834d0812113c1f28413085e11ec298801f2e2e1254302800b081205bc30a889b230623ec0fa89d90ba6277a0fac1bd298e07d412792a52dc511ee24a847a873718a4005834d003e18442a297351f824254852908706162af41cd862e89bf002c1a6850b0c9a01a426f464d80160d34b3c850a808f1254302957909ca4f2c023450b8c0a002c1a684090c221514b9a844f1c5610bc32696e527564f2c28585288c9b151415f82c7007611ea317caa91d362af2314d691001503f634482f681a7034c95982f681f303f407c87b88bdb0dcc80a45dfa42a332a2eec7711d55174e2d185d30e561b943c145bf8ce2599a2bfc6072b65040e84a902f210e42cc86590cf00e301c4081456584fa190c8dd45178a9a146428b80c28a730b5406b451980a6013c2bb451780f601fca60450b8daa4452272c495275511ee30285290a4e4d3427886a3252d07d69788da503e90dde302825b03d209da174cb1b0b6e2f3200fc01f048907d6afd81f485c719e41de41fd8b9617246c741f389c2139c029971881eb2dcc5a395c3163503462018ba8803f002c191801e815b07f479082111e69007e174800b003e0d3436380c109c9007e005834d05d2007c20480d129ee002c0f980b9015a10241a6847b069a1b1c1bb82c102ce0a0413e80a101ee102430284951fa236e44e394c111fa172c2aa817301ea0b5c4e884db08263a049698517165214c43c941f388120d3423d86c7058e020ca7b837681a30ba4005801f0a1602e4204834d29ee1b1c068960b254606c631e8f7a81a3002c00f82e9092a1814ab486110a1602e40568409069a53dc3ca80a104fa059c28c81f3089e14c41f2841302de5a5c068802b19ee06c40fa86e525a60b8a28cc409085a095c0f483671309142e363834d09cb0b1c26fc2c90c0a1254272942d0a9a530495692e4805f177c017448f80aa563a246c631100111ee22794f7085a5822234c5b71a0d0c5e1098f3a85d3002c19182e885fb1d4c4f542e980160d3400f840905d21b1417e82bb062e59c41ded47705f50c5e17482fd05761b1400586110a8a007c1a6879508120c5c05a92a313ee1b8c196c6d120090c5e2a2831685fb18440058545069a007c17e8e53065a57ac9ee43b184fa50948dd432d8c22002c2a283b085fb18440058545069a007c20482fd089e4f7421695ea85fb0d3418b42e980165cd43088545003e0d343ca8409065a394c17480f72bd659ac49083bd24fa46ec17b82fd049a0ab44fb86e31c92193c1b394a108261e4c84a9087219e0c345f243bd869a4f72174c00b069a1844b9a854508120ec42279095219653dc7e083e5077a0ba417c43bda43a0ab48598dcf210d0ec61a68fb886ef47bc95785a2865b15141a69691062e57ac92c93dc862f3ee47bf8da525b10ba6b0582e793de3dea171c52d165623d459d4289923a14b2143c50b0bc909ee59a85b5166107ce24a860503e509ce901920523125284249416f849a05bc17e41f38f8209cc29493cb0e9e) (ReplayFast.packedGroup 6 0x1ffe2188345113622744529183241a1f8442d87ff083245c432881bd0ba650145d547ff8fc22ef474e91cf081a325a139c00b147609ca3c5c53f0f810d9608e836484e7002c1398b8f0f2a1a865ec85bb05d109ce1a586a10f2a2024204834b239e2274350842b0b6e185461185bb0a62153460b811d092a018c6dc92e5132e13947ca80870ea609ca319c4050c651a862fa85b70f2a10248e783d31002227469092150c2a153466f8b370ba9133e8c194c3242a2eca1ebc53715910f2e3ca8d1a8017002c00f427b86a253da005c00b0f2a0f2c13d8d1a8797002c6cc827b183e09ec5b7827b0b7616dc68095511a2109ee00f827b0a66002c1eb8c63167236645f283cb0f2a32021e5d55107950f5e13d85330a62002c3ca84cf1a1e36641738c2f01ee17d4211825107ae20046ff96b317b1133e13d800b1b3210942f985330a62133c60b871f11fe37fc5c796b30091133e21285f30a6614c40df8dff05d21334267846885d32f14aa882e884f7007c13d878b0d42002a13dc00b0f2a1e2c13d8d990ffe1854404c5f3185d1ffe44d88fb185e17cc21288208f1709ec00587950f1617d430a889b11f6460c3ff8809165e2cec20f88218a7e1c7a404c5f5242a16dc6279551188d1ffe3a98b390b6e3574639478b8bea185444d918304f6108c3c9824f01ee06f42efc53f2c5909ee13d800b0bbe1a866cc8be484f7002c2ef879504f6268459d85bb18c9177e00587950bbe366435045df8bea108c30a889b2306093c0de87ff0f161814982875316fe17d42dd85de8fff17d430a889b11d611a23f8cb2b0b763062186c30d21191f3604581f729ce0bdc13f803481a3101406847bb814a058a3dcd095219e0c3484342e384fa07dc69582e307611ed61a9917c84f709ec2dd85b718bd1e2e4e28b690b6a2dd2234c6111eae16ec23446a1982e16ec59445d58a66343a1ebcb7f0b6e34821e5c5b718e50d6629b8a9a80271114b1288530dca4ed4350400b8f16004c1ac86110baa1ed43d480130f16181400585310b02128424a90c905ce16dc68889d90a9a02042ce875307ae480c1e590008f6b004c3c58359001614c40b345d58f16004c1ac85d500151e2e0098b6e82471a240914703883e2362317c19f0e050f461e283d08703176c31741f5a61e07d21bec38106f91e0e20694f08e9f10645034735803e026a385c4d10f99195e16986568e0310c491e451b8862146a37dc4211c69056e0ad888c8d4310146cb468b877e218a32dc3fd133118ee20c8d828c5f17344864459880a210202bc40d00ad0d662dd8d008027002c009862f0c7614cc5b38459182e14cc2fa83ff11b633243a985b71a0e19b41ac8bc48c7718bc005853300262d9cb9a8c630236105c6e18cc9078618ec280971d0b6e2f14b598d068c5f002c00985310baa059c26f85310c220b9c07b862f0f5219f42fa82510b6e20048c1880711de214448186510e3e32ec69083591e2e583432d467d985e17cc38f88ff120a23bc42d95b51e2e1c445c68c008c5f2ca45bf85f511a5175629885d50e96007c08d87c08bab14c4173811b003d169e8b9850b842206ba26fc417083610645f34459882e10645f24399882a11621acc3ff1bfe268cabe8801041645c2144cdff10a507ce1e184de837f23fc4008e272a3658dcac2872b0dca06f407b87ba802733bc0058013035714cc6734013801614c4009816702d7303c4ed955119fd059e30284952ad21d2c382934d0a9a500c37686bf03e6509a009c00b0356004a00bc427002d00ee0c19278802f1254302918311f6094412780f7037a55e49e586e50f16169a009c24119de1824298853319ce2bbc08d8495007655e429386a30ba9002e0b38581051205ac1cc80170026002c2fa84190c2a226c44e88a5230623bc42d92150ca2142c3cf856d0d1e06fc4d88c372ad656d436e86df129906fe2b6879f0d1e17d430a889b2306485444e88ef0b0258340df89bb18ce55acada86c90e2e1bf449f9620837f15b43cf868f083217d430a889b2306093c0df88a510b6194490a889d11de08942c083ff2ad656d436e86df0dfa1cfc46e835912760994423450b883217d430a88a510b6194444d9183242a22744778c4f0c9a30fa005cbe7083617cc30a889d114a23bc42d800b01e255ac32886db1a562f6a009cb3b163e106c2f9879f2d76185444d889d114a460c477885b049e01ac0094017802e18bc2fa84190c2a226c44e88a523061f84477885b049e19442e98b930c9a142a317cbe71702106c2f989af1aae185419d8bdb01bb199c44e401796762c7c20c85f5166624f4588856d0c2a5aec44d889d114a460c3f0885b049e45ccb7c81af02d201ac708804101ba005a1ccc16b18b1038e9e186fd1a92560c07180dd0dba1b7c4b0416b8732105c0b581670c5e17cc30a889b0cfa1a1c4d7467d8be61854452885b0ca222744778bf52ad656d4005827d069e5352317c39902d60a240b3862e8cb72ecc5d5864dab6a09f41ad840d2bb101be3a9806e8c5f105c61785f50c2a226c44e88a523061f84477885b049e174c5ec86511976002c078956b0bc31b6c69545d387fa45cc101957c873317840b382892a9a185444d83990d0e23d430887a90ba62bba2f0c28919fd174e1a7909e82d7059c5af858102d62ca2144c5e10c5e17d420c82890c2a)))) (q (q (ReplayFast.packedGroup 6 0x2d7c54d8b1b16a6106c37b80e12b2234fc59c8db506760efc16986db1afa2d1a173c45f16be2dec58d8b5308360b9c5bb87371bde549c47f969f0676199c5a342e78a36358c0f781e903ee1504971811b290239cc17389f72dda035222fcb6f165214745bf8b5316be2a6c58d80e108bd1476594851d16522dfc5a98521a44a2dda28ec51d16a62dfc5af8b1b07fe117c63b80d90bc20d9228ecb7f0a3a1ea428d8b528a3b14745898b51167a1504ae18941169d14765bd851b96be2c6c5a380f5077e1d52285c60f08761dc497d851d149903ce0798ac288fb16c40fd800b1a290f36364884a851747c461e4259881a08ac219835b29ba58e41c494a127a60df412a847c83f7096400581fb0b625ab404d41fb851607ec12c800b0b62026ca7783cd10a2214c42c88ef109e309c8c1860b044a17d46e8861519b214cc44c84350e9a342cab595b50bd648e427b8711106a042c2a389770a950f3649c865101363c5c1188a6f05b232ca0aac41101e20552145c5b1001609640fd809b29de0a2c63c809b02362b1ca77850b079a214c3f088ef2ad61b6c5e896f901b234aa1e6c40d013647cc1e6833b03da079c171428b813653bc285840d0c160a2c21a835b1b8e3c243a6808727a648e4963854b0e425372285c91310a631e420b8651196511a6393942883f711a42d881fb001633e20fdc00b03f63e8412c41fb8b622c1a0aad31525f607ec0aa823e8517309c2fa828a899f0d447d9444981e21044ae58627047e21c42e781990d124a4216cc0f1069e09f48dd864305aa12ec05282a129c90966005825905b10f3666c81f317a1096622482590016142c1e685b1099e03c499b8898899f17cc66c83c3099e214c42c884f0c2a37fc5e8450b8892184412c843f0f52002c2d8850a88fb11f47cd450b899a23fc775872b0a422262267c41b2d7d1336477864c88931124234c00b025e0f32224c259001616c4583844919663974b598d1c88932f446ad8cb2808b26cc022865687eb10cc42e43df885a23821e6c5b10135096612c85b10797002c04d425984b2002c2d896b311310ea6423835527790c26205827a85d309f41d88235071909662d8800b19f23664005825905b316c46934259801616c467c971b04b2309c145ccd9242a460c3198bd084b35c6c613835108522f4431994f707b64ef2126c25910ca05720f5c117014e058202bc7330e39002e005800916dd004e13683f500ad002e00f800b2a72002400982e90016163c1d481eb07fe09341e18334849b11144289183049a307a0f5c41b083230820bbc753086208a4207851b06b6575c985817710c205440f584492c220a2c01a838905b20df2126c5f508d1004e00f8009178e002c00480132a72346a009c2e90612002c08c8dc3001217cc1fe824d0c2a14c42db841b19a2004c688430980120c245e343a98ea63632184c2e90012174c60f42e982d60024677424d913a22943f0885b0b4d05ae0048b6f0016097400f80090796002c51d8009183e17cc005834b00122f1c0b587f31d3a58bc653416b8856460ca61921507d64ef46684009801609740b58009165105ae00f816b29de002a0b5c01f00122dfc004830905d2226c8c1958501ee002c47d951b0dca0d14199920d05a6389c395963700d6160430887a902d603c41d4824d07be193c26682af23761d9a1b2d56b16bd0c26004801f16fe0ba444d800b08560d2c16994c285d317d400586150a6214cc5b3811d0d6d05ae44d91832c6e227447787e10d1e22c458a89451696071c07140098012007a024c2e92c6d005e2189286801300240058017061205aca9c811d0c0a012426785310a66305c19a8c2f06ca12541e185f30dca4f2c37d83cd2c49133e3a2872b0ada16dc3f88c03184a0d9424a853f07860ebcba1847709c10f7e20880f1068a4704371824d88220b4c078824c87530b4c3c84309802e00243a980498cda0122139c10f022a00d200bc00904e6002c2fa8309099e18542988335242a070420f8803107e005c1e188db079a0ea439583de899f0c242fa80091136460c234d21506690c262fa800900160c2430a85310ea60f7e08e866d0f8211a2184c16b0016226c8c19171037a192a0b5c273001605aca9c8cfe82d709cc3c085bb02d50ba60de9536802f16eca9c816a801309cc005801705d254e4607811d001230bc2f98b8f07fa1d3c0248615185e300429880138786004a004c11d181e04bc18185810c220e4c2188753005225fc3d486e51f9600243ed88770e7a106c3cf85bb0a6219f460b42e9801654e400b800b068a0ba418488a510b61d3c3288c2f07be3c5c5c243df914a216c44e8667035e0f0c5f4430985d2005c005834504e6229442d889d0c221ea461783df1c8e275c02b8b8285d3227400b800b068a09cc184401784e6002ca9c85f5099e18542dd85310a1605ac00b82e917b1005e20c85bb0bea0ff442088db0fe6337c00b8cc882d705ac673450b8b761d4c28586a10ba70ff442089a32afa1fcc1058d788a17339c08e87c0899f0d1426787530ffd0f7e3f08e9d2df245cc06c83df04da142c5fb43098fc22e1c92b8308899f17d4169889b113a22948c187e111de216c90a88630e9e45c432885d31746133c1f1846290c70b4c6638bad298621361ec91ce908345cc1fe89a3042255f2410d20d0c65) (q (ReplayFast.packedGroup 6 0x5ac2168fb3080e1834aff825b2b9a048425d8d5505ca153c5e146218c42037c23e8d9916bd188623e815f16de21e454d410d8b522dca06fc0df069204320edc8b31cde25ec0c985cd03b5043608687228a9311f459c4501990237bc6264449881a0d7a058c0b102c9043606f96ad01be04342068d9d08e20f8cb8f424d869e0ec2086c10d02bf11f45bf411387fa191c6e285011029043606f85490c42112407388b301e2572c7378199022617240868f55049a0ffc40d815e8c4311f458d454981be11f400585f32d5e2dbc5a9854916ed0d861b081a506c2077c10cc0af0431124697d843b09220aac26994612ace1c84310438f8e6e0f2209ec96b1029037e1c780df027a30f20c8c41b135e16a429b8190827b2b24346813d003e1cd43ed8ac1173e313420a87e3067652bc2d786c718c51f8eac88c6c8fb7103421f8611173e32043d48c4d06be37bc0838c7281bf1cd406f8ad5082e0cf47e187d58a6e329a06fc735071e037c13e959d0b522c0a1afc7272c6652cc3b7876906be592a3e6c27d2b3915266f788fb0c6506461ff85f1088e580c6e2819110a1124621d84910631037e19e838f027a103439a841704023f0c06f896a8923559c0d287d4832323ec24840dfa666214c3f08417067a17c41ff85a92c0637143328fc30a6e2164428822313563834b7c835501be036c42382cf0dc222f446084ef0fc620cc2a4819089231994a9387890e5a12421e5c7372a4d0e3e1e5861108fa2d1c54d8b390f3227d420b87cd071d0f2e23e8a9b16722d4c4fa841d07961f367e187cb86b22dba391c47d168d0c2e11281c10e46092c185830710791f1621a874d0473075cb4540b3a45e1d8499c40278166009c11c40b3896e130c2628f5c814f02cc0538034841f083c79847c181de4cea281c4190a0619422a8c0bd2b490d86aae91d902190c9e47f8801064d065e1b081970aa11e6e05f879a86c70d8c0a8418d82d2063400347bb8bf6349211bc4f3046d1d5623880af0ea91d964e68444869302ec3b241db81e2043408981db024509ce208897b01e208fc1a4819304e51ece08b803487370e6c0ca87828f3714fc0b147918a7e2922238cd9d1ac60f940ea81db08e207dca73476783ca087a3b2c34f0eab358c08d81d503b61d3e0fb815c8e7b47641cd471d8d8a0a0416442d785ae5652381d53b03461bee443821a8d430d3c05d86a08233352c08c81d503b607dc1a4410f868a0a74b1e810f0cad1bbe20880bb12f603c411f82d5032600d408b834f02b91af621a8b6c8d43194c879410f822a043c6de80348cfb02f48cd439b868a0b4c1cd434981760d240ae464d832a069401a464b837a45321cdc99b07350dd6202835703021c541ba87190fa60e94167826288df182c21a92390dda1bcc249810b0ed61b1423742d585aa539a133c26504ce211a321c53d092a178631292e089f348cc27c94da84df15342f38603111e1aac08f826f040e56043a445d39ac6046c6d993b527b24eaa285c87f0a150fa630483e88b77045c3dd446f8e9a11ba295c65d0a5516de301948a86c710c414e825506c5169eb5496e08b1f101469e45219bde026a1d8c27d23760ec46f886428a3b106c3f987e10d0e469a28dc7f31a91140e343885089bb55fca7c4365877e1c0a186d097097a424211cd155097e3d920e6c7cd0276395a0b3c58b20ad02465bd809116de544c54d81670bd251a426e87ed16522dfc4ac8b3901fe372c40288070fbe240ca8d87a701b23f2c96d92b30a62020c186814882cf2a6c58d95db0fe6460c0b389371651059e54d816716fe0f4c6e58b3882cf2a6c51987a5291e2ce4a2e874b16ed03d607080f7124d00363b8857f0eb20032048cb7b01222dba04ec1691285024607a887f01ea2d7c0e680912d5a2ca2048c1cd16a6027459c81cd299a2c6c1ff809111da23dc47c91830ff6216c94091ad11762ddc0be8b471ace575c3e24091839a533458d83652b6a1b6c38880911176146c5a340918f420ffc428885323061f846ff928104722ddc28188290e9615048ad876502ce024228dc91b23e502765a994cd163610e420a86010f4254fc04e879b16ee1bbc940826905023a920e6c1cd16dd13f620884fc8a171e84917899f0bd2142a282c7a10e9637346b3447b8452104435e41cd9536073443f8b52839b18043b8847b165210ec2828b390dee073458d4505882a147c58d959101c234fc19d8db5077e1b6c3d98b4688f710541ff87a10c6a2ce499980ff0f2e21442fc918316ee092c173c74b1ace06f46e6426b8f4254fa0e6c7cb26f503d65bf80f504622dbc5af8b7b07fe17a40e68335299a2a6c20882e71652147c3138b3913ea1cec42888fb1bde026c4e0896527e611ec093826a85cf2d7c1ff895b18ee1ebc29083651672255c36d82d306760be413e8b47117653cc42888eb16e50736a668a9b0822195459487af2d4e2ce207acb7f05ce2dbc5af8b7b1636106c07a8a9b2b121bdcac887f316720cecaf4865702562ca207ac0f52d5e2ca207acb1b16be03d45bb81cd0a362d1a0e6c41b12b65a7c713951b0e665a9c59c845b10a2460c34396372b0a0734282445b88365a7ca8d83ff08b6111c400971281eb2d7c07a851b8a362ce4717864c8a370d1400940f5963603d441488010ea658dc22fc1bd103d0b9e5b78b7f05ce) (ReplayFast.packedGroup 6 0x109cac280f9108d21be29b955689e313c4110486d817a13c478e486b8b6a16a4685448d923253840de848c90cb16bc68348638a8a26d2303c5f10bea302a1ebc607092a55a41eb486183ca246242ec5b51a21213e581879718e5212e2d48ab490831054635483d8b523442419c18f10a120b62d78ae690373c3467946618dca0cec3304817a306214445d4815877e18ea0ebc4270846316a0cbc1d7032d1a0e29b86828fcf1fcc476828e8faf5aec421830f0f3d15be0f0821c867f078c359418fa30623ec007c8172c6d001e1fe84190bea595c0c787f30a3a26ac8c1800722e209442d4833f00d6003c41642b9877e0ae2007c7d70fce003a116c1b9045a15ba3abc757086208e401a47ff954e14dc5e446838d0618523f1c85311751f6e20b841b17411c366f7917911751afe388942683a7074c6fd426791da23dc8c187fb049e02768c1822504a2099c04e46318142153a2eccc230b52309a132c89d0b860632003c78f0832001c13283a089231afc3b54333880a18c2192c0bd1e06138ca7d42d18ea6269207cc0f905a10ae60e7863a824b0204b13411f823e0494248429f87064eda084c2b9055e0422126ccf11bde32fa0ddc369010609341a2801306d2020c12694ef08fa06ec0528b2916a648945bf424d86d2020c308962f049a09b400985d91c8a1ea478483250d79093639a85f108fa06ec3e586151136460c3868b28814b002c126408d814a0a7c046410986660cbc34d81088e4b0fac1ee96388c830a0c457419d833a00d21acc34505a61034ad041bb86d2097404141078c8218f43ad408381be0b7c03c810708fa58141ac80830e4a101c5948b7f03762c6a392c3090105028e2d48b6a810717c40418b291636028c31991830e1b4a045a940839cce16a40414359ac0a2ca41ac842906b61c943f985a916e62424719817d1bf22c6a1accb290be21c348c1889b06b2028a172c2e507191c968c193bd28ba2a72041c083164d0d661ac86148e1b4a044948a8e891b05f493c410780f2037c23e8b5f020e2ca458d878f153616bc5b3827d069e02fc171c6c7059107ae29f81ea820f16a47338b7281472d349128b7081072d3c9128b7480f30b7c06f80790012309c21185f5080e1cd41a8824d091a09ec8be83e3085e58cc5e88cd91a4e3474706810705c60c9c713824f073e423a004c0790146002400f83510106007a051c00b0e1a0b7c00f94df0146108c2fa8bc71a220b8c128824f01ee06f42ef85b51a011c3606f8c1e89e315a410f448d9baa1cd2171c405091908663928d6c80f30b7c06f8219013633e46138417044a17d468a824d07fe10346ea8bd1022618cc19d91830d0e01e412891711a4e214c18381bd1b8e4994423839719b1093623e8b7684330b7c06f870d001609343ed873504320cec041c40d23b2575c05d86a1107a0b8c38e86e3119a020c27895408433002c2fa91d9082e47cc42888592306213c12891710c2a03dc0de85310bbe3f4c6a9849d0fd607dc4d582d502fa08623edc7db0015093600587db171e007c3508ddf04991f6e051801e8e1b303c2fa8423001633bc00f80a3177618cc8c18251049e03dc0de85df19ce354c325c5b519e5184e0888d528433086401a45278d8a1daa271c8ed11ee460c3fd824f0c9637e21ebc7050a7e176c30941118a9a181424a853f017a138c23c896909e6044429342df987a07362a480df039a0f5c2038c8117ca0b7c6ea8351173e01e44009637037a246216fcbe51902101c39a82df0376489462642df8e6a489420385a905be1c345cd845986b658ca16fcddd05be311a1ebd605039b152406f83d718b2137c3f188150fb6116420686110f521ffc2068c4d06b607949e9834f039920561eb8c8101be15241eb8c590fc6137c3ed83ff18ee55ac36d86a08fb7116420688150fb60d6cb198b9b0f1e2b123edc01f0fb61cd240ac40d0342205471994dd158a1c4422e95b4902b1cd40d08815189e2af46228c470a6e3be46c58f770e4e5c2c71b972d1136503c7cf4815a44a073c56589bf18dd1ffe1af8c7288b31ffc4198dd507fe103430887a9189a0d6c9e98b9f08b237ec2d4844710020cec8b881bd18f207363a9969d1c925c84ad8955513d61b1cacf8a0907ca07323ffc8331baa2e7c41985f507fe103408384590b6a5b84223833b00f220048b8839f0f0e319405d86c721e50f5e2a4881507ae206c6ea91d90e9616d45cf87ff18c520f605d94e4906716a439a481b8e6a16a440ac7cd18e51ffeaa387f183ee093237dc1a10df654523f1c0df17c90f5e2d48c7881e70f5c079418d883217d444d889d23061f840c64613817a184a0c6d17104a206348b944e79126139a0c6c18d2df11c365d0922517290b7e8d485cf034208a4203842906b638e416f854e896b094404ec06b013a46b2248c64d0441001e2fa91832c6a45c4128971d1b42071c00342e98e220ba2003c041000d029e053816081bf037c248870d187a12d462c470d89221522346c2a32489124606f84912d2232521b3c70d06cd12ee2168fb2892312ec248868c8e4b1c942a5468d8976581406f86468977037c25d868d1b320d84a6f86218c4233e2346c4bb096a12ec06f8cff003e026c3468aef084a331439b8241079112d625a88848c4316a467944bb8c42037c25d864788fa2d7a25dc47d1636))) (q (ReplayFast.packedGroup 6 0x33fc21186332306093c0de8ccf0b5e33e2007c1170012001c2fa842718b233bc5108ce70c6614cc8c188eb0c2a1e4c1e4852d049e33e444e81010d1e038a003c0090196003c1a28007017a14fc06e4007a9de023404e869f068a004c2fa8117040204bc003920d0c66329a04ec5f5022e34444108d20811b53bc181811707fa17d4097808d013a175453f818d0c29027608e830301d2045c2fa8201025e001c435809d0c2a14c46f4849d022216d464f411186b2476401a409d88320ff41118264811b17d466a8d111a0e34844ff880e801f032c0048345023a03a408b800f017a14fc0b080d92df21fcc8c19171037a1aec0d384970119003e1a2811d29de17d408b82011132027447f880110a618548b892650a6217540de81bf1c4e546c007872b073e1b94b3e8cd88197045c00480cb022234442d495c300f2329a088c11705c6044405e84190bea088c0898dff0c660cec400811922e2138c1eb93c32ad613dc41a85850ab63472088c11110ba3402088c5330bbe184c68340cb80120b8c08b871d0222032c0b684190bea345468d810b19a2073c1b29279194e05f4234410b8c16042a0b6c6110f021ea42248c6d194e3454419845a8197045c00482e30e3a044405e84a10ab214c420c83fd0bea088c10087550d7e0dac0898dff04ce18cc19d8801278655ac443917104a2032c1838835108e16140b686ff044e0e5c3e3436b817a106408b83fd0bea088c0898dff0c660cec400888706d6094235fc0bd083217d408b82df190231e40898365067631343fd874d0d7e4f0a3aac00905c6045c38e811107fa224c2fa8c790e3f063c319471d9aa61c742ea85df194e0ff42fa8d010b5e34546e98ccf19a206f440a45df88320ff42fa82230a66327c63181131bfe177a38ec71d1a0231b4653845b0b5e21444758d148e3b14cc64f8c630512116a309c5a900f1177e319880110a60944932836b860e0dac42342e3822e17d4100809d0c2904660978201022e046405e853101b9046608c80790b52219208cc5d5023214cc42e41199a0e001c64f409d913a1f848b9889b230645c4477841907fa17d444893c30ac2027206ec71d05c650ac8f04009869e00243aa8c0e80130374004811d29de1d540748119017a14fc0b080ef0c26177cb8d4613822e02f408e853f02c20364b7c87fd11f21f8444e82d30eaa088c30a93c32ad6308cae1855b0db616a45fa85c722f613dca1695931839046600494ef0eaa202400487551156037408b811d29de185444e81190f66106c29686e5109a25fa06ec00929de1d5408b855901ba17c42f9971b1082374c30987e281bb18440048117023a53bc3aa80dd017a14fc0b080d92df21ff447c87a9278613e638891c881bb045c455861511322272004c755181e1d5408b80dd1846570c0048bf481bb045c3aa8559116203742f8887481bb045c3aa88b1017a03a427c8be501ba1f345fa467782fa1c4436d857b05ae11dc134942681bb037460f8dff10a622ecb3c86c72d423004150867689f3045c3aa88b1022214fc30887a909f2112443e44f989be2f9461788910c2a5a7c1fe82230e3e3bac60f8583022613e41b6971c916322646a988ab10a6227430a85f1116222ec5fa48b1984e374c60047e397ee22643f18c02915f1034b19436d87fa088c1b5879b0fe623b4b2f917286d70dac1b6946a9157307c2998c168233229442d81170232570c45d810f17f922663f088ef197245cc9e1921d25f1002600485d881bb18543c180dd17e91e0e20b88910c29192e3258ce6883b274c62d841d198d00ae0158782911f03dc44748958fae224e28e8e2f24665be22efc91f0bbd2246200889d26362292447c5f504a21e4c40085310fc250ec0b247fb91da23dc8c187fb04a23f94418488d99e6044467c487d90fa2fd243acc230222309a420cc290222309238fc5f30e3e309a238c91108e11fae2f98f888f67495c5fb47838c9a1e0a3cdc4251269076e6a996ec822f076c1a884090f66076c1a881170fd62f14436879a8fd702ec07485b5179a131c48c81e310e9045e0ed8351017603a42a8815d178a045c2da84c717991ece05d80f1047e257439ec15d03261bbe07487b2892315544b441db8dde2eec0ed83fb0e7a2e3c2fa8841178e53bc5cf860b0fd6210c2998bc507ae2f4415c8a6f02171d3435e86ed0de6124c0858490908710642fa822507f65aec4218615060e227445287d311de216cada836d2af91fae5e685a917a20f5c3f548418e7a2e3c0ed83fb0c221ea45ec8841173e1f5c71795b50e222f1c29991c9178921062fa83fb108218542988bc70a6604745e286b717a20ae47028a6e9083226c4ff920d14dd1cf6b5681db17b25abcb228a6f0e1a2f4233bc7c50069076e5d481db00f216a43e68bcc83b753bc1a28ba9002629bc0ed8bd9244a1cf45e841db90fa2e3a084c677021105560ed81548bab175468d47b18c121ec208ac3fb1081023608a808c8f971f2c04847bb8c0613f20ebc41903ad0d66077835880131604004427b881209ea1b3c5f50f750b5616f8c3a81070da4041407986d201e20bcc17906cd07361b481cc81d303a416a447d840211f2444c41d12c5221e1fe8954910b18144d4487d8232037a0e4c5372aae576a071c1c90fc223bc07148758b5e2f42438c567231e00d207cd183044a) (q (ReplayFast.packedGroup 6 0x100c30a889d11de1dec3be87190e2a04f421383c90a5a170c347816d8d92231a09ec0071901042e00f80071252130407f8801100e23bc481809b1a36329c5258ea72a36100c39687330dce1dec3be871912dd02f65648aff02f6007c5838423021617d40659225044a2b5457184030b5210a45818ddd02da02f4319410b800e184457787a907fe032c3eb8e2f2e6a13e4ada40cb800e2c32041ca6f15c63314ac48cd0808b29bc6008ae30f1e3312003c007037601143b8843928f247c49b986f90eba51840f54007801e1cd40038ad5008a001c998932917ea32240e787d51d350116007800701be011404182df0e6a2ae44ce8417022e3f0a041c0cb01061cd42fa804507fe09f4ace85a9109d032e022800705be228456a4045801e001c06f818c800f11f4003825d0195001e06596ad03f6001c022810b13ea234439a85f10f961852085c0071535011600380451635001e06581e107f6337400387350be24cc409e8223046a095c0e48c6d2666105c19e885110a62244b0189ab10761f84b30880d0e321c541b7818b030220c408587d301b63344167820684af337400387350be22bfc5648417112218544068dff0216214c45d8ae2846b04f466e80070e6a16a42f88b0303923442103c8890b160dd209eccdd000e1cd499883fb0be201145528b9f082e0cf409e41e199ba001c0f087348197003c39a85f1008a032c55c8b8f0392307a065c20726e61cac99481fb008a0da411a878f019508d62f883fb05722b8a103c1fb0be201141038ab9133a2e3c4688227822e1852103c045040e22843c78b9e840f17c41fd82b90b5216bc4278ae302162be20fdccdd03f6081c39a41fb99ba07ec103c00916bd07ee66e81e1808a07820f5c29b240107862f881d797762bbc0e48cee831b33740eb4045801e01120bdc47d153501160bd8161031a11f40f0873508fa17c41fd87cb0c2a229442d88bb0e762ce4022833483c305ec0dfc161153505ee00f809b0be206fc23e818d07f60da40bd8ab9022e185444e88a511de216c3bd8b290e761c445f292dd265205e423d417b803e026c2f8847d082206341fd82b903c2228419a84350e9a4ca459c817b023107860c683352652042c5649735108506fe00f81be814714dc05141bf813617c40c683fb0b52308c15c8cd52652213a0c6c00f19ba06340b08646831b007c04d818d037e33742d88b5e837f0da466e81bf03af2bbc6078c59048223d20dfd37323e211ec994875d02f24b720d5c5a915d5063666e801f0c0e063400f809b0b521854575853719d5063644e88ef19ba26f20bdc2390c5a0784aa5416d978e2a945cf84c1171d05860b681930c5e0584011862c82db25ec15583e3082208fc0bd844a82c318340cf81930c5e09dc163415f8be217cc5bc41198bd65a1a08bc537183d0446216945682031fdcb1140cb94de2e3c6ec8ba8814b2ca40fd8c1e801f003c7d0800b8012029423e800916fe003c0658a3b001e002c23e800907a62c6a065c009037611f45a3847d00122dfc007800908fa002c59c80cb163648941848b528197002c912800908fa003c2008b6f084617d41128b530c6610a405ed18311f60ea412880a7862a546a007c47d00122d7c00481bb0e46002c2fa83fb0012029415c847d16a6029c994800e814f11f400480bd014e029205ec1bb168d029e004847d0016003c59c8b6f0bea0fec23e82b90c162d4c2d488430d7a1d345b985330de61bb4249942716cd003e004847d16fe002423e800f00160294053922516a5029eb53800a801f002423e8b7f001e002c0eb800908fa2d7c5b78009014a11f405385eb0219029e00480a50376002c23e80a70e460fec078888301d216a43eb8b730a66063c1038b6710a23a7c0f540a780121522007c00b08fa00240af8b1b014a2d7c5b783fd112a17d438f8b10801702f4004847d1652097400596b30195002e004847d165200240dd847d00162d1c004847d16be4cc4004847d16362644372834502020024053879f16fd002e23e8009001e0d3c004847d16be0024005847d16362ddc23e80090be204445b780a78012029c14488ba822311f43c18b38814f14c4074811b0a662d4c0538b66820338245b840a78866095c0f681e703ee029a071c853035d032e0048083001622cc464811b279a358a05ec00908fa3664594408d84ba2ca2007c08301be2c82004c0bb000e0d44204800f022e0024298844f0826223c0b1400f817600242fa8117000e0d4430a889d0fc2102422784130f2603dc110823502b900260038351001e1024b498009182d003e3c8886d0aa10026003835100121024b4985b51845002605d800706a21024b4980e9043e131c0f185af184d001e0078345023a53bc05e80070012045c67f808d0a7e1adc310408d811a0b4c2fa80e30c2902f60078345000e002408b855929de047408080bd0a7e058406c8d4919fe1fcc8c1920d01950406007834529de0b4c00380090bea045c046861519fe038e44e884d0fd5027636c8268801f0274007853f017a0d3c06e409d801e001c00481170ab2027467f810b080a032c40087e111de37e49e186770ef9032e4469281198902760078009084e1e042fa81170c220c9439592e71c4e06f447f85790d75003e00780070c9502360d58cee801f045c00480070bea003c62c8cef19ce) (ReplayFast.packedGroup 6 0x222c2d58ce680ef001c615800718fa001c03b8ddd19f501de003804501fe002c00794f311da460c726892f19b501160038b08803f0cf420b93a728b9005e2fc8796801f001c68f400b800e33ea004d699000f002c12e800f0376002cb1786110012007c20680070f52005c1af85d8802f003c0dd800b2c5e002400b808d00ee489402240178016003c169962f081a001c30887a91c8a391c00b408d8146003c0dd800b2c5e18440048077003e103400387a919fe16a4046835f1849023600781bb0012001c3c78b0c801f003c05080bd011a032c43c8ca68197028456a408d814202345d440bd81420732052d5c31a39028600780bd01420294065868508fa2dba065c0a102f502f605080bc815733546cf8c228143032c06d80770be2002c05580a1068610241e991cf2d26227411340a181b6032c055868500ee002c050870d0f1e33446cf80de81431a1403b85f10016001c1208615113623ec0c780a1049902ae06d80cb001602ac1a1840907a65a4c55c40ab81b6032c03b85f100160424704863f0155042604681d68197036c03b85f1000e032c0e48d1a81b701dc2f8808d0016028c06d810906861024b49896b0c2a226c0c78b8e821301dc05180db011a17c44b586151136227447d818f0fc20424085cdef01050426046800b1b3e037c5c340db811a2a9205ec08d08fa057a055c70d15c5029623e808d1635028e04681fa8143367c06f8c06811b11f4051812f0e6a02940c880a100162d4c912808c814b064405080a3025e002c3e580a50c7e1e7a052c00b05a602840c885f3014604bc3e58615113610c45af8343298612ec59440a18146029405580bd0016019403b80a1083610fc097811707921cdc02240a1821202f420d800b00ca0b4c20880a117de14dc06d40a184520282084c0bd00ee002c032870d066a037e08b841b0016036e31f852c814306842a780a1002d02f600580650646303a055c0a5001601940038c2e814b028c03b80bd244a0cd405280bd025e08a400580ab01b609b43ea40db801610c403b82250be20b4c00f86110f3e15b4b5d86150dca1cac07b889b0672460c15282a72c6e06f42c68835047213ac6d8886301b6048a055c12f017a02940058431084e01dc16980ab01be14dc41e40df80161e7cb5d81370dca03dc49940a580ee02f49128335017a01dc21385f100160b4c097801f0c2210c405282410c2a1e4c1e4852d113603dc39586e523065a14b1b82a5054e06f46d8886304721d5c06dc567033e087205ec077017a036c0e78e9b0a6e042a06dc00719bd02f605e800b05a610441148007086222d406d8cbb034218c48d840db801610c43088007087e1ea416983fb1a3611743be85371a8256d436d96bb06761c4417c80f702121dba05ec00b000e0c8c67f40a5868638e2051c00f1536002c0328ab90196002c114807700ca0c8c05180a50836489405e80ab066902f603b80cb244a002c1148323014602f413685a915bd02f62d48ad0814b2b34557826d244a2b62051c00b00ca01dc05180cb08360294055870d066902ae208811901d638dc0d185eb0016065c3ab84990e5615bc1e480ab2e69029603b884b00ee1c3400585a92d4e2b7a051c0cb0016019403b81ab017a2aba03cc3bf2a0101de0048734801711f4103800b167201dc05180a500f2002c097801f0136037c06d870d189a04342d78c6281b7002c62c40a5825e1cd400585a918e5028e005800f159101de09e800b88fa01e4b48800b025e028c03b84250be601e406f873501b60cf407981e12dce3714a9388510a6e1c5438c873311f602943c486e7267e22f44b988a681b7028c005807700f2037c5dd868519dd002e051807700f2037c06d8403084a17cc003800b152a2a1c54886330226088c1b6879b1b420dbc32d410daabe07740cb81270242069c44f40db80f2037c03b842500121cd42f980070c222bbc3d4870d154a2bfc571969f022607743c3836d02cd028e09a812f00f2028c06d809b081610b40b085730219028e03c8161026a04bc03b85f301be007c04d85a901460fd4097801f013610942f9816b0e1a078429b8b4c82d704bc00f809b16b206345a540a3825e007c04d8b5b0146078209ac079001e06fa06dce5302d501de23e807901be100c0c880070016007c04d85f1040e07ac20b82350e760cf40f0885110a6216c6e296030a6e1ffc3f087150e32294c11189ab1a92062c0c0836f01b604fc09a8847059e1b8445e87ab114e13bc149848b0b8e161403b4235800e002c0654207ad2201e20fdc00717b107ae003800b03d62bc20afc0070016007c58e8b71153a057c34141eb800e002c5de96e919e221bc418419183d647fc0c841eb800e002c00f809b0b5234820f0c4170c8901e60078078839b001c65d4191800e2dfa0c6c537071d02961118425067a4ccca93819110a61cb439985831c12558c37388ef0fc210146a493c32b06170c05240bda44a104408c80eb03462b640cb862d0ade159c41640a581b61994411407980f22f940038c2f017a029460f8ef9114a216c0c6887926662e3c6ee8c0e831b01e400f85d881e70fec39d40bd957201e605e81bb039a01e407984c10b52042c912840d19a21164688410b800e346a079c0bd00f206ec0038b0d244a2b8c1ad85a9115e2c0a05ec5f5044a02f408582df01e6))))) (q (q (q (ReplayFast.packedGroup 6 0x393c3f3416197520ff40b08b4714ae37f464487f30a3a026414e8c3c82c32ea41fe89e302c22b5437587af08d6546c347816b191231dc39793c32b061c5c0b6416b8f5e5a9c61e41618bf62ea420c848c82bf05140c5803f1929024e0b080070ab2080465b89e315aa05ac5fa815f013617e403b8ba90316325420c83fd0f42024c65d86eb04ce11ac399872d27860f34a8d418b800e1e9c65b415f800e05ac5fa8cb70bce156410089e30bfa15340af8c950f4a377465d8ba901a217ec213858f1c9e20043f984b5049d057e003854d196e17f40b58bf50bce15641008419005a2ea41fe87a1197617ec0af416b800e32dc2f3929f0f62001c65b809b00ee2ea40b5817b8f4e32520b5cad502cf097461e86f7194d058600394b1196d057e1338e4f0fe60a3a0a2c141000e02c465b4141800e533465b413f905232ba040cc951206201cb8a8b4701022b542358ba8827b17ec3a04131826a5a941a081310d3616fc7c8813e826304d4b528341026204f4178828107b60a7421883b50d4604fe16d8362827b0d047b94135826a10c420882d3045222d41a096a5053a1a541d74135853a04d417783410cae0afc067c0cf029e5a5a09bc41b2e3904d61a096a50cae0a74169811d019e3694afe929d2d2e136c13f93770ce20b0a098c2d323ee4702058c5e9235200b2033c34f0161008e01184f300cd04a60708144824b1dcc3ba815082475d0c29d411987fa4e4caf241178a7a4da2081c7a1020610e4a284103865254aa075c3d921dd037e03f849e81bb001c63e8bd51a5230ac2be8d1681b704bc05ec02d00ee243c0d0809b06ba220201ecf3520da00f484082bf058a1a6406d90a1017a3eec06e84b324e102f6003906d1e6a386c70e80df214a136405e850d0a2a121405682210121037e34c803d095e4a3c9388869027e486c7c082ed1a7242a206ec29902624294a098f8081b7036c405832a81b712a42b840bda0da42a433486991e6a00f4a098f81278a338c4058813072649743e78925096640a4772928b2716080405685810bc63eea052c00b007f001c038803f017a2f546918cb718560d9466d874d08de001c0528cb6817b5ab403840a5ab86347a04ec0071a2d01c601f80710692001c6168c2b06ce1232038c00717aa00fea748071007e32cc2ff8541259e0292049c3fd17ea099cac1403f807e01c40498c2f083217e4246409380e2024c2ff8541259e308c2d580bb069e037450c40938bee106c2464071807e2f445c78ba90a820fec5ec85ff25d24b3c5e6871b29e6037c4768a6f11f6546c372862501760d3c06e966f2322127a01fc54108e100de00386ac805b01dc04d802513160c8c3ca895d1bba24bca5a834d132a1e9c032862d285a35548f290f10b9617244fb9545008e26342a28045005a085c9ee402d8a8a087c15d8071006e040c0a0967b005a3e1c7be803f1ee901c60388f8b006d01c6894916722ca418c8ab80712269019620886890c5a0bda012c077013600944ca8156806f423c83f9027212e0c3401f909a804b001c0128077013600dc3a584110486019439586ad000e2b4c5858ab716022114713403780ee026c012897b006d01be0038ad315da2b841df80da806f36c475a891f132600d2012c16100ee026c01b87530e9610f403b809b006e1d2c2088229010a055c012806f258a078c302849d0d66176cafb852e810b001c05e4037800e01dc04d8085006e181413c86270b96167424d852322ee0114356923907c6104c04e800a806f01dc04d897b082200dc48f85a32aaa27ac225849d0125036e0038ad315c25404580409d800e027418d80db0d8a1d8c6e2870f0db60b5c0a840dbad7a1daa04ec0070755024e0cf8193024501de03b80db0126103c8eb4093800e036c03b9529034208a4ab380eb2a2a46a4ae585c90b9a173c35682d308720e54a3c88f101260bb404e40eb81b654a402240db80ee036ca918081822e036c03b851f01022fd48bb80eb12f6055c7038cbb244a322421882a50eae1d44395833b2a4d045e64a808181b601dca918080810f180c3de408181b6055c05480db02ae087c0438081037a47fc2f48411089605f403b82d3022e381c1a0832f024a104c3728119046204a42fb8789120220fcb448334825329bc03c8d208233036c8ff8e0719fe17dc3c4881b11fd045e06d888b00c247fc03b80db0bd249542c085ff086217a4114841105a6055c45a83f7004a0a940948557050e17ba06dc007196e01dc51d80da8227001c18d40db81b6002c03b825d000e30ac00384030bf20ae466d410d88ca5b9a06dc00700ee011499486ac80ef036ca948077187a036ca5680db0c6e043406d952900ee044c5fa87af1929044e06d952900ee2b52086c0db1c0e54a403b8c970c6e0ffc06d8e0700ee54a456b801717ed008600380208213001c69440dfab8e1dea06dc00700ee032c01080448197001c65b40bd8d5a2c2203bc16100ed02362fb94f880ef47fc0468be500ee02f419e808d0146032c08a815723223002065c85311de53cc61140bd811a2ae2051c007185502368ff840300ee02342fc82b9066a46440ab408d811a02860038c7c811b01dc04685f908061e5a046c045160601dca7988f310721c6c2f4841102ae25ec2258023004a05f41bd85ab15f221c419a407780ee52b403b91ff19e6) (q (ReplayFast.packedGroup 6 0x62e21f81c7008a570c581818b161a1804a878ae311760d94429882901350296202801f179e007c20c81c7008a2004052824f03a62c340e5887f2791074e21f818c839706f42828044814b17ec2fc8b0d014a026a0e3c045038e1e8458641c7880a011449684270f4e2bbc0c58b032b86007c0c684471b8a21444298149230623ec3f08ae32c6e5614a8d8d491bf2071c0e583a1018e1b240208315109106360c58b032b86007c577833b081a0634b7085a710a21a1c564418d8676109c2fd866711fe200419387872c6e2b241cf801315c5062e57784270bf6011449685e702da2c1c9128ae30316007cb4f87872a361cb40c681d30fe6214447696232cbe49920e9c33b0d0e57a4564418dad3e1e1c347840504465b9c2238dc50e32214c36488a70fc2163c45e8d490a8e1b8427d882483170114577816d160e489457181492dea0cec0c58a9b1fce199c400418b86b622ba0bdc33d18e631340398b9e82d70d6c219822b081a0964a5093d30e4209543468a8482c31504b2285d325d1057e2a092ce82a71e84a3f414baa52142a0a4c35b10a2074c42941459b6e200404787e11cfe088209fd4cd00ed04f62a685fd0bce1e843a58d67066e333c5e586a507ce15d436a84928253109cb98410f8a7a04f2081c1c10d15034672482b10ecd032e0be9500815f1e8c0844015850a0052052d5d70432169204bc40d2786560c38886db07120b5c45f4093864e111a015c097015e0d3c04980a5069e02ec0578097081a032c13e90f329c6278472b81791302076c35080ef0dc600ac0a982950c161ea42c9402b82c616ec01586ee819702ec074867d0a7e3c7432681a5092e139c91440af8176087c1a780e903c6247c05780ef03ca057408e822100b60bec0d892071b79025e04b83510812113c1f280e912325384247891e812f3664051827b033e0d44204844f085e04249128234812725ec05d80f108221cf411f408187b64fb202bc0570736007a02bc8bb021e067a000c39d0dfa328439f800126d501267908f3f28e63cda00fc0cb003e2fd404085e70b6e325402492e915a901260498c89019602042f38057196601245a39503197637bc8bc8f168127007c5fa809304ba30f2049c049168e032c040801f17ea180ca458c9507fe10cc9bd80f7259e14c4ae6873b067a215c3ef81490296036404a853d0242059c3a48bc48103015c6598caf0092025a02bc0cb00ae09a42ac8049168e02045d480d1036a06140498c950196007c5fa8e6301ee015c0248b471fe252e41098ad5194e115c19d8128812702045d4801f17ea55846448049168e10542a140818206015e06587a10196007c5fa8057175201242f492e10c0645dc0d989c10b3e144c9f940579976007c5fa80cb2ac23224210817b00922d1c06583c303e6261c09f88528093032c00f8bf500922b540588ba900ae059c64a40578316015c657801f17ea020464a8e531966032c31185ab03190206065801f17ea012456a80b102ce2ea202bc01f17ea032c04986f0809301240a28ba88093012464a801f17ea08c4b22803e8093544c065401f803e2ea40658049192a10641fe816102d632cc3d08cbb244a322402b8caf04da2d1c0af8ad50102005ca8d863f187909b62fc81c31261015e065816100921e8465d801f02d632cc2fc8c9508322ea44f1855901262d1c0e18da728da200440388ef1206560c9e194f90d921bf4332805684d35424657416181222b5400f8ba90092325413680cb04d232cc0248c95003e2ea413c8cbb02da05846574279809232540488ad504d232cc20c80cb04d614146f98c3c84d3024456a8049192a10641348cbb04f2372c97a928101ee322432b8c3c84f3012464a809115aa007c1368ba884d317e40488ad50092325400f8ba904d209b640087e12b12329a134c09115aa524c1454091a972032a024c18b01960124a5c8ad4800f001c0484267800e1712132c00727bd095e0038a74849b001c2de4243800e2eba120c007190d08e60038d04846b001c6914227800e3392103c007194907ee0038b4483d7001c65641e1800e324a0eec00716f5075e0038b18839b001c5b241c9800e2ee20dfc007174d06ee0038aa28357001c5ce41a3800e315a0d0c00717a9067e0038cda8327001c68c4191800e31fa0bcc0071a1905060038c9c8093001c65b80490c7232ea024c01f1752062c653857d291e30f200fc007009232dc2f494871966012400f8cbb244a32240a0950d1929050600f8cbb028a2d1c2138da7100e240c0a08e268093001c00f8cbb084e05145a38cb7009232cc6d3880712061e9c7138c9502831cac0bc404982822b5400f8cbb028a2d1c0c58c9507fe1ebc52b8c3d19121d4c0248179803e32ec0a28b4707fe295c644814115aa1ebc61e9183100e214448196f50cc2546a081c0071a8632da00fc007196e17a43d0801f296e2b5200fc007196e1fb464a8145168e21fc64483c303820ffc20c801f196609ac61e833d01fe52f200fc01f195e051404bc5ad168d007e0038cb70fda32540a28b4710fe32241e183ff0bd20644659801f187a11ec081841102f255cc04b4191800e32dc30087a10bd2186c3b882290e96333c9118bca831b14f464f416d884e17ec41488ff1002389c127872b08bd05ae0038cb70bfa2ea464a87a11976058465785e70a9a) (ReplayFast.packedGroup 6 0x346c6ad801f01920cec19e8667076231b447f81351bde3342064c041000e356c00f841b081a34541fe84472a4e214c39b8dfb19a1031e0208007013a34542d68d110b66320c680408b8116346c0208007013a53345e380c71a220614af287e10ffa214c47c8d5b28d65bd4ac1871106761b6c2b140c7813a53345e383fd0082001c2a0808b1a36179c94f8c1f14ae33440638d151296007c3939208818f05b404e408b813a150404e808b139e3442045c041000e02742dc81171a0101ce3d0860128fd010604e80c700e60104a748d1a80830274045801f2a522f1c06480c700e6334402094e102fa37e43f988fb2c6a37bc60f83611a290326045801f018e01cc04e95290191031e0458145003d01ce008809d0116007ca948bc719de01cc66894a30026307a039c09d0116007c00880731a2a33bc0638c1f023e3a5c6368d1b067a0f2a063c09d0116007ca948bc7082a0ff494085f9039e200493c87e111de05f46a480d904fa50a43bc921880e733bc04e80110116007caeb80731a361e840634073813a022c00f9529178e01040398cd107fa09f407c8c1f0f5e58d463b8c6d0fe61dec1a082e881f3556cad38df12e09022e1b4808b01c702746f28cee8117007c07c80e3178e01041df808b19a103e604e801101f2528c60f809d10fe346c09887af18d903e666883bf0081038e00f8231007e01041df807319a1004e1fe809d10fe346c21381490f5e111c636833b002503265e3809d10fe346ca518c1f0bf6109c246408b80e6345409f809c80e70274b908e49011601cc0ab8bc680e7027443f8d1b2946307c2fd842700e6007c0a282d119de31b40a496f5091a1ebc0c6407383ca02742fe8753260a01c6ae18d10808301046f2809c8083038c00f809d19de010443f8e0719a22f1c0c480731a21010667780e3003e100c68d841b088a214c47794f31a2201048ff8bc6808333bc68d80e3003e106c201844510a623bca798d1110a2460c525809d044608c409b8da10cb623a40b58829008206041b78cd11a2a01c43e994a30bee004406486cd183e524c07c40e381c6051604e9529178e5494203939f0f4e4b0ca898d1b2a420cec6c48531002210ac60f8c6d0bf605146e540e3813a54a45e38cef0316346c0d7812301c634440c48cd12946052460f418b99de0274a948bc7080a21fc6688415031234440c5844110a61f844778df91a9205f42b080d90efe1b6c4f44123883606bc32d88530e2223bc09140e3813a1e8419980e31a35062e19d809d0316004419e8c6d081a047c2d38c1e83170ff4a70817d2bea37e20c4ccef178e05ac1df87cd003d05ae0b5809d082a0ff439381a91a2a062c428844482d7007c1ab816b0312307a0c5c8fb230602749408c1f0c06054c6f78d1a831302742f395031a364aa40b68d1482d7105404e860302a6346cb4f88bb1bde214c4148d148247048c3b7414b803e06245e6406b88361372008c011157201ac42988ef0296007ca798b0302d62a940c5897d160d062e0c58aef008a004455c860300d6214c477814b003e53cc581816b154a054c586870d15c610cc3dd416b808a01ac42988ef0296007ca798b030bce1f8442888fb00222ae43018e9d051e2a6c58394a315c6054c6f78b0c829701ac429801115720114206814b15c6241c6fd8aa4829701ac42888fb00222ae4022816b154a052c5868def12ca2c1a0b5c18b15de10540b5806b10a61f8432d89791bf105ae035885311de1f840c58aef02d61ae4552416b80222ae402289072a522b8c1e18a9a80d701140088ab90c0601ac58687a1087639ec3ce406b83162bbc1ff80111572011420d96f5088a0cec0358ae3078622ec54d801f2a522a9433388ff1bde2c1caae84d32b4d047e04386ab016a047a035c18b15de106cb7a833b00222ae402294a31536194400f89070f322a9458385f700d61cac3c380a58cce23fa035c35b08664914151816b27a60492008c011296a00443d38044802301ac0088a9b014a0da40164011814a071c583801112962bba008c1c7160e17e4052804500222c34519872b0d9e074a008c1c7160e029421380112e622a92008c1c7160e02940228ced15c6102c00841c7814a01142fe81c715de072c57183c103c62a949fd817d2a02522c58141e383962b8c0e0841f038e2bbc052804503061a0493c872b0bf628cc58641cb808a071c57787a7008a17f405287531d8e1da455287112c91071e02285fd014a10640e38ae30ca20f444288b030a9a393c43f8b0c82070c2c08141c7814a0f140e083570806011452b8ea1161a2144135831115910296022801f014a062ca94806b954a01ac57740c78432359a052c18b15de011454d80a506b621fc0638b0d037a070c583875326162b247178462814b2a6c124804515c6072c58687a1014a07e40e340a5808a2a6c0e58b0d0f42575c6b3874b014a1db20e5c18b15de0ffc52b41c79536071c58340c78316031c57741c7838640da0c5cde5008905a63939732818f031c5869637099a2002063c87f008902963b486730a9501ae202892d0832062c05284472c06371442888530cca460c47d87e11a9237e402081c7161a17ec3c3951b2c6e561434786fd0d9201ac0b480c712c1071e20c84050316029422388512306071c02281cb160e4a040e9c87f15c5072eb0187111ad9))) (q (ReplayFast.packedGroup 6 0x558400c825d024e481c1158045007a0f84304825b26f614341ee83db0c321794ab485970a4e054436c80c705e20afa093c22b008a00f41f0860904b64dec286812703fa17942cb86c10ed5049e0fe812d008a190c31e847f045600f41f0860926f614341ee806f000e049c5ae829f026904b601e83e1008a08ac0ab937b0a1a4b8a095ca7d00ba5cca01ec045007a4dea076c01f0306052a034c069203212f481040698962129480e403d808a051429e854128ae07bc0f481f1007a0fcc0378609045604ac13b850d0f5a055c03480b31ac203b40968141815a001a096c1b5230e1d7c39240ed92a64b642298049026d01a6115804507e614340ab85410f5a07a413b812b0a7a07bc0f8806f0c1218643d385e50b2e03b490380690c7a06c423f813703a20ac40964137800e341c57c814119c22efc62e8185026d03b63d3853d07d603b429e854112a64b6402881670f4e01260288053000e05a44d6804904220f041e280c51fe505a615e898082cf00a41c385d70b0e3fd49a08fee81db0fac0b38029000e05a40b581b50b0e03b41098ff51ff63f3c09f416b8e4a1d8c8c341699e623ce47a08fcf268204fa0b3c007015a01740da81d10ec658e20abc5e7222105162f0804482832f1467386f718c504fe6648bc519ce341c20a8118827b04f40bd801e827b16e4679412da5b243da01ec03d2dfe011429e8060807b01149bd860904b61eb401e4127808a182430f403d808a1784022937b0c120ddc32195cd1b3a558412e822b07ee01bc003812d17961674059802f2dda00f4093813480031a5c000413586d204d201ecbcb2dda0da4003803d026b02b402886410ec6012201ecbcb06fa05c43b58069007904b611580450c12096c9bd850d06ee190cae68d9d2ac209741fb806f02ea165c55985e50bce5bb41b480070506048401e838d0ebe01260248ff50422428a024c04904223fb47f98edd1ff101267f890ab2142429c34893b8807b001c0be865902e24d6417f86db009200f4851404984260124797945f1e850486b7680070242049e9ac83ee82430e343af865f04223fd42588ff881db083c7f740b390ce187a022c12701da0f7c0228037105e03b41ef8045006e02cc3a588190c1204842ce412781da0f7c02280370e9602cc7e887050243172c20889c1048d02ce07683df008a02cc21d803682030f7c01b40b381da0f7c0228609024e013c02e8101092a2624ab481130d861ea42a580b2820304b40378121020203b41ef81cd0282089c1e88238825b049c02e804f025a009c09a81d0825b04f4022811301da0f7c0969436827b011408980ed07be1824ab4895f006d04d630485132315049e03781210202330c1f4410181da18240d6819b04ee17ac11d88c281db55840d0806f000e049c0cf83c106ae100c076822303063a7408087f304e204d43ca81930842211c1658ded0db610241a682f8826b0114076842d024e01bc003819f078204f409a8179001e1e542a689d925ca04240de872b11bd04f60708e9d0ff21f7c29a8095028e4dd418f413580de049cae181d712da090a093c121003d03b6022812100de0974ab08127037e07ec16a824103c203b420284170786110442987e12b12081a093c06f000e558412e81a1001609946ab40ed85aa0cf40f04045808a3664005811b024201bc0038dc3003e067c1cc896d1aae003c07681a0824304d40108044819333ac0708bb680f31f942408053043901beb22837f03be394c30495612aba225c10f821b0242049c0be81a709a6013c2398eb509221edc0378623019e1f943ae801100f2032409b8013080a038411987fd11f218a2064c13d0192313209ecc3318aa314c628871b01c211b47d440c987fa46b43f088531176059a03cc0c9172e2e545cd8079172503265dd833d01922ea2037d55d03be087c10d804f024211cc2aa96b70a46134c09388972c8a271caad82a92ac20dfc729806f039206ec0d581bf04860cf41df83fb022a386484090ab10a20c4c5eb406faaba077c10d84d302fa55847af837f1ca601bc0d1819104ce3682037d55d03be086c09084d3024e069cb22817d2ac2394c03781df043605f409e813787fa04da09ece53001504de3fa873a826b03a408d834f1b3a358c1f281e903de08347a5874e823f414c1048f52822f1e8418c40f98b96440a071c3d92b1503265cf8a6f08862f32063c2eb13a9027e2e69044813b27ac92a40718342133c1a880f1294d004e071800d801a345404e8013178e17a402080072e5e16cc680400d813a031c68d800d04d631b2006c08b00220cf404e8013178e01c40638d1b0192307c07f85e904520104003809f001a3342064c2290a9a17a42ee843b278e14349bd40c780e2004c5e38041000e027420d80c7183e399c1379561003e31b466883c507f619441ab885111460f52063c0710a9a02742fe8013178e0104003960d003e0f146fb96e080e3344404e8013178e17a402080070b725cbc6804013818e08c40208007013a004c00f8d5b1a3604f40384013818e0104003808b0022027406487f3230603e460f801319a2045c9498d111a3616e435a8d00822f307c04e80c70bfa05b40a98d1a81f303243f08853018e0104003879903e63342064c0c70082001c04e8df92bca05f40b48d10818f031c68a8041000e022c008809d0f42) (q (ReplayFast.packedGroup 6 0xac006834f0021003600b81130f460032015c02b007200360978015033e002c20a8021003e00b41df81a11a7e003201dc1a1002a067c07896b3082208fc065800e80571d1c00bc109002e08d4015803f002200dc01d968e807f00540cf9225014500ee0158011022600dc22691f4802f042400b80a1007600fc3d4827300160dfc0518015033e0684091963510a2015a01fc0170646028201dc01701420424008803b06fe028c2fd803f002a067c01092b9102e007a01dc011002e02840848015033e0114051803b067604cc010801f010a10ac7d981a10802586428d403b808a028c0088015033e108401d83cf011a002c223802110a2007c01688eb2c6a0684315800e811b0f3c02280a30022028400a819f069a10ac7d981a12c321fcc6a280128077028c00880a1007600fe005834d08563ecc1e981a08077089400a819f0842008400f835707f6499c08a40398056004200bc02b002200840088045060600b406e40158076004401c800b011a028c00a801f07f600fc11a80170242028201fc03b002a00fc01681e50c0a1d4c6e987130ece27acae9955500c2013c116403f802a007c01c800b011a028c20c81dd0076252c04d8d5703421d4c00f81dd0cda0f44007403b802a007c01c800b07f60234051834f0076068401f81dd0256252c1e88235001e1d64336403f811a028c01f85f910c208d201fc03f0076068400a834f011a028c01c800b0832007c3a687c50e06003ca7988ed2306093c12881bd01ee0ee415080bb09aa057201fc03b034200e4005808d0146005400f81090e06003ca79871b11da38bc08680a08077023405180390016106400a801f0462355cae1803f03ba374c0074039811a028c2148039069e049c7d980a10342108c05c81090bf600ec24681dc8077023405180b9021217ec01c81270142108c2148015069e3ecc0d0801f014e06f401d40b99f4200e600a80b903ba00e401681a080730044089808d0146005400f82570f46042401c83d3014100e66e580ff0afa2004b0f88ef0dce1ba4ac193c30cca4cfc38a803881730044089808d0146005400f87a3021224bc0d08e9d0fe654c48c18dcb014102360469607001602e40508015003e04040ee841707a2355c00783f503410406a1e808c81730234a1e808d0c1e02e427f801081730774090812707be02e2046c08d10560772046c08d2d5e02e6008956101710236b578101002100fe0058419046a007c0d0803f2e62077200ac021002202340d086fb03ba0054b5780a2811b0084008812900160d6c04680a30832005409a812d027204242fd96372b0a389c3c481bd0e564c2ca0280a107b20c3c70688532de902361ad9577046a0084008812900160d6c096813d0e561d340468108827b3e6c0f681e700421fc4008412d825a23fa00ac021002204a400583ff06b600540d08135027a5c5408487a9046a58dc8578753037a080c9858df90a3a028200ace33001e00542d68234802b0084008812900160ffc00a81090ea605dc0508e2f0efa1b6c078834f0f8203a407588cb28090056207822906b6242c3ac857f27821a9c36b825f002a0e2209ec021002204a4005813906b604d4b8a82350afe575c9e9854a82730084008812900160d6c0ee943d0f1a1bec0518235034210646e381bd24ea04d6400812d881a3832094c34f28dd029e00f834f080616440518225025a10a47d981270342028474e842308a21fcc0848129230623ec2fd875304a20edc1aa80a7108d04b62c880a3003e100c1a7800b078a04b4095c00b08320f1408487a90eca44bc28180a0817308040d08021003e060c05c812b042604d409bc209205104d6010838a825702e40d08235042602540bc8021003e060c2d6800f08f23fc402d90a11d0e41b205cc1a10042007c0c18113046a04d41e2800b2b8610a400787a3025251acb30871111fe04ac81c8201046a16cc0bc80b908f2509c363857b115a59fa095c1130f4604242fb822b08520084100813725a216cc2bd817908ee509c12a83ad025504de2148347014210943c382b30e565a2a09ac1a10042007c0c18201046a3fc479a804f25a240a40e1885f014504b61ff8fa707a208d4667800e82571024a50412983420424051801f025208d2093c42b0696113c1ee8a2682434ca401b40ed82561f42024c693272100f602280ed0a5214f42a095970c1214bc0908019007a10cc216843707b20f8c037800727ce049ca43934d0eba04acb1c8137036a02b496c8048824f270482440ed81da00f4129806f02374b4c00340ed808a00f4321825302360484216843707b2013c02e80552092168c076800503a103b630494c101d9048609080450c1214bc27987e8824300f412982770aaa5ada01ec03d06ee00f430482370a5d01a609c8feb0416404201ec0450bc2011401e860904b64dec096806908121eb402286431b3a0974076c06f026d01a601e8409008a00f4304825b0c863674096806f000e04844a980532ad203b420687290ce601a410889ac81db01bc022864312a6006496c935b00a6001c0938135000e03b4728412780de011412e95610c86254c00c92d926b61dbc0298007057a190472889e7027a424425290928243006402286090c863674096806f000e049c0598ec9015a016c09081b4824f01bc00381270ec602b402e81d0824f) (ReplayFast.packedGroup 6 0x179c30f854d2e6615dc33f875d00ae38c408a411f8bfe002208cc1371e69045624191970a32015a03bc5e900ee521c04d411393d6521a00ac0152065040e08190c3014e42d2088c0f1013242ca086c0912195042685f80f121b9040e05c80f121610406b97853d09c903fe2f38d4e81fb443c053910a808f0d3c02340fb9abe026a005c4cb001503ce25f800a81e312f400540ef8a6a002a073c4b900150376262800a81ab16cc00540cd8b56002a065c4b3001502e6258800a816712b400540b18956002a057c4a70015029e252800a8147128c00540a18992002a04cc4c30015019e0778066809301b40244097825e02c204ad7250839024e2f4935b009e239a048c4b700150236679801f2b862eea045c525001102162bd8e5b04410106020811e804316e400540059f96022c00580851f7a12dc7e084a51f7e12fc78f850927de18142c082bb1f6a14446c98d910ec63f1c7dd855d06e6001430c8599244600a47d886fd041619ac130824c800b07acb828021000a48e4008815b080e1ea2045c00b010a3ef425b8fc1094a3efc25f8f1f1b26364401dc03b0011021672d8675233a015a03ac745138501c645b8bba80d717f40594065812a002a031c5690159015e1108140808f07dc07e404184260102022c4f102c9009e01384e9001501061058f2a807f176c2aa8539006900ee03f850902ae127a018c46d0017002c015c01729690096a5c8008802f1e9c004400b99ce002c687800900e600c4004802b0f42318c00b8d0b133e34c401240178056341c0188c63001216b400b8b66807315040044031805600b631a80088057343c005c031178a08a4030802d08360024005827d0056332448391b106b636ec88e8e9503321c44ada960311da0cec19e806517be0a8404c402b8016002421f8031178a003c00383ff00563c5c52b885111f637bc04d8965182d002e0058c9e8063002c015841b087e007c206827d00ea0cec57b84610761002e016802b00120fec01c80b1178a002c0188cc9182e17ec3cb96a718c500c6ae180090e1a22ec0188852801700e4004802b29463324386800a807300ec5b383d1182e0fec01580090072341a01dc0090056106c01d809b0e1a33243e1803e8077018411583fb06d2106c004803b00822f142f484110caa147c66491770366001c78b83c306ae25b44e0885118be4fcc1ea872b110901066ab95c316c500ee03080090c0608ac1b4841b0bce15342f2803b007f2f146ab8b668077104471b8381254a00ea01cc41b0ca2214447d83c50bf6252c71380390c7500b6008802b801215040458781005a002401f8c1700564ba201fc161001100b65b383ff007e305c52b8cc90082342c4a5802d003d01061ff803f182e295c664841b001217f43a98707178a05b46ab8d07003e578c28e870118c500fe20d80090c064b3c6838e5d003e16b4685956101ce33242a18bc4807706dc11d9176807306f4395881f013500c668588291a0d00b636582d9178900ae07c85c90bd2179c5e2802b1a0e343cae18e4f003e1fcc47681db1a92560c06c86db01a900ae2f48bc50bce174420c806107fe341c6878d0b2b86489400f8cc9236210340a48c631bf6024a012c87f19921e8420b83030c022f141ff8017000e00941e1802b0676305c0e0830b06aa0d5c048827d081a3a549e983870e4e0ef40be8d0701de1fbc1368173011e342c02394e480571e8400b800710fe1804a3f8cc9078610fc09f402590fe332400383c3178a105c3008add0232054c68340178f423a4c3d08e07178a105ca5c8041182e0044ac480ff0fe6460ca2e824b05ce026a00ac5892189003ea669529004900362418e6b0901002e037809a8013002400580af001a00540cf81dd001e028c0e0841f044a002c00b83c106ae51b4b1b86e51002200c41f8403074a1f4c146831320960282004c0090015003e005800f02261154008400f801e1e8c005400f802a067c0848017001a00ac0ee400b805a028400b800b07f600540cf8415001a077432888511076003c0518a5713ba5634084400f805a028421b800b001a077400b8015033e1054022823519da04243078d5712da068427e800e805b005c0058015033e00340ee8039014600c40164039802e0fec00a819f082a00340ee83c106ae040a018c00b00620cf40088015033e105400681dd002e0f046ab803a8063002c022801707f600540cf8415001a07741e0835704ae08d40e28039002203cc3e48a0310a6215442c87310e7220dc19085c10b5a068400784110bd6004c41389fb0cca1b7401887bf007e05f40bf8187048e098c06c82cd09da03ec066403f86f2272c10a4039802a067c20a8017001a07740aa85c1034100b6084802b99da011411a4017803e005c01080110056101c1a994a502121ed41f1842d014658dc4008e0d00e100ae00681dd002a067c0de81c1038a028c0888234802f007c010801100160ffc0158235002e00540cf800d03ba0f0c7d396ad014500ae0058015033e00340ee8f1700560084008800b07fe00540cf800d03ba0f0c20a885110a6460c47780450146070412580f72a72028418883550e9600b4007800d03ba16e43c58178805b575cb068063012e0682015c00b07fe00540cf800d03ba042452b80450145005e00a819f001a077400583c302121cdc2fb806a801b)))) (q (q (ReplayFast.packedGroup 6 0x2ec362855302a20b7415a80c1006e002401f839d018a004419e8c4c807f48c484240098db60ad415d80c1006e02ec10080f72aba035c21e80d900120bd4017836902ee1bf401f8d7b20d100ce835907f0002426a002c05f00160af40df86c10062030486485130066001202fc13700160af40df8031018202ec288909301a60042019c0c1038a0ad415d82bd2b2e00cc2cd907d211a427c02f9036806700cc09b80bb0226085c2af909f01a22b12005c00b0ec642fa01fc06d26c9002e85d80ff217e068c15e86db000600c406080a90ec2062c09c80b5011e1ac4298800b10e621ec009850701b200fc28990b081ff1b143608125056a0aec01880c1015202d42c0810103221d8407f9143227a446c75886fd0242054c82841018d8a00c43b488fd2302144485840ff824a068c2c081910ec2062c09d8035045e04e42a98151048a1444884911f00024542018c0c1017616040ae803101fe0aec15a87610ec605d48ac913f20e64484000915681ff068c0c980c1016500c606080bb02ea03040d1819302ba06cc01880b3057641cc33781430ec657ba077c0f1227903b605c913c81a703fc068cc73067a078a052c0a5227d00c601880bb00210296078914a80630304072820101de029415d9073216600c4195881123ce160412640a58182039405280c10221029606080ef2195012673680488047048c0e4854d03460cfc6dc81a700c2008c076409d87fa5b6a02dc14b012203747a84047836603440d681e7008e009c10b86af0165011e0d6815d03b6071c06885d1036603e40ee86710ec21b8c04e92df0da607640f2804700b60bcc05281e9123d011e0ae8761013a0764068821701f2068c0d692df0366173c04f81dd008e08f40dc815b0ce21b8c3278f91063a5b541a093dd0021011e0ae8761013a0764068821701f2068c2ce808906d206942068047002206cc0f3815d0ec61d84014959302ae05048598e2d20e503460ae80d10ec606cc11080d3035a040405941e987e210f2068d4290442086c0ec81bd2b4e574c0d980d3034602ec0ae80f90db607742c081c703b655140f482b50ce23e4415d87610dc6167432784d7063a02d415e80f7019e0a6c4c0809507f207ac068812b825600420f5c1eb03db308ca46824a83d715842ae8e77203e404c000900683d306cc0d6822101a602cc110821b0366034c270859b0ed606247b841e780ba489a0f1ccf301ff00c4009400f93ca153410b80fe8013003c004413982720022059c0b30011045608a800880ef01dc00441138226002207fc0ff0011078638480088127024c004406b80d600220efd2ab00110036006800883bb36ac00440ed81da00220edd3690011027604e8008821f043c0044117822e002207cc0f90011027e04f8008810f021c00441d78c8600220e9c923001105660ac800883a339cc00441cd928200220e5cbcb0011072653e8008838f4b0c00441c5a90e00220e1d47f00110706a818008837f4e7c00441bba62200220dbd1a1001106ce9718008835f121c00441ada4aa00220d5d29f001106a69678008834717f400441a18bce00220cfc6030011066e29e800883331e8400441978c3e00220c9c61d0011064630c8008831b185c00440b18162430405390b2816302c404890b082fb06f40be82030436001a0afc15f0011062e284934c831319c433c876a8203040400441878a223afa0c1d0290b12428a0c0d223279905feb97800880b30d3c0b1401b869e014c02c401980360064026874882f7023c109811881a719ec0694179abda35220bbd40900e200420bac1570021034689a8091226100de01b81e500f2065c2a696632e6e4b8c2f386b30a1201842cc822f006a069c28c91be80f300dcae98767016a079403c8201072639243a98eb505fa521c15682b50f4e003c0dc836902ea429c85a80d120e905d6078816da14241bc1e3923f02d903469ff832a806f0344430803681a30344214844f07b656c201bc011011600da0b9c0dd016202447ac405980b205920b6c66304e90406080965d0c8505ae2b59420818f0bfc33c80c682cf032c05c80a71e66425c72d909082c30af415a833082bb188c004415b869e05920abc0ef002505566bb801e82a7488cb88414ba27e03cc7a941499fba3f5c7f080011fc505161ec9496828711d4195412d825a03cc06590b0828342ec0798f42827f3cd407990a082431a5c090413d827a3d6c065914e827b03cc0538f60827318643ec4137aa120022039c073001104d69748008825f5334004410d81723ce2073d43101ca0592031c14f00c502ce084861902220432051c12f016642d405190c28167039c05990b0826717a4004412fa18242cc05790ca81932edc06484050fba3512096cf39014e3cda02ac055253904ae7c590d0825302e4053915c814b0df40dc4097801204bc19d825d00de026c04b931503aa528c56092fb1b7a09da04bc25d02520024a518097067604ac096833d00e20294280412d825204ac00494a3012e2eec6628cff1bde23fc19d866682570024a51825d02560cf400f8c4d0e1a3202095c009294604a412e8095012e2eec1118c59198a007c67f83571bde101439b88ff12021f4c41f83052cc20e9a094d51f0011049e8d6946b0fe61c4447d964d0ed5048eb9980088243050c1d19354821b043485a41158bfa) (q (ReplayFast.packedGroup 6 0xce0b8802b032a0e141c182c1068210f434482e1018d005600280150ec202ec2d180fa802b02ec08180b70902487424187cd13ca19fc04d801527e2060c1b9801e804b358c05e93e7019e0304002819f04b6000401282b701c500960028001033e03ac12d4005804a001400681c509121dda002c21b0136030401a83bb0066026c00280c1006a0eec0c1821b072602d403b82010d8a1d7c15d82b5002a4fc4082811f233a51940e1804b008606e4afe8f82800b026c00280358eda4fbc6af40338206465c3b74005813603041dd818300ee086c0028107233a040c34e875f057a0aec3ad801527e251c41b98154800b070401980730e860eec07281030d8a045c2a583d92b2e0154002403382ba4d242888d5e802f00d479e80cb2185002e08c80d500120804005803f0135002e08c80090402039400b800b00fe00ec9ac80f10066405a00bc0d50012026c08c80e5040200f48508009023e005c0cb85cb0d664d6496940178012080436086c5023e01d40a882bd0042005c000876105b6168c068807f26b201a201ec009002100ee08c870b214100de19e8c808067081482a403182ce424a017c7af2ad656d4a3688d729f100a6097809a801f14240074009823e002401c834f0352039a004c03902ba00ec00380d5006e00c400487630ec200a415d9073006600bc0a44029807200ec00380370052056c0318040807700e41a780bb008a00a201bc09101ba3cdc04880091f7a00ce01c815d029e0004018834f05760bea018c0b30269002607b8039069e058c01880090176001c019821100724292019c0391fed002601c80f700620024019811122a900ce01c80f70062002407890ca8013002401c80b0806303dc01c8031006602c4004c0bb00720d3c9f78009025e1b140da80490ca500ce04c8091216900c605d8007006202441088ff280630244850402f80720d3c0b1802f0132024405d800700620ad480e8211228100c605d800700fa00e402782b52282028c7688ecf0416395c08f905b025e00ca017c039005202ec03e8007056a028c72b811f025e00c4017804f014a082c72f804f014600dc0788efd0066418201bc04f1d9a4164019c595246a4b440d0805e80630844052402fa03603c4811402980720162004c0090399003e09c81968017003c00540278a26488c95f40238112144c0c04005857605a2000c033004e0e4401d800102061d8400280fa8007168c3b081028003009c03d803312a600ec018818d072251c400080030186007423393e50456143409c85570af61d8c0814003800200cc013895300620634a3886db004619c43b182bd010a1b8c00186d1076604e2011c02700760e4408140018066009c01d80310322063400b8199007a254c08a807903b20e4400080bd2b4e080403d81bd011e06c403080b50d1200dc0c486e3052a03dc0ac829b240e00bc15e82b7004600a2017c095087a40f408a81750aca551401783f91aa2308c125880523061f7c42880130022051c07080c90e7613d201ec02700760e4401e82b5020500f6018802700f6259c01980c300a20e4401d8047010200740b789810ec23e441ec803d076a531a023c2bd020500ee018819100660634013839103621b6c030848901be1424000813b00764db40a9822b07da0f9c00194c705620ed201dc07f26b2046a018c027035a0e44059803302ea009c01d807f0362037c02380c300a241cc9ac92d900620e4433887631f220ad415e86e327fa0ef484a86d307b2058409585ed1aa21ee461c403b804e0e440354027806605d402b947300ce009c7c8805728e600ec02d809f004e047c2958047062e001a033c05728e606c40308191027e04b40338153043e001c0bd8dea80cf38840798d36806b028408640338072029c01a811f00da04d405980f90ec216840194035802e06640d880a700da5c4409a80b30ce200d408e8048806b06c41a7813503ea4ed407b812f00da047c0af9711008e001c054859b011206f407486db00c6059401a9545036a1dac15d898100ce0fe446580951aa207b2054c25d03ea0742053c06d00d701ac051406d80364f52035cf9103bd017e2f2851903c213cc0ce4035881a4ff4add803480931b8c9bb832c807f068c0d08516807705cc09e4033869e4fbc32e8162806306840d64029857a003e00780a72281008e09480b9014e122407e901d22460dc4751400f891202bc076400d8002030405a800d090226dc10b8022801703bc8a340018062002c00080c1015202d40d180bb040202f400780610066142409d8035045e488c2cc821b045a0da413e803b005203c481890750a1e204491b90a7073e0f1a01dd0a1216a40ac014839f02d900ce0008032801f00c400080c103220422005c0c1016a002c00740378346247c2cb822f060100ce06081028017030405481a30a9a078410b81a700c24c1411786a9007500263b181c8800b168cb5b87610b960712000c00b056a0aec01880012146420483685110a2642ac0248fba80030ad415e803100020c0c0c38009210a001401440098ec24322002c5810e560e7434b8297103a21dc39f86fd00d61d8c862400180161b143608125057a06fc04582b5057600c406080a9016a068c2c0800503221d843b1818b0052072409d8035045e04e42a98151006600241228511210a41c400090c48013) (ReplayFast.packedGroup 5 0x3c8f040059056068400281d522de003c02e800d129d000e0998039171d0006004801302fe05d40e0802b000600740138001006e002c00a84de806f00dc0084015823e004400584130fb603d48c5400b802256445ec4001823e00440048003005607040bf8013003a009c0cb8001006600e45c78b9f00e247ccb73885110a6215c38888fb0fc21f7c005806f1056042c04d400b823e00240088175032e0004003801500ca002c0a683c501b2009400f400b802200240328f3512a6002a01cc0110f5e2e7a019c01108361bdcac495910fe61ff419d918311f24f0c3888d77003e355c0038097000a392c5f2402780222eec67f8027049200c62be8030804f047c008800901c205d403081970002064c6078c592bb608ac21287f30ff21ff447d87df11f24f0c38880330676025c6bb8007011a019445487890f0a17dc3958027013500ce008811f0012576c3f988fb01c205d44a3817901ee01948c58007086601bc2908cc4803b0704015830304ba00745dd803180222454aed8a2119fe303c36e86df0fe61ff42fd842711f623e43c4878712a24f0a00ec11f04ba05fc0cb8001038200740178c2f00530044ac487fd11f21f8442983fd05220cec09893c300523002017c0112b121ff447c87e110a61fcc47d918301c2027446a833b005e17ecb1b95852a3625d40be80f70dca00e490082af028900be04e833b02624f0c66f80298e2222ec0aa401d84ba07045c7801d000e2f641ff8a5700475a9c537401d83822f6400281bd07fe00660089637100e240c40088ef0bf6106411285c3005d005e00381bd0009005608f8009000e01840c9805725a601ec061801d00a6005408182bd0061000e0bf801101b6001c00180290012004406d8061045204dc0d98033007e009c2848761002d000e08f80090022036c01e817f03a6065c0c9802300322524061807b0005008e08f801102fe064c06d800700ca074c0308229015a04b479a80231bd500f60bf801101b6001c014c0d5005100ee004865905c900e61ff8126802b144c00a400d801a583a013c0272209009613e91a4803300640124005800a087a01ad6a513390056115801527cd00ce0d080612221009e0d092230395004600480108037109c0874009801200e400d91e1017e002200dc03903b6002408f81a9003648b401384d1036e077c08e92c4804f00e400d811f035248b433a942d069e0b22012c01d009a024a00ac089004d003e10b8004801b02240ff81ab010e06bc9628277276900160608025000a018400a848900fe003472b80df23720eec324863d023e0ee40cc876b0436013c99e816b00661ca40d0800f0351))) (q (ReplayFast.packedGroup 3 0x56243f987fd1c9e23e45f2956b0db600a200ec011001e004c099801597b230bc640802f0db62452007c011002604cc18186f700062f62006c011177633fc0188c0e800b004400480130b9604cc12e8005000e002c0068bbb19fe3164aed84250fe623ec2d6809b0042075c37a92e4801b0044004825d001600140038133001a01c45ec87db2dea5b9c1e88dc510a61c4400f86db0fc2096404183c3034204cc847803b00490036008800b00261bdc0c28c811bda1b6c019400b8022004c0d0813319e631cc37b8bcc800b004412e8013034204cc4158097000a0254679959117990016004806f013603340cd800522de) (q (ReplayFast.packedGroup 2 0xc5c783ff0036006404d81cf0045005e00480110836004cac495910fe6460c47d801f013617dc6f787890dca06ec07b92b9006a3002003c011001204cc009800d001e068400e80172b12007c3f9809b11f60354066818f1bde2f940558006802f004c5e68b8f07fe008400b8018803f004408f80130b96) (ReplayFast.packedGroup 1 0x560004004800303b6022c016819b0136033400540038022004c0998005001a003c00380150012066c0098133002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40327 : (runProg 6 (evenMask 217) (s40327,get4 s40327 0) p40327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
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
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h44 h46 h56 h62 h64 h80 h84 h86 h92 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u22 := (R u86 Z1095 86)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s40327 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z3 1)⟩,⟨Z565,Z4491,Z565,Z565⟩,⟨(R u29 Z1506 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2411 109),Z6270,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z125 65),Z3706,(R (R (R Z7412 u16 16) u80 80) u92 92),(R u65 Z125 65)⟩,⟨(R u86 (R u84 Z922 84) 86),(R (R Z4718 u56 56) u120 120),(R u86 (R u84 Z922 84) 86),(R u86 (R u84 Z922 84) 86)⟩,⟨(R Z1760 u102 102),(R (R Z5583 u56 56) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2557 113),Z6426,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z317,Z3883,(R Z7516 u92 92),Z317⟩,⟨(R u86 Z1147 86),Z4884,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1940,(R (R (R Z5757 u56 56) u102 102) u120 120),Z1940,Z1940⟩,⟨(R u49 Z2902 49),Z6614,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z465,Z4187,Z465,Z465⟩,⟨Z1350,Z5059,Z1350,Z1350⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨Z3211,(R (R (R Z6935 u16 16) u80 80) u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3506,Z7259,(R u65 Z23 65)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z4537 u56 56) u120 120),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1566 29),(R Z5284 u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2485 u80 80),(R (R Z6310 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z167 u20 20),Z3762,(R (R (R Z7434 u16 16) u80 80) u92 92),(R Z167 u20 20)⟩,⟨(R u84 Z970 84),Z4761,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1818,Z5616,Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z6470,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4008,Z7589,(R u103 Z341 103)⟩,⟨Z1179,Z4924,Z1179,Z1179⟩,⟨(R u103 Z2021 103),(R (R Z5849 u56 56) u120 120),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z2976 124),(R (R Z6749 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z497,Z4231,Z497,Z497⟩,⟨Z1376,Z5114,Z1376,Z1376⟩,⟨(R Z2238 u108 108),(R Z6128 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3296 124),Z6957,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3581,Z7314,(R u1 Z40 1)⟩,⟨(R Z719 u80 80),(R Z4593 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1627 u16 16),Z5521,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2508 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3814,(R (R Z7453 u16 16) u80 80),(R u84 Z187 84)⟩,⟨(R (R u84 Z1037 84) u92 92),Z4816,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1834,Z5656,Z1834,Z1834⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z6520 u92 92),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z369,Z4071,(R Z7691 u92 92),Z369⟩,⟨(R u86 (R u84 Z1228 84) 86),Z4981,(R u86 (R u84 Z1228 84) 86),(R u86 (R u84 Z1228 84) 86)⟩,⟨(R u103 Z2065 103),Z5980,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z3024 u60 60),(R (R Z6789 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z518,Z4397,Z518,Z518⟩,⟨Z1416,Z5150,Z1416,Z1416⟩,⟨(R (R u44 Z2267 44) u60 60),(R (R Z6173 u16 16) u80 80),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3335,(R (R Z7074 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z7371,Z88⟩,⟨(R u49 (R u1 Z840 1) 49),Z4670,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5546,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z6388,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z262,Z3855,(R (R (R Z7482 u16 16) u64 64) u80 80),Z262⟩,⟨(R u86 Z1124 86),Z4844,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z1865 u108 108),(R Z5708 u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2757 u22 22) u56 56),(R Z6566 u64 64),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z402,(R (R Z4108 u56 56) u120 120),(R Z7775 u64 64),Z402⟩,⟨(R u93 Z1292 93),Z5011,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2152 44),Z6030,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3083 124),Z6848,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z546,Z4450,Z546,Z546⟩,⟨(R u93 Z1488 93),Z5229,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z6224,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3397,Z7149,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3467,Z7206,(R u1 Z8 1)⟩,⟨(R u44 Z574 44),(R (R Z4500 u56 56) u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 (R u86 Z1528 86) 93),Z5261,(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R u109 Z2421 109),Z6284,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3725,(R (R Z7419 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u86 Z927 86),Z4734,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1765,(R (R Z5594 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z6436,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3974,Z7522,(R Z324 u39 39)⟩,⟨Z1152,(R (R Z4894 u56 56) u120 120),Z1152,Z1152⟩,⟨(R u103 Z2004 103),Z5773,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2933 113),Z6658,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z475,Z4203,Z475,Z475⟩,⟨(R Z1355 u92 92),Z5063,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2198 44),(R Z6098 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6941 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3538,(R (R (R Z7296 u16 16) u80 80) u92 92),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4551,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1580 93),Z5302,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2491 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3767,(R (R (R Z7439 u16 16) u80 80) u92 92),(R u84 Z175 84)⟩,⟨Z988,Z4770,Z988,Z988⟩,⟨Z1822,(R Z5624 u102 102),Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z6482,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4026,Z7609,(R u103 Z345 103)⟩,⟨Z1184,(R (R Z4933 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u103 Z2026 103),(R (R Z5865 u56 56) u120 120),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2997 u126 126),Z6770,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z501,(R (R Z4240 u56 56) u120 120),Z501,Z501⟩,⟨Z1383,(R (R Z5123 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u44 Z2243 44),Z6138,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3314 u120 120) u126 126),Z6998,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,Z7323,(R u1 Z44 1)⟩,⟨Z724,(R Z4600 u102 102),Z724,Z724⟩,⟨(R (R Z1631 u16 16) u64 64),Z5526,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z6350,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3822,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z200 1)⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R Z4822 u56 56) u120 120),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u44 Z1838 44),(R (R Z5668 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2682 49),Z6536,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4079,(R (R Z7704 u64 64) u92 92),(R Z377 u16 16)⟩,⟨(R u84 Z1233 84),Z4990,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u45 Z2096 45),Z5994,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z3030 124),(R Z6805 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z525,(R (R Z4407 u56 56) u120 120),Z525,Z525⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5164 u102 102),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2313 109),Z6180,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,(R (R Z7080 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R (R Z7398 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4678 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5553 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),Z6396,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3866,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u86 Z276 86)⟩,⟨(R u86 Z1135 86),(R Z4850 u102 102),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R Z1870 u108 108),Z5716,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2805,Z6578,Z2805,Z2805⟩⟩,⟨⟨(R u1 Z408 1),Z4134,(R Z7816 u64 64),(R u1 Z408 1)⟩,⟨Z1307,Z5020,Z1307,Z1307⟩,⟨Z2171,(R (R Z6042 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z6882 u64 64),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z551,(R (R Z4456 u56 56) u120 120),Z551,Z551⟩,⟨(R u93 Z1492 93),Z5235,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2359 109),Z6240,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3424,Z7174,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3493,(R Z7227 u92 92),(R u1 Z14 1)⟩,⟨(R u44 Z581 44),(R Z4519 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 (R u86 Z1534 86) 93),Z5267,(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨Z2435,(R (R Z6298 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z146,Z3733,(R (R Z7424 u16 16) u80 80),Z146⟩,⟨Z954,Z4740,Z954,Z954⟩,⟨(R Z1788 u39 39),Z5601,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2587 49),Z6444,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3983,Z7536,(R u103 Z330 103)⟩,⟨Z1160,Z4907,Z1160,Z1160⟩,⟨(R u103 Z2009 103),(R (R (R Z5798 u56 56) u102 102) u120 120),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2946,Z6680,Z2946,Z2946⟩⟩,⟨⟨Z483,Z4212,Z483,Z483⟩,⟨(R Z1359 u92 92),Z5072,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2215,(R (R Z6110 u16 16) u80 80),Z2215,Z2215⟩,⟨Z3244,Z6946,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,(R (R Z7301 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z671,Z4563,Z671,Z671⟩,⟨(R u93 Z1590 93),Z5509,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3774,(R (R Z7444 u16 16) u80 80),(R u84 Z179 84)⟩,⟨(R u84 Z1021 84),Z4774,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u44 Z1826 44),Z5637,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2628,(R Z6494 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z354,(R (R Z4035 u56 56) u120 120),Z7649,Z354⟩,⟨Z1196,Z4969,Z1196,Z1196⟩,⟨Z2030,Z5962,Z2030,Z2030⟩,⟨Z3015,(R (R Z6780 u16 16) u80 80),Z3015,Z3015⟩⟩,⟨⟨Z506,Z4369,Z506,Z506⟩,⟨Z1406,(R (R Z5134 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u44 Z2249 44),Z6152,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3320,(R (R Z7053 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R Z7343 u92 92),(R u65 Z64 65)⟩,⟨(R Z748 u16 16),(R (R (R Z4608 u56 56) u102 102) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1654 u92 92),Z5532,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2516 113),(R Z6360 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3842,(R (R Z7465 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R Z1065 u22 22),Z4831,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1848,(R (R (R Z5676 u56 56) u102 102) u120 120),Z1848,Z1848⟩,⟨(R u113 Z2713 113),Z6548,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z382,(R Z4087 u102 102),Z7739,Z382⟩,⟨(R u86 Z1241 86),Z4997,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u109 Z2116 109),Z6008,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3034 124),(R Z6829 u92 92),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z534,Z4428,Z534,Z534⟩,⟨(R u29 Z1473 29),(R (R Z5179 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),(R Z6190 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,Z7085,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,(R (R Z7402 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z883,Z4691,Z883,Z883⟩,⟨Z1735,Z5567,Z1735,Z1735⟩,⟨(R u113 Z2549 113),Z6404,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3875,Z7492,(R u86 Z287 86)⟩,⟨(R u86 Z1139 86),Z4858,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5724 u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2829 103),Z6588,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4152,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1321,(R Z5028 u102 102),Z1321,Z1321⟩,⟨Z2181,Z6054,Z2181,Z2181⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6903,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z557,Z4471,Z557,Z557⟩,⟨(R u93 Z1496 93),Z5240,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),Z6248,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3434,(R (R (R Z7191 u16 16) u80 80) u92 92),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,Z7248,(R u65 Z19 65)⟩,⟨(R (R Z613 u80 80) u108 108),Z4528,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1556 29),Z5276,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2475,(R (R (R Z6305 u16 16) u80 80) u92 92),Z2475,Z2475⟩⟩,⟨⟨Z163,Z3756,(R (R Z7430 u16 16) u80 80),Z163⟩,⟨(R Z959 u20 20),Z4745,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1800,Z5610,Z1800,Z1800⟩,⟨(R u49 Z2591 49),Z6458,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z334,Z4002,(R Z7577 u64 64),Z334⟩,⟨Z1169,Z4916,Z1169,Z1169⟩,⟨(R u103 Z2015 103),(R Z5810 u102 102),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u62 Z2964 62),Z6704,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z491,Z4226,Z491,Z491⟩,⟨Z1364,Z5105,Z1364,Z1364⟩,⟨Z2232,Z6118,Z2232,Z2232⟩,⟨Z3259,Z6953,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,Z7307,(R u1 Z36 1)⟩,⟨(R (R Z695 u16 16) u46 46),(R (R Z4575 u56 56) u120 120),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1594 93),Z5514,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2504 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3799,(R (R Z7449 u16 16) u80 80),(R u84 Z183 84)⟩,⟨(R u84 Z1028 84),(R (R Z4780 u56 56) u120 120),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1830,Z5646,Z1830,Z1830⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6502 u92 92),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z360,Z4050,(R Z7684 u64 64),Z360⟩,⟨Z1200,(R (R Z4975 u56 56) u120 120),Z1200,Z1200⟩,⟨Z2048,(R (R Z5972 u16 16) u80 80),Z2048,Z2048⟩,⟨Z3019,(R (R Z6784 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z510,Z4384,Z510,Z510⟩,⟨(R Z1410 u92 92),Z5143,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u44 Z2257 44),Z6160,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3325,(R (R Z7070 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,Z7354,(R u65 Z68 65)⟩,⟨(R Z772 u80 80),Z4651,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z5538 u56 56) u120 120),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2521 113),Z6368,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,Z3848,(R (R Z7476 u16 16) u80 80),Z247⟩,⟨(R u93 Z1082 93),Z4838,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1856,(R (R Z5694 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2731,Z6558,Z2731,Z2731⟩⟩,⟨⟨Z392,Z4099,Z7746,Z392⟩,⟨Z1278,(R Z5003 u102 102),Z1278,Z1278⟩,⟨Z2136,Z6018,Z2136,Z2136⟩,⟨Z3044,Z6839,Z3044,Z3044⟩⟩,⟨⟨Z542,Z4442,Z542,Z542⟩,⟨(R u93 Z1484 93),(R (R Z5189 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z6200,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3385,(R Z7106 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3671,(R (R Z7408 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z907 u20 20),(R (R Z4695 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1753,(R (R Z5573 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u113 Z2553 113),Z6414,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z302,Z3879,(R Z7500 u64 64),Z302⟩,⟨(R u86 Z1143 86),(R (R Z4864 u56 56) u120 120),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1928,(R (R Z5739 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u103 Z2833 103),(R Z6600 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z452 65),Z4172,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1328,Z5046,Z1328,Z1328⟩,⟨(R Z2185 u108 108),Z6066,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z6931 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z561,(R Z4479 u102 102),Z561,Z561⟩,⟨Z1500,Z5247,Z1500,Z1500⟩,⟨(R u45 Z2395 45),Z6258,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3455,(R (R Z7196 u16 16) u80 80),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3463,Z7202,(R u1 Z4 1)⟩,⟨Z568,Z4494,Z568,Z568⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5257,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2412 109),Z6272,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z126 65),Z3710,(R (R Z7413 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u84 Z923 84),(R (R Z4719 u56 56) u120 120),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1761 u102 102),Z5588,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2558 113),Z6428,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z321,Z3885,(R Z7518 u92 92),Z321⟩,⟨Z1148,(R (R Z4885 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1943,(R Z5760 u102 102),Z1943,Z1943⟩,⟨(R u113 Z2921 113),Z6616,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z471,Z4188,Z471,Z471⟩,⟨Z1352,Z5060,Z1352,Z1352⟩,⟨(R u44 Z2192 44),Z6092,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6936 u16 16) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3521,Z7266,(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4538 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6312 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z172,Z3763,(R (R (R Z7435 u16 16) u80 80) u92 92),Z172⟩,⟨(R u84 Z971 84),Z4763,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1819,(R Z5618 u102 102),Z1819,Z1819⟩,⟨(R u113 Z2612 113),Z6472,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4013 u102 102),Z7591,(R u103 Z342 103)⟩,⟨Z1180,Z4926,Z1180,Z1180⟩,⟨(R u103 Z2022 103),(R (R Z5853 u56 56) u120 120),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z2986 124),(R Z6763 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z498,Z4234,Z498,Z498⟩,⟨Z1380,Z5115,Z1380,Z1380⟩,⟨(R Z2239 u108 108),Z6130,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3297 124),(R Z6958 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3582,Z7316,(R u1 Z41 1)⟩,⟨(R Z720 u80 80),(R Z4595 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1628 u64 64),Z5522,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2509 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z189,Z3818,(R (R Z7455 u16 16) u80 80),Z189⟩,⟨(R u84 Z1038 84),(R Z4817 u102 102),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u44 Z1835 44),Z5658,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u124 Z2668 124),(R Z6524 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z372,Z4075,(R Z7695 u92 92),Z372⟩,⟨(R u86 Z1229 86),(R Z4982 u102 102),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨Z2074,(R Z5988 u92 92),Z2074,Z2074⟩,⟨(R u124 Z3026 124),(R (R Z6790 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z519,Z4398,Z519,Z519⟩,⟨Z1419,Z5152,Z1419,Z1419⟩,⟨(R u45 Z2303 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3337,(R (R Z7076 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,Z7374,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4671,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5547 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z6390,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z265,Z3856,(R (R Z7484 u16 16) u80 80),Z265⟩,⟨(R u86 Z1132 86),(R (R Z4845 u56 56) u120 120),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R Z1866 u108 108),Z5710,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z6568 u64 64),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z404 u80 80),Z4118,(R Z7795 u64 64),(R Z404 u80 80)⟩,⟨(R u93 Z1293 93),Z5014,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z6034,Z2156,Z2156⟩,⟨(R u124 Z3089 124),(R Z6855 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z547,(R (R Z4453 u56 56) u120 120),Z547,Z547⟩,⟨(R u93 Z1489 93),Z5230,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z6228,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3417,Z7150,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3488,Z7217,(R u1 Z10 1)⟩,⟨(R u44 Z575 44),Z4511,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1529 93),Z5262,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6288,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3726,(R (R Z7421 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z929,Z4737,Z929,Z929⟩,⟨Z1785,Z5597,Z1785,Z1785⟩,⟨(R u49 Z2578 49),Z6438,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3975,Z7525,(R Z325 u39 39)⟩,⟨Z1154,Z4897,Z1154,Z1154⟩,⟨(R u103 Z2006 103),(R (R Z5775 u56 56) u120 120),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2934 113),Z6660,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z476,Z4207,Z476,Z476⟩,⟨(R Z1356 u92 92),Z5066,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2199 44),Z6102,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3237 u61 61),(R (R Z6943 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,(R (R Z7297 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4552,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z176,Z3769,(R (R (R Z7440 u16 16) u80 80) u92 92),Z176⟩,⟨(R u84 Z1016 84),Z4771,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u44 Z1823 44),Z5632,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2616 113),Z6484,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4030,(R Z7611 u64 64),(R u103 Z346 103)⟩,⟨Z1193,Z4936,Z1193,Z1193⟩,⟨(R u103 Z2027 103),Z5954,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2999,Z6771,Z2999,Z2999⟩⟩,⟨⟨Z502,Z4250,Z502,Z502⟩,⟨Z1386,Z5126,Z1386,Z1386⟩,⟨(R u44 Z2244 44),Z6140,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3317,(R Z7015 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R Z7331 u64 64),(R u1 Z45 1)⟩,⟨(R Z745 u16 16),(R (R (R Z4605 u56 56) u102 102) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5527,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z6352,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3823,(R (R Z7462 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z1042,Z4825,Z1042,Z1042⟩,⟨Z1841,Z5671,Z1841,Z1841⟩,⟨(R u49 Z2687 49),Z6538,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4080,(R Z7706 u92 92),(R Z378 u16 16)⟩,⟨Z1235,Z4991,Z1235,Z1235⟩,⟨Z2107,Z5996,Z2107,Z2107⟩,⟨(R u124 Z3031 124),(R Z6807 u92 92),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z529,(R (R Z4408 u56 56) u120 120),Z529,Z529⟩,⟨(R u29 Z1468 29),Z5173,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z6182,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3645,(R (R Z7399 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4679 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,(R Z5554 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2530 49),(R Z6398 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3868,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u86 Z281 86)⟩,⟨(R u86 Z1136 86),Z4852,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1871,(R Z5718 u102 102),Z1871,Z1871⟩,⟨(R (R Z2810 u39 39) u56 56),Z6580,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u1 Z420 1),Z4146,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1310,(R Z5022 u102 102),Z1310,Z1310⟩,⟨Z2172,Z6046,Z2172,Z2172⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z6886 u16 16) u80 80),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z554,Z4466,Z554,Z554⟩,⟨(R u93 Z1493 93),Z5236,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2362 109),Z6242,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3427,Z7176,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R Z7238 u92 92),(R u1 Z15 1)⟩,⟨(R u44 Z585 44),Z4525,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1553,(R Z5268 u102 102),Z1553,Z1553⟩,⟨(R u44 Z2440 44),(R (R Z6300 u16 16) u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨Z148,Z3735,(R (R Z7425 u16 16) u80 80),Z148⟩,⟨Z955,Z4741,Z955,Z955⟩,⟨Z1789,Z5603,Z1789,Z1789⟩,⟨(R u49 Z2588 49),(R Z6452 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z331,Z3995,(R Z7538 u64 64),Z331⟩,⟨Z1161,Z4909,Z1161,Z1161⟩,⟨(R u103 Z2010 103),(R Z5801 u102 102),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u62 Z2952 62),Z6690,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z486,Z4215,Z486,Z486⟩,⟨Z1360,Z5102,Z1360,Z1360⟩,⟨Z2229,(R (R Z6112 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3246,(R Z6948 u92 92),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3555,(R (R Z7304 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z692 u16 16),Z4564,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1591 93),Z5510,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z180,Z3793,(R (R Z7445 u16 16) u80 80),Z180⟩,⟨(R u84 Z1022 84),(R Z4775 u102 102),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u44 Z1827 44),(R (R Z5639 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6496 u92 92),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z356,(R (R Z4036 u56 56) u120 120),(R Z7651 u64 64),Z356⟩,⟨Z1197,(R Z4970 u102 102),Z1197,Z1197⟩,⟨Z2041,Z5968,Z2041,Z2041⟩,⟨Z3016,(R (R Z6781 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z507,Z4370,Z507,Z507⟩,⟨(R Z1407 u92 92),Z5137,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u44 Z2251 44),Z6154,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3321,(R Z7067 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R Z7345 u92 92),(R u65 Z65 65)⟩,⟨Z767,(R Z4617 u102 102),Z767,Z767⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z5533 u102 102),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2517 113),Z6362,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3843,(R (R Z7466 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u93 (R u86 Z1070 86) 93),Z4833,(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨Z1850,(R Z5679 u102 102),Z1850,Z1850⟩,⟨(R u113 Z2714 113),Z6552,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z383,(R Z4088 u102 102),(R Z7740 u64 64),Z383⟩,⟨(R u84 Z1244 84),(R (R Z4998 u56 56) u120 120),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u109 Z2121 109),Z6012,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3035 124),(R Z6831 u92 92),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z536,Z4430,Z536,Z536⟩,⟨(R u29 Z1474 29),Z5182,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),(R Z6192 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3368,Z7086,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3653,(R (R Z7403 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R (R Z904 u20 20) u22 22),Z4692,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1736,(R (R Z5568 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2550 113),(R Z6408 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3876,Z7495,(R u86 Z290 86)⟩,⟨(R u86 Z1140 86),(R Z4859 u102 102),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5734 u56 56) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2830 103),Z6590,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4153 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1322,(R (R Z5038 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2182,(R Z6058 u92 92),Z2182,Z2182⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6916 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z558,Z4474,Z558,Z558⟩,⟨(R u93 Z1497 93),Z5242,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),(R Z6252 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3451,(R (R Z7192 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,Z7249,(R u65 Z20 65)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4531,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1557 29),(R Z5278 u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2482 u108 108),(R (R (R Z6306 u16 16) u80 80) u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z164 u20 20),Z3758,(R (R Z7431 u16 16) u80 80),(R Z164 u20 20)⟩,⟨(R Z960 u20 20),(R (R Z4747 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1808 103),Z5611,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2602 113),Z6460,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4003,(R Z7578 u92 92),(R u103 Z335 103)⟩,⟨Z1171,(R (R Z4917 u56 56) u120 120),Z1171,Z1171⟩,⟨(R u103 Z2016 103),(R (R (R Z5813 u56 56) u102 102) u120 120),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u62 Z2965 62),(R (R Z6716 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z492,Z4227,Z492,Z492⟩,⟨Z1368,Z5108,Z1368,Z1368⟩,⟨Z2235,Z6120,Z2235,Z2235⟩,⟨Z3260,Z6954,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R Z7309 u92 92),(R u1 Z37 1)⟩,⟨Z714,(R (R Z4576 u56 56) u120 120),Z714,Z714⟩,⟨(R u93 Z1595 93),Z5516,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2505 49),(R (R Z6337 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3800,(R (R Z7450 u16 16) u80 80),(R u84 Z184 84)⟩,⟨(R u84 Z1031 84),Z4783,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1831,(R (R Z5649 u56 56) u120 120),Z1831,Z1831⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6504 u92 92),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z363,Z4055,(R Z7686 u64 64),Z363⟩,⟨Z1201,Z4978,Z1201,Z1201⟩,⟨(R (R Z2053 u39 39) u56 56),Z5974,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R Z3020 u60 60),(R (R Z6785 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z511,(R Z4385 u102 102),Z511,Z511⟩,⟨(R Z1411 u92 92),(R (R Z5144 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u44 Z2260 44),Z6162,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3326,(R (R (R Z7071 u16 16) u80 80) u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,Z7356,(R u65 Z69 65)⟩,⟨(R Z773 u80 80),(R (R Z4658 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5541,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z6378,Z2522,Z2522⟩⟩,⟨⟨Z249,Z3850,(R (R Z7477 u16 16) u80 80),Z249⟩,⟨(R u93 Z1083 93),Z4839,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1857,(R (R Z5698 u56 56) u120 120),Z1857,Z1857⟩,⟨Z2734,Z6560,Z2734,Z2734⟩⟩,⟨⟨Z398,(R (R Z4105 u56 56) u120 120),(R Z7747 u64 64),Z398⟩,⟨(R u93 Z1281 93),Z5005,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2139 44),Z6020,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3051,Z6840,Z3051,Z3051⟩⟩,⟨⟨Z543,Z4443,Z543,Z543⟩,⟨(R u93 Z1485 93),Z5222,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z6202,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3386,(R Z7117 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,(R (R Z7409 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R Z908 u22 22),(R (R Z4696 u56 56) u120 120),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1754,Z5576,Z1754,Z1754⟩,⟨(R u113 Z2554 113),Z6416,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z303,Z3880,(R Z7511 u64 64),Z303⟩,⟨(R u86 Z1144 86),Z4867,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1934,(R (R Z5743 u56 56) u120 120),Z1934,Z1934⟩,⟨(R Z2835 u120 120),Z6606,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z455,(R (R Z4174 u56 56) u120 120),Z455,Z455⟩,⟨Z1330,(R (R Z5047 u56 56) u120 120),Z1330,Z1330⟩,⟨(R Z2186 u108 108),Z6068,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z6932 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z562,Z4486,Z562,Z562⟩,⟨(R u29 Z1501 29),(R Z5249 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2398 45),Z6260,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3456,(R (R Z7198 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3464,(R Z7204 u92 92),(R u1 Z5 1)⟩,⟨(R u44 Z569 44),(R (R Z4498 u56 56) u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5258,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6276,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z127 65),Z3718,(R (R Z7414 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u84 Z924 84),(R (R Z4720 u56 56) u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1762,Z5592,Z1762,Z1762⟩,⟨Z2575,Z6432,Z2575,Z2575⟩⟩,⟨⟨(R Z322 u39 39),Z3886,(R Z7520 u92 92),(R Z322 u39 39)⟩,⟨Z1149,Z4888,Z1149,Z1149⟩,⟨(R Z1946 u46 46),Z5769,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2927 113),Z6620,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z472,Z4199,Z472,Z472⟩,⟨Z1353,Z5061,Z1353,Z1353⟩,⟨(R u44 Z2193 44),Z6094,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6938 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3524,(R (R Z7293 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4539 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1568 29),Z5297,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6313 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z173 84),Z3764,(R (R (R Z7436 u16 16) u80 80) u92 92),(R u84 Z173 84)⟩,⟨Z979,(R (R Z4764 u56 56) u120 120),Z979,Z979⟩,⟨(R u44 Z1820 44),(R Z5620 u102 102),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2613 113),Z6476,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z343,(R Z4016 u102 102),(R Z7596 u64 64),Z343⟩,⟨Z1181,(R Z4928 u102 102),Z1181,Z1181⟩,⟨(R u103 Z2024 103),Z5856,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 Z2987 124),(R (R Z6764 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z499,(R (R Z4238 u56 56) u120 120),Z499,Z499⟩,⟨Z1381,Z5117,Z1381,Z1381⟩,⟨(R Z2240 u108 108),Z6132,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3300,(R Z6970 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3585,Z7318,(R u1 Z42 1)⟩,⟨(R Z721 u80 80),(R Z4596 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5523 u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z194,Z3820,(R (R Z7458 u16 16) u80 80),Z194⟩,⟨(R (R u84 Z1039 84) u92 92),Z4819,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u44 Z1836 44),(R (R Z5659 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z6528 u92 92),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z374 u16 16),Z4077,(R (R Z7696 u64 64) u92 92),(R Z374 u16 16)⟩,⟨(R u86 Z1230 86),Z4986,(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R (R Z2082 u102 102) u120 120),Z5990,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3028 124),(R (R Z6791 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z522,Z4402,Z522,Z522⟩,⟨Z1425,(R (R Z5153 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u45 Z2305 45),(R (R Z6176 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3339,(R (R Z7078 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R Z7376 u64 64),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4672,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5550,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),Z6392,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3857,(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z270 u22 22)⟩,⟨(R u86 Z1133 86),Z4848,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R Z1868 u108 108),Z5712,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2787,Z6570,Z2787,Z2787⟩⟩,⟨⟨(R Z405 u80 80),Z4119,Z7805,(R Z405 u80 80)⟩,⟨(R u93 Z1299 93),Z5016,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2161 u46 46),Z6036,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6857,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z548,(R (R Z4454 u56 56) u120 120),Z548,Z548⟩,⟨(R u93 Z1490 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3418,(R Z7171 u64 64),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3489,Z7224,(R u1 Z11 1)⟩,⟨Z579,Z4512,Z579,Z579⟩,⟨(R u93 (R u86 Z1531 86) 93),Z5263,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6294 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z139,Z3729,(R (R (R Z7422 u16 16) u64 64) u80 80),Z139⟩,⟨Z936,Z4738,Z936,Z936⟩,⟨(R Z1786 u39 39),Z5598,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2579 49),Z6440,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z328,Z3976,(R Z7530 u64 64),Z328⟩,⟨Z1155,(R (R Z4900 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u103 Z2007 103),(R (R Z5779 u56 56) u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2939 113),Z6664,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z477,Z4210,Z477,Z477⟩,⟨(R Z1357 u92 92),Z5068,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2205,Z6106,Z2205,Z2205⟩,⟨Z3242,(R (R Z6944 u16 16) u80 80),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3545,(R (R Z7298 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4555 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),Z5306,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2493 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3771,(R (R (R Z7442 u16 16) u80 80) u92 92),(R u84 Z177 84)⟩,⟨(R u84 Z1018 84),Z4772,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1824,Z5633,Z1824,Z1824⟩,⟨(R u113 Z2617 113),Z6486,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z347,(R (R Z4033 u56 56) u120 120),(R Z7631 u64 64),Z347⟩,⟨Z1194,Z4966,Z1194,Z1194⟩,⟨(R u103 Z2028 103),Z5956,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z3011,(R Z6778 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z503,Z4251,Z503,Z503⟩,⟨Z1402,Z5127,Z1402,Z1402⟩,⟨(R u44 Z2246 44),Z6146,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3318,(R Z7035 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,(R Z7332 u92 92),(R u65 Z62 65)⟩,⟨(R Z746 u16 16),(R (R (R Z4606 u56 56) u102 102) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1641,(R (R Z5528 u56 56) u120 120),Z1641,Z1641⟩,⟨(R u113 Z2514 113),Z6354,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z218,Z3825,(R (R Z7463 u16 16) u80 80),Z218⟩,⟨(R u29 Z1056 29),Z4827,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1845,(R Z5673 u102 102),Z1845,Z1845⟩,⟨(R u49 Z2688 49),Z6540,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4083,(R (R Z7722 u64 64) u92 92),(R Z379 u16 16)⟩,⟨(R u86 (R u84 Z1238 84) 86),(R Z4993 u102 102),(R u86 (R u84 Z1238 84) 86),(R u86 (R u84 Z1238 84) 86)⟩,⟨(R u109 Z2110 109),Z5998,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3032 124),Z6809,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z530,Z4422,Z530,Z530⟩,⟨(R u29 Z1469 29),(R (R Z5174 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z6184,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3355,Z7082,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3647,(R (R (R Z7400 u16 16) u80 80) u92 92),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4680 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,(R (R (R Z5555 u56 56) u102 102) u120 120),Z1723,Z1723⟩,⟨(R u49 Z2531 49),(R Z6400 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z284,Z3873,(R Z7490 u92 92),Z284⟩,⟨(R u86 Z1137 86),Z4854,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u45 Z1880 45),(R Z5720 u102 102),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u103 Z2827 103),Z6584,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u1 Z421 1),Z4148,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1311,(R Z5024 u102 102),Z1311,Z1311⟩,⟨Z2179,Z6050,Z2179,Z2179⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z6900 u64 64),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z555,Z4467,Z555,Z555⟩,⟨(R u93 Z1494 93),Z5237,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6244,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3430,(R (R Z7188 u16 16) u80 80),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3496,(R Z7240 u92 92),(R u1 Z16 1)⟩,⟨(R Z586 u16 16),Z4526,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1554 29),Z5270,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6302 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z159,Z3739,(R (R Z7426 u16 16) u80 80),Z159⟩,⟨(R Z957 u20 20),(R Z4742 u102 102),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1796 103),(R (R Z5604 u56 56) u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2589 49),Z6454,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z332,Z3998,Z7553,Z332⟩,⟨Z1164,Z4910,Z1164,Z1164⟩,⟨(R u103 Z2012 103),(R (R (R Z5803 u56 56) u102 102) u120 120),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u62 Z2953 62),Z6692,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z488,(R Z4219 u102 102),Z488,Z488⟩,⟨Z1362,Z5103,Z1362,Z1362⟩,⟨Z2230,Z6114,Z2230,Z2230⟩,⟨Z3255,Z6949,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3561,(R (R Z7305 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R (R Z693 u16 16) u46 46),Z4568,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1592 93),Z5511,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2500 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3794,(R (R Z7447 u16 16) u80 80),(R u84 Z181 84)⟩,⟨(R u84 Z1025 84),Z4777,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1828,Z5642,Z1828,Z1828⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6498 u92 92),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z357,Z4046,Z7664,Z357⟩,⟨Z1198,Z4972,Z1198,Z1198⟩,⟨Z2043,(R (R Z5969 u16 16) u80 80),Z2043,Z2043⟩,⟨Z3017,(R (R (R Z6782 u16 16) u80 80) u92 92),Z3017,Z3017⟩⟩,⟨⟨Z508,Z4374,Z508,Z508⟩,⟨(R Z1408 u92 92),Z5138,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u44 Z2253 44),Z6156,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3323,(R (R Z7068 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R Z7347 u92 92),(R u65 Z66 65)⟩,⟨Z768,(R Z4619 u102 102),Z768,Z768⟩,⟨(R Z1656 u80 80),Z5535,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2518 113),Z6364,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3845,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z233 65)⟩,⟨(R u93 (R u86 Z1076 86) 93),(R (R Z4834 u56 56) u120 120),(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z1851,(R (R Z5689 u56 56) u120 120),Z1851,Z1851⟩,⟨(R u113 Z2719 113),Z6554,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z385,Z4094,Z7742,Z385⟩,⟨Z1254,Z5001,Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z6014,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3038,(R Z6837 u92 92),Z3038,Z3038⟩⟩,⟨⟨Z539,Z4431,Z539,Z539⟩,⟨(R u29 Z1477 29),(R (R Z5183 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),Z6194,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,(R Z7094 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,(R (R Z7405 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R (R Z905 u20 20) u22 22),(R (R Z4693 u56 56) u120 120),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1737,Z5571,Z1737,Z1737⟩,⟨(R u113 Z2551 113),Z6410,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3877,Z7498,(R Z295 u102 102)⟩,⟨(R u86 Z1141 86),Z4861,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u109 Z1917 109),Z5737,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2831,Z6592,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z446 65),Z4162,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,Z5041,Z1323,Z1323⟩,⟨(R Z2183 u108 108),(R Z6060 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6917 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z559,Z4475,Z559,Z559⟩,⟨(R u93 Z1498 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z6254,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3452,(R (R Z7193 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,Z7251,(R u65 Z21 65)⟩,⟨(R (R Z615 u92 92) u108 108),Z4532,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1564 29),(R Z5279 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R Z6308 u16 16) u80 80) u92 92),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z165 u20 20),Z3759,(R (R Z7432 u16 16) u80 80),(R Z165 u20 20)⟩,⟨(R u84 Z967 84),Z4750,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z1809 103),Z5612,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2603 113),Z6462,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4006,(R (R Z7587 u64 64) u92 92),(R u103 Z336 103)⟩,⟨Z1172,Z4920,Z1172,Z1172⟩,⟨(R u103 Z2019 103),(R (R Z5839 u56 56) u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2970 u60 60),(R Z6730 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z495,Z4229,Z495,Z495⟩,⟨Z1369,Z5110,Z1369,Z1369⟩,⟨(R Z2236 u108 108),Z6122,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3261,Z6955,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,Z7310,(R u1 Z38 1)⟩,⟨Z715,Z4587,Z715,Z715⟩,⟨Z1604,(R (R Z5517 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u113 Z2506 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z185,Z3810,(R (R Z7451 u16 16) u80 80),Z185⟩,⟨(R u84 Z1034 84),Z4814,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u44 Z1832 44),Z5653,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6512 u92 92),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z365,Z4065,(R Z7688 u92 92),Z365⟩,⟨Z1209,Z4979,Z1209,Z1209⟩,⟨(R u103 Z2061 103),Z5976,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z3022 u60 60),(R (R Z6787 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z512,(R Z4387 u102 102),Z512,Z512⟩,⟨Z1412,Z5147,Z1412,Z1412⟩,⟨(R (R u44 Z2265 44) u60 60),Z6164,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3327,(R (R Z7072 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R Z7361 u64 64),(R u65 Z70 65)⟩,⟨(R Z774 u80 80),(R (R Z4659 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5542 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z6380,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z256,Z3852,(R (R (R Z7478 u16 16) u64 64) u80 80),Z256⟩,⟨(R u93 Z1088 93),(R Z4840 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1860,Z5701,Z1860,Z1860⟩,⟨(R u62 Z2742 62),Z6562,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4106 u56 56) u120 120),Z7757,(R Z400 u80 80)⟩,⟨(R u93 Z1286 93),Z5007,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2150 44),Z6024,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3079 124),Z6842,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z544,Z4446,Z544,Z544⟩,⟨(R u93 Z1486 93),Z5223,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z6218,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3393,(R Z7120 u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨(R u86 (R u84 Z920 84) 86),Z4706,(R u86 (R u84 Z920 84) 86),(R u86 (R u84 Z920 84) 86)⟩,⟨Z1758,(R (R Z5577 u56 56) u120 120),Z1758,Z1758⟩,⟨(R u113 Z2555 113),Z6418,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z305,Z3881,(R Z7512 u92 92),Z305⟩,⟨(R u86 Z1145 86),(R Z4869 u102 102),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1936,Z5746,Z1936,Z1936⟩,⟨(R u49 Z2895 49),Z6608,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z459,(R (R Z4175 u56 56) u120 120),Z459,Z459⟩,⟨Z1341,Z5050,Z1341,Z1341⟩,⟨Z2187,Z6070,Z2187,Z2187⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z6933 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z563,Z4487,Z563,Z563⟩,⟨(R u29 Z1503 29),Z5251,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),Z6262,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3458,(R (R Z7199 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3465,Z7205,(R u1 Z7 1)⟩,⟨Z573,(R (R Z4499 u56 56) u120 120),Z573,Z573⟩,⟨(R u93 Z1527 93),(R Z5259 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),Z6280,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z128 65),Z3722,(R (R Z7415 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u86 Z926 86),Z4733,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R Z1763 u102 102),Z5593,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2576 49),Z6434,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3973,(R (R Z7521 u64 64) u92 92),(R Z323 u39 39)⟩,⟨Z1151,(R (R Z4890 u56 56) u120 120),Z1151,Z1151⟩,⟨(R Z1950 u46 46),(R (R Z5770 u56 56) u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u113 Z2928 113),Z6624,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z473,Z4202,Z473,Z473⟩,⟨(R Z1354 u92 92),Z5062,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2197 44),Z6096,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6940 u16 16) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3536,(R (R Z7295 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4550,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1569 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z174,Z3765,(R (R (R Z7438 u16 16) u80 80) u92 92),Z174⟩,⟨Z980,Z4767,Z980,Z980⟩,⟨Z1821,(R (R (R Z5621 u56 56) u102 102) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z6478,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4023,(R Z7604 u64 64),(R u103 Z344 103)⟩,⟨Z1183,Z4930,Z1183,Z1183⟩,⟨(R u103 Z2025 103),(R (R Z5859 u56 56) u120 120),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z2988 124),Z6766,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z500,(R (R Z4239 u56 56) u120 120),Z500,Z500⟩,⟨Z1382,Z5122,Z1382,Z1382⟩,⟨Z2241,Z6134,Z2241,Z2241⟩,⟨(R u124 Z3309 124),(R Z6981 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R Z7319 u64 64),(R u1 Z43 1)⟩,⟨Z722,(R Z4599 u102 102),Z722,Z722⟩,⟨(R (R Z1630 u16 16) u64 64),Z5525,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3821,(R (R Z7459 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4820,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1837,Z5662,Z1837,Z1837⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6534,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R Z375 u16 16),Z4078,(R Z7699 u92 92),(R Z375 u16 16)⟩,⟨(R u84 Z1232 84),(R (R Z4987 u56 56) u120 120),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2083,Z5992,Z2083,Z2083⟩,⟨(R u124 Z3029 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z524,(R (R Z4406 u56 56) u120 120),Z524,Z524⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R (R Z5161 u56 56) u102 102) u120 120),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6178,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3340,(R (R Z7079 u16 16) u80 80),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R Z7396 u64 64),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4677 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5552 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),Z6394,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z275,Z3861,(R (R Z7486 u16 16) u80 80),Z275⟩,⟨(R u86 Z1134 86),Z4849,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R Z1869 u108 108),(R (R Z5713 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2802,Z6572,Z2802,Z2802⟩⟩,⟨⟨Z406,Z4120,Z7812,Z406⟩,⟨Z1304,(R (R Z5017 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2170,Z6038,Z2170,Z2170⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z6862 u64 64),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z550,(R (R Z4455 u56 56) u120 120),Z550,Z550⟩,⟨(R u93 Z1491 93),Z5234,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),Z6238,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3422,(R (R Z7173 u16 16) u80 80),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R Z7226 u64 64),(R u1 Z12 1)⟩,⟨(R u44 Z580 44),Z4515,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1532 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2424 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z141,Z3730,(R (R (R Z7423 u16 16) u80 80) u92 92),Z141⟩,⟨Z953,Z4739,Z953,Z953⟩,⟨(R Z1787 u39 39),(R Z5599 u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2586 49),Z6442,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z329,Z3978,Z7533,Z329⟩,⟨Z1158,Z4904,Z1158,Z1158⟩,⟨(R u103 Z2008 103),(R (R Z5785 u56 56) u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2942,Z6668,Z2942,Z2942⟩⟩,⟨⟨Z478,Z4211,Z478,Z478⟩,⟨Z1358,(R (R Z5069 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2209,Z6108,Z2209,Z2209⟩,⟨Z3243,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,(R (R Z7299 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4556 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1583 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2494 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z178,Z3773,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),Z178⟩,⟨(R u84 Z1019 84),Z4773,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1825,(R (R Z5634 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2626,Z6488,Z2626,Z2626⟩⟩,⟨⟨Z353,(R (R Z4034 u56 56) u120 120),(R (R Z7642 u64 64) u92 92),Z353⟩,⟨Z1195,Z4967,Z1195,Z1195⟩,⟨(R u103 Z2029 103),Z5960,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3012,(R (R Z6779 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z504,Z4252,Z504,Z504⟩,⟨Z1403,Z5133,Z1403,Z1403⟩,⟨(R u44 Z2247 44),Z6148,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3319,(R (R Z7038 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R Z7342 u64 64),(R u65 Z63 65)⟩,⟨(R Z747 u16 16),(R (R (R Z4607 u56 56) u102 102) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5531,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2515 113),(R Z6358 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R (R Z7464 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u29 Z1057 29),Z4828,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1847,(R Z5675 u102 102),Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z6546,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z380,Z4084,Z7733,Z380⟩,⟨(R u86 (R u84 Z1239 84) 86),Z4995,(R u86 (R u84 Z1239 84) 86),(R u86 (R u84 Z1239 84) 86)⟩,⟨(R u109 Z2115 109),Z6000,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3033 124),(R Z6817 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z531,Z4426,Z531,Z531⟩,⟨(R u29 Z1470 29),Z5178,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),Z6188,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,(R Z7084 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R (R Z7401 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4690,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1733,(R Z5558 u102 102),Z1733,Z1733⟩,⟨(R u49 Z2532 49),Z6402,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3874,Z7491,(R u86 Z285 86)⟩,⟨(R u86 Z1138 86),(R (R Z4855 u56 56) u120 120),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R Z1894 u39 39),(R (R (R Z5721 u56 56) u102 102) u120 120),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2828,Z6586,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z434 65),Z4151,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,(R (R (R Z5025 u56 56) u102 102) u120 120),Z1317,Z1317⟩,⟨Z2180,Z6052,Z2180,Z2180⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R (R Z6902 u16 16) u80 80),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z556,Z4470,Z556,Z556⟩,⟨(R u93 Z1495 93),(R Z5238 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,Z6246,Z2382,Z2382⟩,⟨Z3433,(R (R Z7189 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R Z7242 u92 92),(R u1 Z18 1)⟩,⟨Z593,Z4527,Z593,Z593⟩,⟨(R u29 Z1555 29),(R (R Z5273 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2469,(R (R Z6304 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R Z162 u20 20),Z3741,(R (R Z7428 u16 16) u80 80),(R Z162 u20 20)⟩,⟨(R Z958 u20 20),Z4744,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u103 Z1798 103),Z5607,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2590 49),Z6456,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3999,Z7555,(R u103 Z333 103)⟩,⟨Z1167,Z4911,Z1167,Z1167⟩,⟨(R u103 Z2013 103),(R (R (R Z5807 u56 56) u102 102) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u62 Z2963 62),Z6696,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z489,(R Z4220 u102 102),Z489,Z489⟩,⟨Z1363,Z5104,Z1363,Z1363⟩,⟨Z2231,Z6116,Z2231,Z2231⟩,⟨Z3258,Z6950,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,Z3564,(R (R (R Z7306 u16 16) u64 64) u80 80),Z35⟩,⟨(R (R Z694 u16 16) u46 46),(R (R Z4574 u56 56) u120 120),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1593 93),(R Z5512 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2502 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z182,Z3797,(R (R Z7448 u16 16) u80 80),Z182⟩,⟨(R u84 Z1027 84),Z4779,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u44 Z1829 44),(R (R Z5643 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6500 u92 92),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z359,Z4047,(R Z7666 u64 64),Z359⟩,⟨Z1199,Z4974,Z1199,Z1199⟩,⟨Z2045,(R (R Z5970 u16 16) u80 80),Z2045,Z2045⟩,⟨Z3018,(R (R Z6783 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z509,Z4382,Z509,Z509⟩,⟨(R Z1409 u92 92),Z5141,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u44 Z2255 44),Z6158,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3324,(R (R Z7069 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R (R Z7352 u64 64) u92 92),(R u65 Z67 65)⟩,⟨(R Z771 u80 80),(R Z4620 u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1657 u80 80) u92 92),Z5537,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2519 113),Z6366,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z244,Z3847,(R (R Z7475 u16 16) u80 80),Z244⟩,⟨(R u93 (R u86 Z1077 86) 93),Z4837,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1854,Z5692,Z1854,Z1854⟩,⟨(R u113 Z2720 113),Z6556,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z386,Z4095,Z7745,Z386⟩,⟨(R u29 Z1255 29),Z5002,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,Z6016,Z2133,Z2133⟩,⟨Z3043,(R (R Z6838 u64 64) u92 92),Z3043,Z3043⟩⟩,⟨⟨Z541,(R Z4435 u102 102),Z541,Z541⟩,⟨(R (R u29 Z1483 29) u61 61),Z5186,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2320 109),Z6198,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3382,Z7099,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z113,Z3668,(R (R Z7407 u16 16) u80 80),Z113⟩,⟨(R (R Z906 u20 20) u22 22),(R (R Z4694 u56 56) u120 120),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1752,Z5572,Z1752,Z1752⟩,⟨(R u113 Z2552 113),Z6412,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3878,Z7499,Z300⟩,⟨(R u86 Z1142 86),Z4862,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1927,Z5738,Z1927,Z1927⟩,⟨(R u103 Z2832 103),Z6596,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4171,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1327,(R (R Z5043 u56 56) u120 120),Z1327,Z1327⟩,⟨(R Z2184 u108 108),Z6062,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z6918,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z560,Z4476,Z560,Z560⟩,⟨(R u93 Z1499 93),Z5246,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),Z6256,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3454,(R (R Z7194 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z7255,(R u65 Z22 65)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4534,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1565 29),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6309 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z166 u20 20),Z3761,(R (R (R Z7433 u16 16) u64 64) u80 80),(R Z166 u20 20)⟩,⟨(R u84 Z968 84),Z4755,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1815,(R (R Z5613 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2604 113),Z6464,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,Z4007,Z7588,Z340⟩,⟨Z1173,Z4923,Z1173,Z1173⟩,⟨(R u103 Z2020 103),(R (R Z5843 u56 56) u120 120),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u124 Z2975 124),(R (R Z6733 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z496,Z4230,Z496,Z496⟩,⟨Z1370,(R (R Z5111 u56 56) u120 120),Z1370,Z1370⟩,⟨(R Z2237 u108 108),(R Z6126 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3263,Z6956,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z7311,(R u1 Z39 1)⟩,⟨(R Z718 u80 80),Z4588,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1606,Z5520,Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3813,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u84 Z186 84)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4815,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u44 Z1833 44),(R Z5654 u102 102),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u124 Z2662 124),(R Z6516 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z366,Z4070,(R Z7689 u92 92),Z366⟩,⟨(R (R (R Z1224 u20 20) u22 22) u56 56),Z4980,(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z1224 u20 20) u22 22) u56 56)⟩,⟨(R u103 Z2063 103),Z5978,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z3023 u60 60),(R (R Z6788 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z513,Z4394,Z513,Z513⟩,⟨Z1414,(R Z5148 u102 102),Z1414,Z1414⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z6165 u64 64),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3328,(R (R Z7073 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R Z7369 u64 64),(R u65 Z71 65)⟩,⟨Z776,(R (R Z4660 u56 56) u120 120),Z776,Z776⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5544,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6386,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z258,Z3854,(R (R Z7481 u16 16) u80 80),Z258⟩,⟨(R u86 Z1122 86),Z4842,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1863,(R (R Z5704 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u62 Z2751 62),Z6564,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4107 u56 56) u120 120),(R Z7767 u64 64),(R Z401 u80 80)⟩,⟨(R u93 Z1287 93),(R (R Z5008 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2151 44),(R Z6028 u64 64),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3080 124),(R Z6847 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z545,Z4447,Z545,Z545⟩,⟨(R u93 Z1487 93),Z5225,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z6220,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3395,(R Z7136 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,(R (R Z7411 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u86 (R u84 Z921 84) 86),(R (R Z4717 u56 56) u120 120),(R u86 (R u84 Z921 84) 86),(R u86 (R u84 Z921 84) 86)⟩,⟨(R Z1759 u102 102),Z5580,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2556 113),Z6420,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z308,Z3882,(R Z7513 u92 92),Z308⟩,⟨(R u86 Z1146 86),(R (R (R Z4872 u56 56) u102 102) u120 120),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1937,(R (R Z5749 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u49 Z2901 49),Z6612,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z462,(R (R Z4176 u56 56) u120 120),Z462,Z462⟩,⟨Z1343,(R (R Z5053 u56 56) u120 120),Z1343,Z1343⟩,⟨(R Z2188 u108 108),Z6078,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z6934 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z564,Z4490,Z564,Z564⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5253,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6264,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3460,(R (R Z7200 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40327 ok40327)
