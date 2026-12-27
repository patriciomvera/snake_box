import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s12532 : Store4 := (node (node (node (node (node (lf 1161938600137375748) (lf 1482805) (lf 1908966) (lf 114358336749576)) (node (lf 1171471) (lf 8389140541) (lf 3277077) (lf 9002902910864219226148)) (node (lf 87421443301523) (lf 1062970472298791052) (lf 9298113855443775946768) (lf 87421443301523)) (node (lf 125356406513796) (lf 8389402717) (lf 138550008840236) (lf 125356406513796))) (node (node (lf 13221798021) (lf 1499191) (lf 2007157) (lf 127557845450760)) (node (lf 1187857) (lf 16980091037) (lf 3522871) (lf 127557845844024)) (node (lf 1253401) (lf 12544308438262509879316) (lf 6346391615862070296604) (lf 1253401)) (node (lf 466981) (lf 6510338135) (lf 138550545711156) (lf 466981))) (node (node (lf 139273) (lf 466999) (lf 135805928259798) (lf 14496743446)) (node (lf 12013723795) (lf 141300197728441) (lf 3490145) (lf 12013723795)) (node (lf 972878684850651272) (lf 119311441748167) (lf 116558702215196) (lf 972878684850651272)) (node (lf 1062952877763625100) (lf 1013431976714764496) (lf 138551351017536) (lf 1062952877763625100))) (node (node (lf 9887652990688889487364) (lf 105565532881048) (lf 9445872513899808129212) (lf 14497136710)) (node (lf 117108525703317) (lf 126458200121478) (lf 85771570872336) (lf 117108525703317)) (node (lf 10551960965571011592206) (lf 123159866687640) (lf 116558836432926) (lf 10551960965571011592206)) (node (lf 4362461229) (lf 15906676901) (lf 1900667) (lf 4362461229)))) (node (node (node (lf 1204359) (lf 101716973740197) (lf 1941613) (lf 17180983304)) (node (lf 3154370575) (lf 4094009373) (lf 3391773) (lf 140753058955300)) (node (lf 118208171548823) (lf 794705) (lf 1179664) (lf 118208171548823)) (node (lf 127005875364007) (lf 8389369885) (lf 105564793733166) (lf 127005875364007))) (node (node (lf 10134560903) (lf 93696104730989123407757334) (lf 68727329169461) (lf 114358605185036)) (node (lf 5435957261) (lf 4228309039) (lf 3375425) (lf 1044949475913236548)) (node (lf 101715094462613) (lf 134704738771093) (lf 7895981168451274506268) (lf 101715094462613)) (node (lf 11745468587) (lf 778271) (lf 105565330604086) (lf 11745468587))) (node (node (lf 684626317392527492) (lf 466997) (lf 7986913337) (lf 14496858148)) (node (lf 29139004497941) (lf 140750441922744) (lf 3449251) (lf 29139004497941)) (node (lf 1302683) (lf 135804250415303) (lf 138548935098396) (lf 1302683)) (node (lf 7449468943) (lf 1153045214430691536) (lf 123159530176596) (lf 7449468943))) (node (node (lf 95118293049483) (lf 1548467) (lf 17249042624) (lf 17181573200)) (node (lf 117108525670533) (lf 5436383241) (lf 6420241635954756255760) (lf 117108525670533)) (node (lf 122606218043535) (lf 778323) (lf 138549069316126) (lf 122606218043535)) (node (lf 532525) (lf 16040927463) (lf 127554355945508) (lf 532525)))) (node (node (node (lf 10000343173) (lf 134702591025317) (lf 16980484269) (lf 972868788104249352)) (node (lf 96216999387271) (lf 12953559213) (lf 3359007) (lf 1044949473899970598)) (node (lf 118208171532435) (lf 15101206673) (lf 94568200896536) (lf 118208171532435)) (node (lf 126455515504774) (lf 15101304989) (lf 1425454) (lf 126455515504774))) (node (node (lf 11208351879) (lf 9076653869361651925158) (lf 134705544077493) (lf 114358739402766)) (node (lf 936828446616682632) (lf 12953575599) (lf 3547567) (lf 1108004268877463622)) (node (lf 119309428007063) (lf 9003002018649834406036) (lf 7084369465202851627036) (lf 119309428007063)) (node (lf 24741897609229) (lf 1843297) (lf 1490998) (lf 24741897609229))) (node (node (lf 83572548509828) (lf 4362543129) (lf 2072827) (lf 130853024677926)) (node (lf 83418980840614172431630340) (lf 125358554259588) (lf 3391869) (lf 83418980840614172431630340)) (node (lf 10478164998020038606868) (lf 9076798002144061571222) (lf 9297933719155262193694) (lf 10478164998020038606868)) (node (lf 131404458746023) (lf 1925351) (lf 1753174) (lf 131404458746023))) (node (node (lf 9731940485) (lf 1564827) (lf 141304157438144) (lf 16510681206)) (node (lf 7822230218758660702340) (lf 15906513093) (lf 95667175669776) (lf 7822230218758660702340)) (node (lf 999903581552459918) (lf 1810587) (lf 100067101294636) (lf 999903581552459918)) (node (lf 1466419) (lf 16040911047) (lf 76974940848136) (lf 1466419)))) (node (node (node (lf 11074117765) (lf 9002857885867424759956) (lf 16040935598) (lf 9002839845076273135624)) (node (lf 711647915559436422) (lf 12685058205) (lf 3424565) (lf 140753058971686)) (node (lf 6715326495144419672198) (lf 16309199059) (lf 116558433779736) (lf 6715326495144419672198)) (node (lf 2617548809) (lf 2072797) (lf 116560312827956) (lf 2617548809))) (node (node (lf 13356032135) (lf 9076653868811560468630) (lf 1103514964915290292) (lf 101165002326036)) (node (lf 1543675923) (lf 12819226783) (lf 3424599) (lf 9076897076931306881104)) (node (lf 119309428007049) (lf 1761367) (lf 9298023790048298139676) (lf 119309428007049)) (node (lf 846771849111306380) (lf 193520556818512) (lf 116561118134336) (lf 846771849111306380))) (node (node (lf 13624270987) (lf 106115288703129) (lf 14020088513050675216444) (lf 108864805060676)) (node (lf 117108525670547) (lf 15436792007) (lf 3539325) (lf 117108525670547)) (node (lf 990878240020267148) (lf 123709622493337) (lf 7084369466302363254814) (lf 990878240020267148)) (node (lf 1071952929991475342) (lf 15638241477) (lf 127553751810056) (lf 1071952929991475342))) (node (node (lf 95118293049477) (lf 1548349) (lf 3449251) (lf 1044926384021225508)) (node (lf 47832447000599) (lf 15906414733) (lf 98965710602256) (lf 47832447000599)) (node (lf 125906229436549) (lf 1826971) (lf 116559775957036) (lf 125906229436549)) (node (lf 16308936883) (lf 15503777959) (lf 90169080578056) (lf 16308936883))))) (node (node (node (node (lf 1106053) (lf 93091568025198314593337380) (lf 1908964) (lf 14496628744)) (node (lf 25840603766799) (lf 4094074925) (lf 3277079) (lf 127557845680164)) (node (lf 100615582834835) (lf 1062970471896088716) (lf 116557896908816) (lf 100615582834835)) (node (lf 1026919682631049348) (lf 6510321693) (lf 98967723868206) (lf 1026919682631049348))) (node (node (lf 7231862348606289805445) (lf 93696104730989123407855654) (lf 8389566549) (lf 1099005861554978824)) (node (lf 1140973577) (lf 4362592311) (lf 3359035) (lf 140751985377336)) (node (lf 1261038683667218452) (lf 119311307530437) (lf 86871887822876) (lf 1261038683667218452)) (node (lf 303113) (lf 794719) (lf 7822284278442500816950) (lf 303113))) (node (node (lf 204809) (lf 35737953542169) (lf 135805928128694) (lf 15570485270)) (node (lf 14161207443) (lf 106115624304824) (lf 3514795) (lf 14161207443)) (node (lf 237595) (lf 119311441748119) (lf 117658213859356) (lf 237595)) (node (lf 3154468903) (lf 1153045214564942040) (lf 1572928) (lf 3154468903))) (node (node (lf 86321394720907) (lf 516147) (lf 9335178535360133824700) (lf 15570878534)) (node (lf 99516071190661) (lf 5436399685) (lf 6641539514444890226704) (lf 99516071190661)) (node (lf 10551960982613777399830) (lf 123159866671256) (lf 123155906297886) (lf 10551960982613777399830)) (node (lf 3154485265) (lf 16443547845) (lf 2056424) (lf 3154485265)))) (node (node (node (lf 80273610948740) (lf 101716973740181) (lf 16980484331) (lf 972867688592605192)) (node (lf 87420906365067) (lf 8389107757) (lf 3440925) (lf 1044936279760240678)) (node (lf 100615582834823) (lf 663569) (lf 138548129792016) (lf 100615582834823)) (node (lf 127005338427527) (lf 15101305045) (lf 116559910174766) (lf 127005338427527))) (node (node (lf 11208302727) (lf 101717107957927) (lf 134706483601589) (lf 14496661516)) (node (lf 5435957257) (lf 4228309023) (lf 3408193) (lf 1108013064836268100)) (node (lf 119307280507029) (lf 134704470204565) (lf 94568469331996) (lf 119307280507029)) (node (lf 11745452171) (lf 15101321431) (lf 116560447045686) (lf 11745452171))) (node (node (lf 79174032212100) (lf 3825639449) (lf 206716105818168) (lf 15570599972)) (node (lf 46731190542357) (lf 140750441906360) (lf 3539321) (lf 46731190542357)) (node (lf 1269907) (lf 119311441649815) (lf 1277980) (lf 1269907)) (node (lf 96218744414351) (lf 1892581) (lf 1736788) (lf 96218744414351))) (node (node (lf 10537246859) (lf 1548459) (lf 141304157438144) (lf 1900760)) (node (lf 117110136348821) (lf 1663115) (lf 7084324422609508073488) (lf 117110136348821)) (node (lf 855771350710796430) (lf 1827037) (lf 7084333445201925619756) (lf 855771350710796430)) (node (lf 368657) (lf 15638257863) (lf 1107975676541976612) (lf 368657)))) (node (node (node (lf 11074084997) (lf 134702591025301) (lf 1135037413930598572) (lf 1044926382142177288)) (node (lf 96217938927759) (lf 12953559197) (lf 3440927) (lf 9076734924254977064998)) (node (lf 100615985488007) (lf 15034097808) (lf 95667712540696) (lf 100615985488007)) (node (lf 126456052375686) (lf 1810645) (lf 138550143057966) (lf 126456052375686))) (node (node (lf 13355835527) (lf 9076653869361651925142) (lf 1135041812513980628) (lf 130851414065166)) (node (lf 114358941237388) (lf 12953575583) (lf 3391829) (lf 1108013064970485830)) (node (lf 101715094446217) (lf 9002984002601856041108) (lf 100066027552796) (lf 101715094446217)) (node (lf 3020201997) (lf 1585320401457348688) (lf 138550679928886) (lf 3020201997))) (node (node (lf 1006739467) (lf 106115288719541) (lf 2056435) (lf 17181229094)) (node (lf 86321931657363) (lf 1630279) (lf 3416479) (lf 86321931657363)) (node (lf 10478164998020038606860) (lf 123709622509781) (lf 94568603549726) (lf 10478164998020038606860)) (node (lf 131403384938639) (lf 1990887) (lf 138552827412566) (lf 131403384938639))) (node (node (lf 95118293082253) (lf 2056383) (lf 3162371) (lf 2097384)) (node (lf 1237015) (lf 15906513037) (lf 95667175669776) (lf 1237015)) (node (lf 8191210140077751713934) (lf 1827027) (lf 105564659515436) (lf 8191210140077751713934)) (node (lf 3691421747) (lf 16040911015) (lf 78074452492296) (lf 3691421747)))) (node (node (node (lf 13221601413) (lf 9002839869819446395028) (lf 16040902830) (lf 1044942874816839688)) (node (lf 783713206245908618) (lf 16980091061) (lf 3522869) (lf 9002902921859335503928)) (node (lf 7896026205551489900690) (lf 14295916691) (lf 117657945423896) (lf 7896026205551489900690)) (node (lf 466983) (lf 1810589) (lf 117659824472116) (lf 466983))) (node (node (lf 1122313) (lf 1515577) (lf 1135041811574325428) (lf 1044943975133790228)) (node (lf 10134659219) (lf 1581121) (lf 3539287) (lf 130857454731374)) (node (lf 828746454143238280) (lf 65426780905495) (lf 105563585773596) (lf 828746454143238280)) (node (lf 1062952877763674276) (lf 193520556802128) (lf 117660629778496) (lf 1062952877763674276))) (node (node (lf 7453250302387237781643) (lf 864792845495992472) (lf 14020088513050138345532) (lf 14497120324)) (node (lf 117110136283283) (lf 14362927238) (lf 3383707) (lf 117110136283283)) (node (lf 990895282651873428) (lf 123159866687700) (lf 100066161770526) (lf 990895282651873428)) (node (lf 1071961176664260750) (lf 15638241445) (lf 138004279656456) (lf 1071961176664260750))) (node (node (lf 10537246853) (lf 4362575925) (lf 3514795) (lf 9002758795676143108132)) (node (lf 30238650327047) (lf 1062970472298791108) (lf 100065222246416) (lf 30238650327047)) (node (lf 98967590576260) (lf 1728715) (lf 117659287601196) (lf 98967590576260)) (node (lf 12282388627) (lf 9076870068535266164902) (lf 91268592222216) (lf 12282388627))))) (node (node (node (node (lf 1204357) (lf 93091568025198314593337364) (lf 16040960235) (lf 15570370568)) (node (lf 2080514063) (lf 4094074909) (lf 3375385) (lf 1099005863434027044)) (node (lf 87421443301511) (lf 1062970472298741900) (lf 117657408552976) (lf 87421443301511)) (node (lf 3691372583) (lf 8389369941) (lf 100067235512366) (lf 3691372583))) (node (node (lf 1543626759) (lf 93696104730989123407855638) (lf 8389566517) (lf 1108013060809736200)) (node (lf 5435957263) (lf 4362592303) (lf 3391803) (lf 1099005864776204344)) (node (lf 1261038683667202056) (lf 134704738771141) (lf 6715389547731715719196) (lf 1261038683667202056)) (node (lf 3825508361) (lf 6510338079) (lf 105565330604086) (lf 3825508361))) (node (node (lf 84122371432583) (lf 4362543157) (lf 1112522164304265398) (lf 101166076067876)) (node (lf 7748434236364146507923) (lf 1153027620231151800) (lf 3539297) (lf 7748434236364146507923)) (node (lf 253979) (lf 122610110881991) (lf 117658213859356) (lf 253979)) (node (lf 3154436111) (lf 1153045214564942032) (lf 138551351017536) (lf 3154436111))) (node (node (lf 95117487743115) (lf 94905178124558540946620442) (lf 141304224555201) (lf 14497218640)) (node (lf 117108257235077) (lf 4765294601) (lf 9297870661063897497616) (lf 117108257235077)) (node (lf 10551960982613777399822) (lf 778333) (lf 138549069316126) (lf 10551960982613777399822)) (node (lf 385041) (lf 16443547813) (lf 2097307) (lf 385041)))) (node (node (node (lf 1409392645) (lf 103916265447589) (lf 16980484325) (lf 1044925282630533128)) (node (lf 96216999387275) (lf 8389107741) (lf 3490077) (lf 1044943976341749798)) (node (lf 118209782161559) (lf 6510223377) (lf 85772107743256) (lf 118209782161559)) (node (lf 100067236438150) (lf 1843421) (lf 117659421818926) (lf 100067236438150))) (node (node (lf 13355786375) (lf 101717107859607) (lf 139104664461525) (lf 9002902897670079692812)) (node (lf 79724190736521) (lf 4228243487) (lf 3506497) (lf 1044949476047454278)) (node (lf 101715094462601) (lf 9003002018649834406084) (lf 9297933718055750565916) (lf 101715094462601)) (node (lf 15772016811) (lf 15101321375) (lf 123157516910646) (lf 15772016811))) (node (node (lf 83572078723204) (lf 4362543129) (lf 25233883192) (lf 14496874534)) (node (lf 46732801155093) (lf 15369674949) (lf 3187075) (lf 46732801155093)) (node (lf 1269899) (lf 135804116066455) (lf 7084324430306089467934) (lf 1269899)) (node (lf 131403384971431) (lf 1925349) (lf 138552693194836) (lf 131403384971431))) (node (node (lf 86321394720901) (lf 1564851) (lf 141304157438144) (lf 2097368)) (node (lf 117110136283269) (lf 15906463941) (lf 94567664025616) (lf 117110136283269)) (node (lf 999886538786652302) (lf 1810643) (lf 98967589650476) (lf 999886538786652302)) (node (lf 4362444817) (lf 15638257831) (lf 127554490163238) (lf 4362444817)))) (node (node (node (lf 13221568645) (lf 6936804533563976614036) (lf 1957999) (lf 9002758780282980319240)) (node (lf 96217938911371) (lf 16980123837) (lf 3375413) (lf 127557845696550)) (node (lf 118208171532423) (lf 5839167571) (lf 7084369463003828371480) (lf 118208171532423)) (node (lf 319525) (lf 16980353237) (lf 100067638165556) (lf 319525))) (node (node (lf 11208417415) (lf 9076626847213796245654) (lf 1135041812513980596) (lf 1044925283033186318)) (node (lf 114358941237384) (lf 12819292335) (lf 3424597) (lf 127557846040656)) (node (lf 119307280490633) (lf 9003002017000365523092) (lf 7822284264148849655836) (lf 119307280490633)) (node (lf 7315234829) (lf 193520556818524) (lf 116561118134336) (lf 7315234829))) (node (node (lf 9597722763) (lf 101717107974297) (lf 2072701) (lf 15570763832)) (node (lf 99516071190675) (lf 712775) (lf 3441021) (lf 99516071190675)) (node (lf 85837127663780156267462668) (lf 119311441764505) (lf 95668115193886) (lf 85837127663780156267462668)) (node (lf 855780147877691534) (lf 1990891) (lf 1835104) (lf 855780147877691534))) (node (node (lf 10537279629) (lf 1466539) (lf 3260675) (lf 17181868148)) (node (lf 30238650343447) (lf 15906611397) (lf 7822230214356251344912) (lf 30238650343447)) (node (lf 3557138469) (lf 1827019) (lf 9298023798844391161900) (lf 3557138469)) (node (lf 12282405043) (lf 16577781959) (lf 1044913188002447368) (lf 12282405043)))) (node (node (node (lf 11074183301) (lf 9002857884217955877012) (lf 16577896691) (lf 1044943974328483848)) (node (lf 783713206245908614) (lf 12684992669) (lf 3359031) (lf 9002947957855609290808)) (node (lf 7896026202252887867526) (lf 1089988771796639890) (lf 123155503644696) (lf 7896026202252887867526)) (node (lf 319497) (lf 16980353181) (lf 123157382692916) (lf 319497))) (node (node (lf 1677860873) (lf 3825655861) (lf 7986667575) (lf 108861718052886)) (node (lf 12013707411) (lf 1441187619047702584) (lf 3375457) (lf 134155989614708)) (node (lf 972878684850667668) (lf 12618104422856248672278) (lf 116558702215196) (lf 972878684850667668)) (node (lf 1062944631225090188) (lf 141302345490649) (lf 117660629778496) (lf 1062944631225090188))) (node (node (lf 1155085) (lf 101717040857240) (lf 141304224719085) (lf 15570862148)) (node (lf 86321931657349) (lf 15436669062) (lf 5829855753602429288464) (lf 86321931657349)) (node (lf 990895282651873420) (lf 1008925627905638552) (lf 7822284265248361283614) (lf 990895282651873420)) (node (lf 1071961176664227982) (lf 16443613413) (lf 2056408) (lf 1071961176664227982))) (node (node (lf 11611119757) (lf 4362575917) (lf 3547567) (lf 1044936279626022948)) (node (lf 47832447049751) (lf 990906280788394124) (lf 105562780467216) (lf 47832447049751)) (node (lf 125356406571173) (lf 9224371956932425629850) (lf 138550008840236) (lf 125356406571173)) (node (lf 16308953267) (lf 15638249700) (lf 101164197019656) (lf 16308953267))))) (node (node (node (node (lf 1138823) (lf 93091568025198314593222676) (lf 15906726091) (lf 134149546344456)) (node (lf 3154255887) (lf 8389107765) (lf 3424537) (lf 1108013062688784420)) (node (lf 100615985504407) (lf 7449747527) (lf 123154966773776) (lf 100615985504407)) (node (lf 100617059360903) (lf 6241820701) (lf 105564793733166) (lf 100617059360903))) (node (node (lf 9597689991) (lf 93696104703966975552176150) (lf 7852433461) (lf 140753058725896)) (node (lf 1140957193) (lf 4362592287) (lf 3506491) (lf 1044943978355015748)) (node (lf 84122774184073) (lf 119311307415701) (lf 7084324429206577840156) (lf 84122774184073)) (node (lf 3154485291) (lf 6376054815) (lf 9298023804341949300790) (lf 3154485291))) (node (node (lf 84122371432581) (lf 3825639449) (lf 135805122822326) (lf 114360215797796)) (node (lf 1220629) (lf 140750441922748) (lf 3285391) (lf 1220629)) (node (lf 1286299) (lf 122610110881943) (lf 123155772080156) (lf 1286299)) (node (lf 7449468967) (lf 1153045214564909264) (lf 117661971955796) (lf 7449468967))) (node (node (lf 9731940491) (lf 1564861) (lf 17249042656) (lf 15570960464)) (node (lf 117110136316053) (lf 5436399625) (lf 86871082516496) (lf 117110136316053)) (node (lf 86441664369572064459407374) (lf 761939) (lf 1294366) (lf 86441664369572064459407374)) (node (lf 4362461201) (lf 15369543845) (lf 2097403) (lf 4362461201)))) (node (node (node (lf 9463472261) (lf 103916265447573) (lf 139104127590573) (lf 9002749773083725561864)) (node (lf 87420906365063) (lf 12953559221) (lf 3522845) (lf 9076689888258703278118)) (node (lf 100615985488019) (lf 6510223377) (lf 86871619387416) (lf 100615985488019)) (node (lf 126456052433063) (lf 16980386013) (lf 123156980039726) (lf 126456052433063))) (node (node (lf 10134610055) (lf 7010591510958326464662) (lf 139104664330421) (lf 91268994875406)) (node (lf 79724123619464) (lf 12953575607) (lf 3522881) (lf 127557845958726)) (node (lf 119307280507017) (lf 8117540287063797563540) (lf 94568469331996) (lf 119307280507017)) (node (lf 1417261) (lf 14967038111) (lf 138550679928886) (lf 1417261))) (node (node (lf 83572548509830) (lf 532537) (lf 1024123) (lf 15570616358)) (node (lf 46732801187861) (lf 14295801989) (lf 3375485) (lf 46732801187861)) (node (lf 1286173) (lf 8191327264458147414166) (lf 7822194193255813709854) (lf 1286173)) (node (lf 131403384971407) (lf 1990885) (lf 123159664394326) (lf 131403384971407))) (node (node (lf 95117487743109) (lf 1564843) (lf 17248813248) (lf 16376463476)) (node (lf 6641530511650192507012) (lf 13624713357) (lf 7084333429808762830864) (lf 6641530511650192507012)) (node (lf 999903581552459926) (lf 1810635) (lf 7084369473998944649260) (lf 999903581552459926)) (node (lf 532497) (lf 16577847527) (lf 138004280148036) (lf 532497)))) (node (node (node (lf 10000375941) (lf 9002857885867424759972) (lf 16040935654) (lf 1044936277746974728)) (node (lf 96217938911367) (lf 12685058221) (lf 3391797) (lf 1099005863568244774)) (node (lf 118209782210711) (lf 14430150867) (lf 100065759117336) (lf 118209782210711)) (node (lf 3825524773) (lf 14832803997) (lf 105565196386356) (lf 3825524773))) (node (node (lf 13355901063) (lf 9076653869361651826838) (lf 1135041812513849524) (lf 1044926382544830478)) (node (lf 114358941221000) (lf 12819292319) (lf 3539285) (lf 1108013065641574480)) (node (lf 119309428007061) (lf 9003002018649834291348) (lf 105563585773596) (lf 119309428007061)) (node (lf 130303739076749) (lf 1585320401457348688) (lf 9298113881832055013440) (lf 130303739076749))) (node (node (lf 13624254603) (lf 106115288719513) (lf 14020088513050675347548) (lf 17181376568)) (node (lf 117108257235091) (lf 127008023044231) (lf 3506557) (lf 117108257235091)) (node (lf 846763051944411276) (lf 123709622509721) (lf 98966650126366) (lf 846763051944411276)) (node (lf 1071961176664260774) (lf 133056612319460) (lf 2064508) (lf 1071961176664260774))) (node (node (lf 11611021453) (lf 9224227824150015983770) (lf 3416479) (lf 972868789983297572)) (node (lf 47830836387863) (lf 14832672909) (lf 9297969740255699828752) (lf 47830836387863)) (node (lf 99517413499013) (lf 2056415) (lf 105564659515436) (lf 99517413499013)) (node (lf 12148170899) (lf 16577781927) (lf 82472499068936) (lf 12148170899)))) (node (node (node (lf 13221666949) (lf 9002857885867424645268) (lf 9224480056519836713138) (lf 1044949471886704648)) (node (lf 783713206178758790) (lf 16980091053) (lf 3408183) (lf 9076734934150581715000)) (node (lf 7896026205551489900678) (lf 1744981) (lf 1245208) (lf 7896026205551489900678)) (node (lf 3825524745) (lf 1826911) (lf 1474612) (lf 3825524745))) (node (node (lf 1677860873) (lf 4362543159) (lf 135805189939383) (lf 114359276273686)) (node (lf 14161191059) (lf 141300197744825) (lf 3408225) (lf 135255501242486)) (node (lf 972878684850667656) (lf 12618104419007622332438) (lf 9298113862040845713436) (lf 972878684850667656)) (node (lf 1062952877763674252) (lf 141302345441489) (lf 123158187999296) (lf 1062952877763674252))) (node (node (lf 24740957921293) (lf 105565532897432) (lf 9445872513900345000124) (lf 114362497499206)) (node (lf 99516339658901) (lf 126458200121478) (lf 6420151563962208682000) (lf 99516339658901)) (node (lf 8117414155484147122316) (lf 119311374647448) (lf 105563719991326) (lf 8117414155484147122316)) (node (lf 385069) (lf 15906676933) (lf 1900699) (lf 385069))) (node (node (lf 6346382602072256233604) (lf 4362575901) (lf 3178765) (lf 9002839860469435924516)) (node (lf 84023517546404981246148614) (lf 1062963874826322060) (lf 105562780467216) (lf 84023517546404981246148614)) (node (lf 125355869642884) (lf 6510321749) (lf 1409068) (lf 125355869642884)) (node (lf 16308920467) (lf 15638249700) (lf 107761266884616) (lf 16308920467))))))
set_option maxRecDepth 524288 in
private def p12532 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa840ad420384c6080a23ec47d09951e0e25a83208f03061c36f477f808e02da39ec2af0e791df6188838d07810196037806500151dee0fa82188ef30c4403b84110e210f7e1ef82d08eef01dc05b406987221234360801700d2034c0054073853a01ca3bac31b018912de0c3809103a9123e24784b680e70e44039477383720f840c0477185221d6a111c18504451c4638883008edf039c10c476d8062002a0e1c1c304451dae03b81be8ed30e142014767875a106a3aac2b90ea91d961fa82d88ec703240a847618d96100a3afc385084611623aec0eb0d811d6e15882c68eb30ac40ed475787221cb20aac0cf02a91d5604984c08ea7024c0ed4751850e100c06484d708f60542039c07302b91b1615782530d891d3e1c8815c89bf0abc12b82c489bb137c04484dc8e9b004c0bf46cf805e1b3a239c29305850f9e1f3847288ff0ebc0b8447380420b421a2c34506820df21fcc1f5046506461fc819080c311cc23f80608e970f940c0474983ea0ad4119474780ee0bfa366c0e70d991d16014812d00991d0e1b983c08e830f9c0bf473f802605ea182c0df05320e6c36042ff85fe0dbc182473d84ae0b0a1fbc3f703211cee0d683d68e7309ac0ae473781b60312396c2930d811c66159816a896312c433e471786f60bf2388c3750781136e01682da89a70bac02d44cd86ea0bf2264c0630015130e20b83ee89830eb40b844b1833619e2240c481000103c609b80f0894f114438c4151828605420b2c14502c9054e0a1815282ab050c0aa4167828a059a0b1c14502c505860a281608807113c2014459889e116222dc44f08b5128625884a0891f12c424744a58986130224cc4c9093111d62698474893b136c24e4473899a11ca132c4a704c911d62528264800311d4000447388e60002375c1470e211b8e1a9872c8633114c18c42cb88a20b2a36cc3a90e2d0d2e15886ea806f00dc1a543db87da0f6a246c147091903160a580c4883f114c20f4157828e055a0acc14702b1057e0a3815e88bf114422f416d829205b20b9c14902e505ae0a4816a88c71144231422d806a08b2280c3990dc50d2613a826f04610706080800a837b06f413581c0846f0d2411b422b856a1b620e8c02b0a020fcc0e681d1032608ac13b43ef87de110216fc01505bd0ff61fa83fc8e6b12fc259c4d309651bfe01c86fe80af015c1be473380660b82251c13309451cc61c983308e5f0fac01682dc89470044026401f87b20c9c00f433789b6128c132433386660db419b4711872e0562386c26b03a9083e157822f04d20b0a105c20f041609da17bc2f705de0df208fc3eb023d04a60948710883b1074220401f803e0b42116c3ed0459084e1ec82d081e30ca410980f085f70dd417d44c780721c32192c3e3064a134216fc12f0052013211bc3f5005a0b7a11ac23504da08da08cc00500060462241c4c70905087e01982dc8437087c134821a8e5b0e2c1d583c086a304241d783508e5703841cb833087fb0d2416c411f87b20ff208dc11f0012046a394c6050c96069432a443b803205ea077c0bb01dd10de21d83cf086d1c9e23483c68e4b0f9c0c1407f80aa01fa36fc2b5045d111e228846a8887110c1e984468d43052436f837c87930ac438143c787920dac1e34517887a145a0aec14702b90c6618c841e8133015404c444985620b0a1a1c1f504ed0c7622486a08187030c1a1831c8a030fcc015819089eb140427b842309e9140621284270a011c8e0d481d48e43135425ac4c90969134600a82d088ef134423b84bf07691c7e13f82bc88af0e0422b471d8c9e06543254457889e115a38dc3f307ad1c66217845e88370adc20d4717828a0ab404481648e2b130426184ac82df05240b74487867a118623c849285970e6423042c988a2117c230841d07ba0f5a028c2cb04ce0b22027c0510006013a1a6c03706990ffe2648486869b0d341fa82e087b70f6c1ff422d845a064a389c1fd04ed1c4605d811c8e1f0c5c1be434b86960b6a05ec0bd04ed016e0a6805a80b3016404c470787e20fe40eb44918e0e1242386c3f905b91c2e05d8118891b0e442464709853a056a383c4db09791c1607480d90015039606b80e500150f561ea84348e0706a40ed415b872e056a380c4b9076d1bfe1fc82e08df3051c37c449b862e0cd2240c4c7090111f623e849a8dfb114423046fb891212fa25cc6cb097d11e623c84b88deb051c37a46f987360a4c0ae46f785221b9a03ec39b00f91bd61ce82a102b9100e212828708b1100620083cb0805105e1e983d5082d0f361e583cd082d1bce23d84d68de3017420486e68ddf0fa420046ed8d961b82375c29105851b8614286e08dd3096436246e7835206fa372c2eb06f91b8e228829f0822118a370c44f0712109422c448989a6122236fc0c302dd125e26984968dbb0c5419046db84121b5a36cc1f50daf06a414b82768dab050c1c481508da71b2c25546d18532037c360422583e6089220dc149020e05ba20cc3e305a1027620c83d10835026e04d8007013912be23e84ae8d9f02ec0054171829205c2366c31706611b2e26984d08d9312a4363c4db09211b1614782c28d870a5c0dd407d828e01f4246c29d02b911ee23d848c82b7051c070815a8d83051c0ad43bb82860e0c13f8150877305141d282a702c50d961dd83650771) (ReplayFast.packedGroup 6 0xcd23b7c0cb02461f9239bc23f0f811c7e1d682b302dd1ab603a82fe869b099c134834d0dfe08ba0dec077037903d607a82ab0411117e232845e8d2b0a5423282c68d2307d412a876e8d070a4439e4463876211ba216c3eb05b11036206842d08c519f613d87f284530ec423782288cf30e841da46778ed210a43c1433d874e0cf224ac2ab0929194606b87d28c530e2c3de4617850a1eca2f6c43d0bd907fe0a581fe8c230a94151858488b30a2c22c46018512054a2f9c2670465139e1d284e681570a9c38f40a3814617cc055863086f70664348436f8c02188218dc3cb05c109b61bd836f0661085e1368267042d029618d80a4863307e418c460b84fe054a300c19d0d2916de1c0837f0b6d17c62f88611032a182a2f8c1a3033a19da215c5f10f6907de038800a814b07dc39b40a381460294300431988560c6229fc38107060dfc29f4559849e15622f8c27f04fa0a04296420d8026012a104c3a50d5a058a0d2c0130fa9067e1068208832f067c2f88197034a184a2f8c68b0332185a0cfc67d0cf2067c30640a98d0618840cc8694814f02a431480a70c0102a605480ab0be115ae13a826b043900c601780310fc113be40184ea84ef1f3413b41c9805a02d20e2c1c9038a1942275c4eb0ad607ac277480383de13a2219c3d3079610ca131c07504c51e860c881648ab309042ac42238552088a276c3a5054e1e82274c4ed03d213a2275c1e503be13aa24ac3a701fa059a102c49504092006010878f08760bfa3ffc10b030e08d20abc3e1030501e603c80dd02ad0126024802882ab0a141c381548f8f06343e38035027505661cd80dd02b11ff6200867282b301ec0ac44ab819a1b7224bc49704090cde14284aa8387070c19b47fb884a19d2225c43d08951fe6167802283770a7c20881bb0a011fde189866883ff114c0ff82768feb119c3b84229853e08a23a8c1fb04651bb61c48750891709a41194117856e045a091c123091512ae37684ab0fe7091415e43d587ba0f523f8c285070e033c0a847c185460af22e7c28d0712122436585ce8e970aac3e046f1879610d22e7c2cb0de2116a024c005001201220ddc1bf037600643a544d385720b0a0ebc43d0b9d02660ed81d70062026210ac29b085e0e54231417f82fe004c10a44cb851e1122209c1ab00d6134a1f2c4a1099505fe10a83e502fd0f461e884128227044c087800a8fdf1fb401a81d48f93114c3e447ed83b607541f9c3f303251c3e1c9870e80bf122402f47eb862e0be419a43ff8926048e1ff812287cb08541f282188fd30a2c3af407f803601fa0b9c2b302e1045e1d7811702e50cf621e831501fa0cf23efc2b30dd119563ef865484b711bc12d47e7887a0c54243c3a7090d1f961c387e48fc711bc3f147e5819605423e2c027005607523c0c10b0f010dc622882970f8a06ec1b8821108c51f8e14b82288dab0a3436a4653830a194a3f0c1f5045d1f7e327819f0c0900a6014811c8fbb003c0dc47db80560fda3ecc1db03aa0fcc3ebc02b0325179e079816e888f111c2f3410d84aa0432042c2a70109070608281c08fab009c02547d382021dd236bc14b03ee1b5a3e8c0970fa10df6153825103220df23e8c09500151f3e2118674883f07e420f47cd83ee002a0dbc1b704390bb636582ec8f9700c40c947c983f209da222c3cf079611123e2c2970f891f1e015818c8db706a414b84fd0db606e2042c085075205922f2c5e504551f160dd8209841209da3ddc3970f751f0e15381648ebb0a643ae47c181fa0e9c0b14491874612423bcc38f0ef105861d381608ec70a143b142cb851a0b2a3aec3970eb9130615984c08e830a4c0ad402180421d023c8c2950f211c9601087248f7f0acc3d547bd875a0d641e146fb87060a141da86fb0f651eee360815d00aa1c123b6c38700bd01a614e80688bdb0e9407e833d07720d9c35645e980ea1e9a243c48702c5176614c815a81a3014c00680d086fb0e9c07b816285eb075c0ed80550ed90bb6140875e85970e240a9426387360572114c4110595089e17682f506f9049e1148263044d02ee01480bb024e04720dbc019036d04f62ec85ed033217a2086c10d027906de1f081b702fd1ee6007804c8e370d5c16c46c98062027a2efc389051a116a240c6d903231b2415e403980720642068c48101a113f620085de89e313c427e84ed83c213b21eac3d508251016202871a82ef05dc0dc47b7874a1e823dac2a70579129e0a5814d0015058607b816084b70e5414d84a681d703ac070825a8f670e0c3b141158dea005c13741118222045400547b1856e0ebc08b816e8f5f0adc083816a8f5b0ebc084816c8f570ebc084816e8f530adc089816a8f4b0e0c02f86fb07690ede18683a30706017c37d83b689230214186816509220d923d0c1650d5b12441da405f8512017c0a9455f874a157a354c6a90c3e0b94356426f873a1e820eec39d0f4907660ee826f03b11e9e07086ea8da30e4436847a581be1e823d1c0750de91e8615086c08f3f0a8437a82f305951e7603a8158892b127424a4791871e1e423cdc3810805137e14a846509bd1e66147825905891e5e018818c8f071e0c26a4207850605d412482068f2b0f840bf479385621ba23c8c4650df91e3e1f0817c8f1b0a4c162478b82fa1e261f283e108c51e1e03a86f88f0b)) (q (ReplayFast.packedGroup 6 0x88e23a849f04450c060fb830087ff10ec39f80ae845b1bbc116882286071c943c7830283af110c0eb85ac86030bfc18082cf05d6002a1cec18908390a8612883fe803b0a841ce878900390cf619e846109291d8e2c487ac83f309d40fc8404891f06a43b1406580ca02ba0aac155091e1c523b1c81105721ef2071c0450015035606a80e300151c1618a880486430c5419045158a2a0b620e4c2dd043e0722375c2610686097a28ac81b07930fc426381d88483090428a41d183a20f22068c0b901a1043e0878762890f0aac21e8486824706ac0054113856e16c2087c0c9024501b63ce810f01161eec375870504d201b426481130ee90af615282bc8fbb06ac1a1421984ea09ac10c47d786c219b23dec0930fde1d3a2adc8070b510d9607c80f70ab5017e02f83648d331a640e587f28db70ec43fa4343856a0d0a2acc08d0122002a13ec27d0b01103e12f85590cad0dc636b8371081e13f436d87c900ca02442024497892e12fa3b9c1e30afd06de14d81b68d330abc412464d80561ef20cfc34b03520ac427e8291033d064615381908c5f04e43eb4555854a0a9c2aa4397870609fc317418381121eda02bc397075e015c036881c803b060c00e80190c1d0cd621783348c070ec420083090626199a0cec64d033a180a1b5c4f90fe21382166c19d0d3106e61c982cd065d067e0cf81b885f70dac17d46f784ba0b0a289c3b10625118e0d482910ee61bda025c1a90f8a012c00987dc817b052c05e403d807a1812043c0870a25101e23184068d9b0e54366440787620c243fb42c9880e0b223cfc381070614e23c1c4250b31162608483af0f060d42172c65d05ca198a241c29d0d8108e60fa823886d307bc0f285888643108c19040cd819a0da2111c241044506ee0d481ba889b1e7c1e340ff884e1132060c0c103a9000607f848300011f3608080d30fc11c4e28281ef0b791be61ac87cc80f30a7403c406b87361be40ac872d00d6034c0e08738832f013c0cb445388a61c4a409c0c50015104e3e884128f531ea42a241d783ae19c23d4c3b70af509b61b0826c8b9f173c25f44218f2e063401a87188183030421046d584de034c37a81150e7201ac0e044b98ebe12e440c4421806a0472030c48900c10e2625e861482a710843984061851a0e2436a81530172003403046fd90261312361c2110d85194612984ca880f101c37e447f85660ebc3d4847e80f701ac03d800a82e3056c13387aa80c7056c3d3826904ce01b40318650822319ec03a839b02b2034c4164057875e0c5c1cb814702da05c440e811104e6015a3d4c6cf02dd194632887a9038205aa416c15d04ce1ea40b5881d020a20b40e047a9811e022c005473985721f440b5410f8f3a0adc1cb816b02e2043c1ba84c90e721baa3cec08f0f51100e1c0879d08051bae38286ea905b0dd439c482b811e20aa18dc02d06361342093c185024d20ae04587050cf520a6072800b059e0cba413c01b08311e0e3c1834e900b109c4024825851e0d0a3b4c1d509dd06de10a842f036d0da63b4867709ae0da425288188e73132439c805a9047024c0ec43dd87ba101c1eb476187020e8c1848760900f10f4338468b8532098a344c68b0d111c061c087010ed119c620086708fc31f840b747eb84ae110a002c00500060472366c3550d991dae1ca87ea8e230aac3884715819e201a348c29b0d2110361cc840c833f178c0cf463386120d92317c7150769071e14f84110ed507160e2862f038e18ca373c3110dcd1f9e1d6816e8c5311a4314479d897219e2388c0fd0fcd18561c083b48c1f0e743ce432386460bda0cac60f0346065430a46e7871a1c421ffc3a701ee0ffa366c42f0d990fae1f58732880b076c20281d4844b03f411e843d055608920c8c19102c5001e00380030dcd20860fa825504311ac616a86b0903f0eb41e2474f8572024c0b546e7875a0704047816c89830a4c1c8874f0d821c7c36784c087c306a40ea86e707c206e23b7c2510edd0ffe15383ff02c520161c380cf10091b3e02a80170d9d20760b8826702b91fae21787eb0429206e01982da90330dfc1da40d18daa034416543c5871a0c441e2410b8206042c0fb47d7805604bc1fb4677870a19da1fbc3f7046606321f6c3ed0fad205e1d186fa902b13f411541f780ce07da264c06d09910f861f084048c9f18140ce864e8e9309543a44813895e1cde13f873687f30adc083825507f1204604987ae901f104410a470381260ae438142bd84f6090c15e475385721d4a406c3af0fa91f9614487e48d17189c0cc869880bf017c25f44b1896206840ca868a89170abc245873c90170a4c39e46138346065430941d1852207423eac0930fa91c8e02e80b283a31c8c0e8834a836b0a240da81528e2b1c5415e476187661d8425f480987260cd2403c3870dbb109c36e48058fe2123c19041c383e6070a0afc39b00ea057a3cec2a102bd19ee1cd879c85cb0b94302460f8cf6067430747f383ea094c157822e88ff0acc23f472385621c8a3f0c36b0d8119a623386688fab0ae40b845df8bbe1b52379c28f058d177e37985de8fa700ac2514691885e1a423e6c38b07811f0602882c3052a119a22fc38f08bd1ef609c804c8bc710042f147b388a2119a3c1c3f5043d11061e5844088bf0a5422f420d8056083238bc3930e2e) (q (ReplayFast.packedGroup 6 0x840da81bf0f260a2c1d281e9097214d20dfc0210f2607a429c41b5837e14fc14483a5036906fe0f480210f2617120a8c3a5051a12e40a841b787020e0c296418b812a154a0c4c793004105e61d281e082471d2c24984790bd9025e0fa878101aa05343ee40958042025409180938e9e0414080881101260ae4023809682470254010811d8e9e0414080809303ee02ba04ac11d0572008404a81dd0532056c1d8846b0cda1eac1d8835a812b0ae4010812303ea041c1fc82550f021b7c0c487ab08361ebc1b9809501aa04ec06287390026107410d4123823a0ae401087ab02321c4a08ec2b90dd2008208cc4430ce210f429981df09f50086010820101f60ec408c84610ca211ac32884470bc9046608e8119076211c4002825f0cae093c120411d8042080407d86030352071a08cc0210c06080407d86db09960ac414b81a908a20dc207ac6710c7e0cec32f40058c0600141d8820101f6008408c84670ee20a5c0d484fd0bc60d0c375811d0eba195c128879f074a03d41da85a70b9e14c208ec0050762080407d80210232119c3b88297035201dc0df840909fa178c1a1811d0dd60d8c12686a2823b0e942db80f50b4e048c2d140058762080407d80210232119c10080fb000a00843b88297035213f42f18343081d04660d487e30a02104436184ca81ef062411c40ed8a9a08442ae40bb8176146a010c7fd076209b4132820101f6180c00283b10232008202dc1ab011a0bac033805a809302d405b809103ed008608d80a50f6601242338443051e0ac42658215081a0c6420583d709fa0084076820b0356002c0bc818b07d208b2010c42f0236029408e8361066603dc31580210af606cc324411d842a06dc0fb809103f1046610080fb07621ecc1328603000a0124233828f0562132c10a840d080213f408c80a504fa03b410581ab0016024408e87d3045909f6217821507261dac24d82cf00420bc42b580b704ef1f140264119842a13f408c874504ee1c2c048811c84ef10bc18b8399068e1cc20bcc09102f109b6362846e84cb0ec41b1825b880219aa129c7d9016908b638e874d0c9d067620086668247108c09140f78c8202ec07b856682f31d640ec818b0e7505ce07681790ad505a6383873282530b9c3574123870211dc22b40c1859a189a05dc3390886145c338409782461fb2024c25b08d500d637f82cb03b100160028367067209f2002c3b108de080407d814907621ecc00280350d320ae40248393014a1f4407682cf02de0dcc19a846680930d9c19c83b106ba00d400284430c8219c419d866107d619aa01ac719000b080407d800501260122002c28f06ce0ce410080fb05720ec401a82650d8a119c00280c1012e10bc10a8795043a02ec08ec0b505e602ba04bc20101f60d9c19c84cb045a0ec41ae866a8093080407d8035012e05a4147836706720ae41d882c30d8a04a4024811d02e6119c1c98451085e09b4350417386ce0ce43628005040203ec04b8095051e0ae40a483b106ba177413b81cb033900d614783670672080407d82b907620f4c1c4825302e61c641b9846708860014024842f042a203c2068795083e101413a821d025200d40ec86ef0c9d0f4e1b3833907620d7428983090cc90e2610080fb051e134a060c27501810d9e10080fb0c0620342e843138a260c2433442cb83aa105c1e683f10e75099604982b9029206a414b870300ee1f241f0417783520a5c0bb4087810e137207ec74b01fa1b1c25e867906ce121a0f8c1f104c907862c081e10a5d082605a80b3008a07da0f0c2c50af103ee0f080fb041216443c38089055a1edc1c1854a8413164405883b101360c2418980890c61038e02380e2827f1b3c09f4151851a0e943db815104110b1614684b8821b039c1aa810c804f02dc0598027009906d61da84bf09121b2c0da845a84230a2c2af84b883c3164407d86030d16078410882c5074a15241c486c70db108462c885c10702057a0f0c0fb0b22180c345821103c20b161c1808909d9078604484ed06fe078429e880f0a55084607d85910c061a2c29b81838706057e156818281f702c42b3406185560e941c083b504121edc25f80fb0912018402982ca82a3034424484bf0c29034601280d102a1037e14c80df02bd06f6279858682d7093c1cb40b18162164206cc3d30de102c60de859e805301b441580d902d600a405841bd837a1e243ef85c283bf0e843d28750837b1e240de81df0a961e1c345853a83bf06f42a5807d0ee614220aec39b0e5a11fc0ae41bd8c061e24162851f07460e0c1d881bd04b60ed425f84890b721f943f18576837b0ec415981df0a02104410881bc83bf077c2bf42c58f120b122c6c3a306120eca162c5c307620a3c1598467058a094c21086530b61161622186710b0a10f42c6439987321c923d6c5d10f1f10f42d8478985761d8e1d8846f0ff91d462bd873f887a15c2392c42f042a0c5c113849a8d2f07842bf44f383de13ca225c1e70a1109f61d887d681df0a0413e401781de005c00880ae87cb08941f2844a8d0b0e4c41446238216035c0fb449f808e04cc409449588760c0a081c1030ea1015e415805688eb11d4342447d84d2031223ac6970332188a1fbc3f7045d11862288814842308443e040ff88fa03fa0bfc17f027507ee1aa83170ec5035e0fd80d70ee9) (ReplayFast.packedGroup 6 0x404376854a810b00340588101019a021420185d0819b033408083810112003405885c3057a12b425286790c06015c2e840cd801a02c40448101019a172a080c1010142180a080c089001a0404159810507060034058824b0df6043c1cf85e6820b152c08087870a110406044800d01620414080800d0162205c29d4105820a1e8c2eb41058112003405884ff0203019415e40898a3e002e0058602801b159c006859080cb12b42528632801b060c2a581010f0e00342e180650b3e0ab41d2827b048602243d041018ace164428482ad0921000603e800081ff097402840b98172151207ec2690be5023e21e85a880d710443a340658016147a014c26304ce19ec03a802880bf0e8440c837f084e1cd425540238a2e146a005c0010762002c0d480230522071c03540238002002c24780fd0b86159c1d282a702d5002e005859101fa0e0c0af85668017000400586830f7e01942108401011e0b6c2c885b10ba20b540c2868c8017017c07e81210016170c1c18555004604040a885d68047155412280ff072e0e942b4400b81fa000400581050b8a008c20181fb0b790416000800b01fa04142eb82a5066d04163b08592820300342ab406585220acc1618719020a0404096806481ff19f4369879a81fb000403e854a812f095404b40ed87260c0206fc3850641035e218817280df01bc0bb408585260572002c1210009017e11480008017123c05840018afe00041d8840108ce19ca000c7630016017c0008295072a10043c58085012705d432540858126100414a828907060e940a283b50bc2192c33584bf094a0d5424480850c02095c15781b108921ca425885910c5e0ab40f840938e82152a035c4670eb5002e005856680bf15fc0f580930a0607ac049800b0002017c06b806b074a0c24380850a80d70dfc27b84f508b2135c252858c80bf017c049800109f209bc063806a81af138c3b084e480bf035c187837f00be152a06bc093001600041bf84e7076a12fc244836a81a304fc0a04095884a109c2e640938ec61e1c049854b01be172a049c0010b3d022e2e680610b6502162cd80fd0b2901ae213824901fe081a030c427047a0f92029c6c70109008e06f85b88017014c03587410016008c03587bf0f51002e029800b004614141aa83170f7e13fc00084f9048a01842c4811680c30e8c3df817109c213fc27d82a3072d008e005805300461d0404a84ee804701ac15983b100c2008c2d8406b8016101a011c3390016088408c400b80a6000401180b100161d84035400b8726106c3d7879d020e0dd4045862301ae125400580e5008e1fe2035c05300d6024c0fd85d2812701ac19c8443100e16ca035c09300a60ec406880ed00d61efc2e8406b88de01ac2de40ed8672110c068800100a6008c05881110b860a54206817d0a96050c14285b103e60aa421e857f034e05d42f5822281a3014c1d882bb08de03442e8806b88a20e4c0a4806a81a30ce4221878f0ce1024e0008053004607ec2c2406b875e1eac0848355062e0d3c1a8870f04ce0fd4164402387261f543a7809300b601ac1ba81050202070409581f7059e0c0c011406b8faa1d3c02d8373020a0404342405381a201ac029858b03c615e2068c06b01a2140a029c053012b056404a81010826070204ac2b90e7205bc06987cd06e611f2035c37f01a2014c000839b021a01ac19c87bf0f561ec407683a309fe15dc13385a9084e0a0c18686c103e608f41d980c7092d01ae086805301a20e6c1bf80010ba20e8c18a806b0162058c0a980950e5a031c08e41538a16054c27f4163800201ac058837f04de031c284811d823a12fc18683b2823b12cc36e410d81a2200c02980d1057600041d886d5086e11ac086811d085219d20a9c72d0247031c33b406b80d61b5427f8597012b02542e2411d8b0207b4285410d800213e407dc1ed0ad90346088805381f6034402983b70af1014e06880530a0503ee068854081db165c3df859a81a3152c029800101a21fc427c876d0ad9014e2e580530a9602c406fc7f101a312240ee40b9887a14ca04ac30d0e01018612b87c080a7024c08e402580b6082404881f70efe002a006c20101f5000610080fb000207a40c4400183160004010800d02f2176434881e9036e0e9402983b4801b05e40f48179004200042ec800d074a00941da83830a4a048c2944025898a12bc295824f0155003601080010bb20e94366810d001a009430a8053898a12bc127842a804b014c25684a5004a0e0c2a44025874a0ed2006c2010042000400685d90f261b343cf831706aa02841d280e7063e048403085c10516009426784d70d8e11ec2d285370556058c36380d102c901862b7852700c215d2029c5490e6e16ba012c15308b1003600683b106250036319800100421b342e88691097a1b1c3a585b08003008400080df0c05000604a81b50aa606d429781b501da0a6c0c4827f074a0e0c1da84c5095e1ed411d84bf09120eec305800d09da014c25e86c7077202e406380f3004a008409086fd00020ce40df8570831306d40c48576837f07d415a88210e920e7411741b583d205e601087930b8503b604a80ed02f2153c04a855107460254162852082f305e4076c1b5012a06fc076856105da077625f83a3103103b60108793037e06d404a80ec837f06d404a8568836b)))) (q (q (ReplayFast.packedGroup 6 0xb0400482f907aa0cb2004c6e308860bec1958401001101961588051058e09a40328311078a00941e38373026204dc06240838e0e0b72039c01504ed019600082b10111005e1e7844080030ac402f807306960c4400b869500021b1403280830126023c212857d02ea0924322409381b21072047c2490cfe05d42bf408386221b8c21b809504921004352407380e6095c3c380170106152a039c05f05621a542eb400180be0ac434a85d700e61b1400082570a3e1bb42cf40838dda147a039c7870a9501960bd843b002602da000c2b508e6152c22482950bae005c000844904d61d6404082b504d208cc079875304f20d2c2bf856702ea09241d484250dc2133c26a86c70932080c0b340178d8a167a000c06500e60ad423986c5089209a414882310466074c1ff805b0106023c00b80010b3e091c322863902ea0324297408f8216040c07180ae81070c4405a80b3001e042c0264073856a12da032c1cd0691018e35986b705c61aaa030c5f50c6e066431a40578c8e0dec30f405386da1d0a014c3df0dcd007619285008033015c2e3400d8d52003417482e30c39003630d82e70d4d002e1c684cd0ef9001e1ab85370a86015c0508099000e000403983110f4600a4029850e800f015c00580070032018c006400780ae17a402b835900160ce42918767000e16c416d801c8017028404c805706720aec029805f071e1e141ac800b00ca0dcc3be405780ae152c2e580610106147c06582a081070184041827f054e093c240408381060184382859f0e220e9c14d845104fe16c42c8825503ea118404b817f01e6093c0c840838bae0e1c13f805f00c20e9c3af8311099e135c363847b0f86182c040872280e7026428640618b96159c02f80610ece1d5403980f305aa0c542d88591047e10f419f84bb0942049a039c7670672110c1d68755000e05b416d82d50b62164421e8797030a1a3a030c05f0ace172c050851f011e020c07980f902261f9a02bc05f00ae02840a78099057601cc2e580930dea09bc030856681270c54345859f022219ec091856480e7143c40f87a308d1007621e801c80af02840a780990f46014e2eb854b00be1a2c02b82bb0502167c122859f084a0c4413185e90cf61c9c1348267086e031c09a81370256014c30c869d0b620b9c11983fd0d35015e345859f084a01cc19c82bb0a220c4403a867b0e4e031c02b851901d20ca419386ad00f6055c16a80928133017c04785090a9601cc04c826f018e0a842b340998ace03bc1be409385b21a040d9862c811f142402f87550a96164403986968117023c2de40898de603fa042c01b016d020e13f876e80fb02b4068407b87960f4203cc12d093d01b615a843f01ed01a618880ec8003000428e406581ce10bc198406181a6001c264402180be002e005859f062206bc40084010125007622186b0803300042a3400b8ba2006400585d68033000400c800b0baa152c37084d5096a1c542678143089e00743b387550c521274122827b0b1616ac308843d03850076122854b0dc2136425780ab0acd006600585a100021674005831108d20f1c1ac84370f9e1662005c57f0b3e00042ea800b06b21de2005c5d10b961c142a540098d7a0c7435f4005860a001402f8009001601f400c8757018e1d042d0856d0b3200843f4400b8012002c00e807d01f5007600484f88017165c004c0090e82001402f80190eae031c260800b003a0a1c21280570b561584029c1f3047a0814112401d811615a200cc75701a60374158846508be1e34078844c80171d5c063874109be175c02b85ca801300243c783390012110c338400980be0014005800908aa11a421b87fa80170ad43b383910f0a03841ac815b0f4e11a413583c306e60cbc39583e3086a105c04c400980be1d9c2b38009048a09ec28487b500a612a2004c0090f0a1712004c0090b8a1bd413780d3003a0454002833900f6061c0058137026617c2005c2b50f021ffc13a81fd07de0bd2004c05f000a01a424685b9084e17140c38009028e0ad414e81a908a601e43e282f5079a002c21c8194801b00042b1400b8302006406e860e800b001400586d10b06002c368800500c213e43a084c10da2202c2ab8599001a1652030c00b000a01840f386d10b2d018600586d1000a13e2010c72101bd002e000858f0042002a002c00500be13040de850903ce017c00287670672110c260855a800b01840f7805f000a01841c880650e1213a2032c2bb0a06015c063848309e1002e00580010672202c0eb406180be01943a080050b9601843ab406580be001427787090b720e4414e86c100c3031c02b405f8002175202bc3150ced00860f380010a0d001600284f308960016010807d000a142c2c081e30b2500161cd872d01a60564002846508be11340788050800b00043a085c910160012010c07d09d50036041833c801700042df4005800216b403085628003000400580208003167c00083830112185c24484bf0b1900062a5800d000200142cf400d8002021415d8243001a02c41d8805708da017c032856680bf01b433d80eb0cad00363018065001a017c406856680bf00042e8805f0b950196000808504f6090c03287b48163021415d8406810b170c3c386028003000428f40578f46180a006c00d0b2100a602b8028801b021400680b10112) (ReplayFast.packedGroup 6 0x9a006c07d012602b4191800c8077024c050803a808b024c05a80b3005a1ee2020c0930063100402d40278126009a003c401000e012c04c8031008a00d41f384d10796064c258403580f2024c01a4031812601e402080990096001c04980b500420f2c3e586548043024c03f82d0800f100402580070e7a0abc0008269004201b4022812f07ed008639e809900f2024c03f82d1002e03f4097810b016d001e02580990126014c1f3807f0832006405b80b500ba01d4033810b000e04ec10b803101a9006604c809300fe10641f38079026a0c6c33d821b0042167c29b80190b76033c16a863a80a7012c03c809300da04bc029805a80db01e404980b7016a003437f803305c20fd408582348097024c09c80b7016a026403b807100da096412b817b00960be4109882705a202ac1e587cb001e11d2036c09900da0f9c025406d812604e405b81370cf60174025806d000f01e40108099000e0062036c093027202dc038809905a2084c03b807904aa1114036808b03d21d42036c62503461a1a025c1390126012c03c803b00d9012e03c80890802012a002c51f000a1422024c2db00920b62046c079013202bc16d804987960122044c093007501f605187fc80d7098411c825e808f01bc3394007800e16ec0aa859e808300ec00640358076016a011c07900461cbc335402380f2198200ec30b0a11002e032814d0dc9002604980450112029400e800905b6002a004c01d082a00a4004807d0112011c02280350426188c1f681d9014a008a01ac093008a022405282db0cb619841718664803b100435d8029001201f404980450112029401a801d013a0f34261874d00820ad4081820880830fcc25840358052002403e80930122011404e804108d1002604980b3001202340228089014a0b6c04e84010d76002e35a83070d5d00260448045012e024c059809f008e002c00480e5006a029a020c44900020fcc020405f80d6017a01ac03500bd002e005805e8013002402f4007800e017a05dc3c500bd02e638f805e81631a5402f40af8e36017a055c79100bd029e393805e814b0eac02f40a3877a017a050c35300bd02661ac805e812f0eb402f409588ca017a049c31100bd02461e3805e811f0f0402f40898efa017a042c6ab0c4a0ba435b408180b601fe00a808480b300cc02c407b80be0d5c12d407986ae017a00fc01f027501ce021860880df0efc02f406d8bfe0b9c32c406b80b60efc33540698c0a1974174866680cb0e3402f406380da027a02dc6670cba012e17186628083099c386401180821822002c05f0096004402883bf06ae174420080630ce20014035834b03d61cfa002c0a1000a1cf41578269052208c411986ff025e016a031c04b00220d5c2e884430e7a0d34032405b8142029c051807f001900461ab804b06b204e412c82570ba21fac338806b0562010434a84370022181a002c0050ba1012e025805f06ae016c02080690bfa095403140698336068430285fb07b617e202dc05f06b201a4025805b0082181a02dc05b084e167a034c05f00d20d64037843703760da2037c36906ae178c40a80628097028409a812f0272017c1ac835700e6178c0378079086601ec14b8369009609c4115806280f702842778063083a1d2203cc0a1043608640d2820d00f2099c14b876880f31dec031407380be0d640378437001e1004337406f86d2017c1ab806901420a7c02582b500c5014e11b805280d707942c2406983de07ac2b9406588020b543314063888619c40f7808a802310f400885b280b707bc2da40538dfe08d2024c00305a100ee26d881b016900a609c825a801700a4005403586220f1c3be8373071a002c373845d06620f7a005c3110015008615d8020804b0f64268401d80be0c4400e4023838a161200ec77700be1de400e806a803300642da401188461e0a007c0950b3d00260328001056200240d4834b0bc6003c1ac83bf04ba1b5c037855904a5003e008800903520ac4007802300120d2c000825d00ee067a011c311001210043c985e30df200941bc81d1008e02b4231401187561df2007c1690069002600780490562002413582c300021d7412e400f86221b8c00884db0562002413582c304b6004420083110002012434a80230166003c32681d9079a1d3438e40238802073c05681cb010200ec3718443047606b413a875507f6008c2ac825d0632035c1eb40238dc6046c2218775018e0c9c03180890172008c20481250bbe12142e986c702c215a2008c31100021d5402486e30a2a046c05d80110bee18fc173863c80930c4437182b1001209ac16181ab04ea0d640298049008a01e2024c5150802009635a81290c410026188800880230d942e8400980021b8c221800905621a543aa80110f260c6408d80a5004a01c40fb85590f8a02d2012c38b016e1f14039806905fa1c5c03d83dc80230124004838b00ca0ac434a8359004a014c198814b0bc600440dc84350dce07fc20b82c100fa076a024c00905621a5402d80490f8a01cc0fb806907aa1c5a02dc6e300021d5408d800905621dd413486f680230f543988809077a089a004c00900b60ac43e2801101ca0132044c31105fe0c9c373400986221b8c00480b5056205a419384010019002618880b5012202dc0fb80bf01b60ac41c580650d2a00043be8377017a)) (q (ReplayFast.packedGroup 5 0x2428f80070002010c310400180020024003806f00e6147a000c401000e00040294007800e005412d40078802002c004800d000e000402d83e7002200ac38e400b814a002403680078126013a000c4c7080200043278005805a004c00740018802131c169801704b6001c1fe80370002001400e819704be01ac00d82b7013601840438043003100161a0803707fa001c05284c70962097c130806b0f6209cc0058045043e00cc03140018802005c12d8341006e003400380a5098e02e40028093017612c415f82c1012a07242f180450a3e0b5c219800b0086027c041800104ea097410e84a30033184c306400584b600dc05c80050802005c00384c705a6019400e813d0046015c020834500b20184309801f0032021a00fc2b1003d008e263806f0d11007e26383c903b207541e6873a803b008c027401b80f60ad40354017898e136c0548015800e012a002c11f002a131c03280050126002412d85e3002e0bbc05b401980861832002c015098e00141b74017802a00341af83e7027a0d1200ac02d00210016284803d0009004600a800f809a002612d80078802011c007812f0ffa01e403784db006201e40038099004a134432184db004a000c3898009002e19c2004c33b0cc5001e00180090272100400c80348007000c028825b013201ec03780110092001c097840100a5001e03d825b013201bc0088049000e174400e84d1002e006a00ec07b04b60264001806f0022012400f80528023096c037807b0022136c12d806f0061006e00e80f480231004034400f80ba014a001c25b002201bc04c800f04ae00a400184010181000e2008039031e06341e5800305a20b92008c06704ae01ec3d6825b080200a4013802e800f003c12d8093000e004412c82570052100405a877710021e5c02b40118022096c003809300f6100400d8055041e110c3d6869f03361a4a02ac13b001e1f1c3ed848a8023024c007825b026a04ac05b80b50172015420086c90ca9003e15880b104b601c403782b10f32003c200801102720142008c25b013210dc037866f002213d2038c19d003a003e12d809900f6024c00380010f2610dc22187ad001e1ae2036c065011d019e03d87ea80a7014c333402780f20234013405d80f20234216806880a718141738662809700341af402f8d6e189417386b28037012c16f800d016e006c16883cf018602d42f1802f094e01f417b404b806e016a020c5db05d217ba013c42d0eca0212006c099004e003201dc4010c09009e021851e801b00342008099009e1812006c07d0126178c00680b309fa0c8c01d8040801b13f404985e300760264200800d0102) (q (ReplayFast.packedGroup 1 0x1e0f7800180021422002c04f0003100400387fd0002017c00284c70e39001e04980690003001c01083cf0001001e006825a8007000c28f40018802) (ReplayFast.packedGroup 0 0xc000803b02420012001c0070006170a000c03f0001)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12532 : (runProg 6 (evenMask 217) (s12532,get4 s12532 0) p12532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h16 h24 h44 h56 h60 h63 h64 h80 h84 h88 h100 h102 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u113 := Z2489
  have u17 := (R (R (R (R Z4717 u56 56) u63 63) u120 120) u127 127)
  have u81 := (R (R (R (R Z4718 u56 56) u63 63) u120 120) u127 127)
  have u33 := (R (R (R (R Z4719 u56 56) u63 63) u120 120) u127 127)
  have u97 := (R (R (R (R Z4720 u56 56) u63 63) u120 120) u127 127)
  have u20 := (R (R (R (R (R Z5414 u56 56) u63 63) u84 84) u120 120) u127 127)
  have u36 := (R (R (R (R (R Z5785 u56 56) u63 63) u100 100) u120 120) u127 127)
  have u39 := (R (R (R (R (R Z5834 u56 56) u63 63) u103 103) u120 120) u127 127)
  have u52 := (R u60 (R u36 (R u20 Z2648 20) 36) 60)
  have good : Claims4 f s12532 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z1307,(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R Z6785 u16 16) u80 80)⟩,⟨Z300,(R u29 Z1504 29),Z3417,Z7536⟩,⟨Z539,(R u102 Z1974 102),Z4887,Z539⟩,⟨(R (R Z933 u81 81) u84 84),(R u45 Z2332 45),(R (R Z5508 u63 63) u127 127),(R (R Z933 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z71 65),Z1360,Z2946,(R (R Z6863 u44 44) u52 52)⟩,⟨Z353,(R u93 Z1536 93),Z3579,(R (R Z7712 u44 44) u52 52)⟩,⟨Z565,(R Z2159 u44 44),Z5058,Z565⟩,⟨(R u24 (R u20 Z1000 20) 24),(R u45 Z2383 45),(R (R Z5652 u63 63) u127 127),(R u24 (R u20 Z1000 20) 24)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u60 (R u20 Z1422 20) 60),(R (R Z3046 u124 124) u127 127),(R (R (R Z7300 u16 16) u44 44) u80 80)⟩,⟨(R u65 Z446 65),Z1645,Z3762,(R u65 Z446 65)⟩,⟨(R Z617 u80 80),Z2217,(R (R Z5177 u63 63) u127 127),(R Z617 u80 80)⟩,⟨(R Z1147 u88 88),(R Z2483 u80 80),(R (R Z5748 u56 56) u120 120),(R Z1147 u88 88)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z1465 u84 84) u124 124),Z3208,(R (R (R Z7454 u16 16) u44 44) u80 80)⟩,⟨Z498,(R (R Z1817 u97 97) u103 103),(R (R Z4767 u63 63) u127 127),Z498⟩,⟨(R Z746 u16 16),(R (R Z2293 u100 100) u124 124),(R (R Z5297 u63 63) u127 127),(R Z746 u16 16)⟩,⟨(R u24 Z1203 24),(R u113 Z2555 113),(R (R (R Z6327 u16 16) u52 52) u80 80),(R u24 Z1203 24)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1335,Z2734,(R (R (R Z6792 u16 16) u64 64) u80 80)⟩,⟨(R u39 Z320 39),(R u29 Z1508 29),Z3452,(R (R Z7556 u52 52) u64 64)⟩,⟨Z545,(R u39 (R u36 Z2035 36) 39),(R (R (R (R Z4900 u56 56) u63 63) u120 120) u127 127),Z545⟩,⟨Z980,(R u45 Z2339 45),(R (R Z5541 u63 63) u127 127),Z980⟩⟩,⟨⟨(R u65 Z116 65),Z1385,Z2965,(R (R Z6938 u16 16) u80 80)⟩,⟨(R u24 Z369 24),(R u29 Z1564 29),Z3614,(R Z7742 u52 52)⟩,⟨Z594,Z2178,Z5096,Z594⟩,⟨(R u93 Z1070 93),(R u45 (R u39 Z2397 39) 45),(R (R Z5662 u63 63) u127 127),(R u93 Z1070 93)⟩⟩,⟨⟨(R Z188 u84 84),(R u60 (R u20 Z1428 20) 60),(R u60 Z3056 60),(R (R (R Z7404 u16 16) u44 44) u80 80)⟩,⟨Z471,(R (R Z1657 u80 80) u88 88),Z3861,Z471⟩,⟨(R u109 (R u93 Z660 93) 109),Z2223,(R (R Z5188 u56 56) u120 120),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u24 Z1158 24),(R Z2487 u80 80),(R (R Z5846 u63 63) u127 127),(R u24 Z1158 24)⟩⟩,⟨⟨Z281,(R u93 Z1485 93),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z7467 u16 16) u64 64) u80 80)⟩,⟨Z503,(R u36 Z1831 36),Z4799,Z503⟩,⟨Z768,(R u45 Z2302 45),(R (R Z5312 u63 63) u127 127),Z768⟩,⟨(R u24 (R u20 Z1212 20) 24),(R u113 Z2602 113),(R Z6378 u52 52),(R u24 (R u20 Z1212 20) 24)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1348,(R u102 Z2780 102),(R Z6811 u44 44)⟩,⟨Z332,(R u93 Z1528 93),Z3460,(R Z7606 u52 52)⟩,⟨Z551,(R u102 Z2071 102),(R (R Z4962 u56 56) u120 120),Z551⟩,⟨(R (R Z985 u81 81) u84 84),(R u109 Z2359 109),(R (R (R (R Z5583 u56 56) u63 63) u120 120) u127 127),(R (R Z985 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z126 65),Z1408,Z2992,(R (R Z7074 u16 16) u80 80)⟩,⟨(R Z401 u80 80),(R u93 Z1581 93),Z3620,(R Z7780 u44 44)⟩,⟨Z601,Z2185,Z5127,Z601⟩,⟨Z1101,Z2435,(R (R (R (R Z5704 u56 56) u63 63) u120 120) u127 127),Z1101⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R u60 Z1432 60),(R u109 (R u93 Z3141 93) 109),(R (R Z7419 u16 16) u80 80)⟩,⟨Z483,(R (R Z1762 u97 97) u100 100),Z3874,Z483⟩,⟨(R Z694 u16 16),Z2238,Z5220,(R Z694 u16 16)⟩,⟨Z1192,(R u113 Z2511 113),(R (R (R (R Z5859 u56 56) u63 63) u120 120) u127 127),Z1192⟩⟩,⟨⟨(R u102 Z286 102),(R u93 Z1491 93),(R (R Z3316 u120 120) u124 124),(R (R (R Z7477 u16 16) u52 52) u80 80)⟩,⟨Z509,(R u102 Z1962 102),(R (R Z4822 u56 56) u120 120),Z509⟩,⟨(R Z774 u80 80),(R u109 Z2317 109),(R (R Z5453 u63 63) u127 127),(R Z774 u80 80)⟩,⟨Z1254,(R u113 Z2613 113),(R (R Z6716 u16 16) u80 80),Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1356,(R (R (R Z2837 u103 103) u120 120) u127 127),Z6836⟩,⟨(R Z348 u103 103),(R u93 Z1532 93),Z3566,(R (R Z7622 u52 52) u64 64)⟩,⟨Z559,(R u109 Z2115 109),(R (R Z5038 u56 56) u120 120),Z559⟩,⟨(R u20 Z992 20),(R u109 (R u102 Z2363 102) 109),(R (R Z5637 u63 63) u127 127),(R u20 Z992 20)⟩⟩,⟨⟨(R u65 Z130 65),Z1412,(R Z2996 u124 124),(R (R Z7191 u16 16) u80 80)⟩,⟨(R u1 Z408 1),(R u93 Z1593 93),Z3719,Z7815⟩,⟨Z611,Z2189,Z5146,Z611⟩,⟨(R Z1142 u88 88),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z5737 u63 63) u127 127),(R Z1142 u88 88)⟩⟩,⟨⟨(R u65 Z233 65),Z1451,(R Z3181 u64 64),(R (R Z7444 u16 16) u80 80)⟩,⟨Z492,(R (R (R Z1812 u97 97) u100 100) u103 103),Z3879,Z492⟩,⟨(R Z719 u80 80),Z2281,Z5247,(R Z719 u80 80)⟩,⟨(R Z1197 u88 88),(R u113 Z2551 113),(R Z6006 u52 52),(R Z1197 u88 88)⟩⟩,⟨⟨Z290,Z1500,Z3333,(R Z7495 u52 52)⟩,⟨Z522,(R u102 Z1969 102),(R (R Z4837 u63 63) u127 127),Z522⟩,⟨Z929,(R u109 Z2321 109),(R (R Z5493 u63 63) u127 127),Z929⟩,⟨(R u93 Z1287 93),(R u113 Z2617 113),(R (R Z6779 u16 16) u80 80),(R u93 Z1287 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1329,(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R Z6786 u16 16) u44 44) u80 80)⟩,⟨Z308,(R u29 Z1505 29),Z3427,(R (R Z7546 u44 44) u52 52)⟩,⟨Z541,(R u102 Z1975 102),(R (R Z4888 u63 63) u127 127),Z541⟩,⟨(R Z934 u81 81),(R u45 Z2333 45),(R (R Z5520 u63 63) u127 127),(R Z934 u81 81)⟩⟩,⟨⟨Z87,Z1382,(R u60 Z2958 60),(R Z6871 u52 52)⟩,⟨(R u24 Z359 24),(R u29 Z1554 29),Z3589,(R (R Z7717 u44 44) u64 64)⟩,⟨(R (R Z588 u16 16) u44 44),Z2164,(R (R Z5069 u56 56) u120 120),(R (R Z588 u16 16) u44 44)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R u45 (R u39 Z2384 39) 45),Z5656,(R u24 (R u20 Z1001 20) 24)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),Z1425,(R (R Z3048 u124 124) u127 127),(R (R (R Z7301 u16 16) u52 52) u80 80)⟩,⟨(R u65 Z447 65),(R (R Z1653 u80 80) u88 88),Z3763,(R u65 Z447 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z2219,(R (R Z5179 u56 56) u120 120),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u24 Z1149 24),(R Z2484 u80 80),(R (R (R (R Z5749 u56 56) u63 63) u120 120) u127 127),(R u24 Z1149 24)⟩⟩,⟨⟨Z275,(R u29 Z1473 29),Z3209,(R (R (R Z7455 u16 16) u52 52) u80 80)⟩,⟨Z499,(R u36 Z1819 36),Z4771,Z499⟩,⟨(R Z747 u16 16),(R (R Z2294 u100 100) u124 124),(R (R Z5306 u63 63) u127 127),(R Z747 u16 16)⟩,⟨(R u24 Z1204 24),(R u113 Z2556 113),(R (R (R Z6328 u16 16) u52 52) u80 80),(R u24 Z1204 24)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z1336,(R u102 Z2768 102),(R Z6799 u44 44)⟩,⟨Z328,(R u29 Z1509 29),Z3454,(R Z7582 u52 52)⟩,⟨Z546,(R u39 (R u36 Z2037 36) 39),(R (R Z4903 u63 63) u127 127),Z546⟩,⟨Z981,(R u109 Z2356 109),(R (R Z5571 u63 63) u127 127),Z981⟩⟩,⟨⟨(R u65 Z117 65),Z1388,Z2982,(R (R (R Z6939 u16 16) u44 44) u80 80)⟩,⟨(R u24 Z372 24),(R u29 Z1565 29),Z3615,(R Z7757 u52 52)⟩,⟨Z595,Z2182,(R (R Z5098 u56 56) u120 120),Z595⟩,⟨(R u93 Z1082 93),(R u109 Z2409 109),(R (R Z5692 u63 63) u127 127),(R u93 Z1082 93)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u60 Z1429 60),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R (R Z7405 u16 16) u52 52) u80 80)⟩,⟨Z472,(R (R Z1658 u80 80) u88 88),Z3864,Z472⟩,⟨(R u109 (R u93 Z663 93) 109),Z2224,(R (R (R (R Z5189 u56 56) u63 63) u120 120) u127 127),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1186,(R u113 Z2506 113),(R (R (R (R Z5849 u56 56) u63 63) u120 120) u127 127),Z1186⟩⟩,⟨⟨(R u102 Z282 102),(R u93 Z1486 93),(R (R Z3313 u124 124) u127 127),(R (R (R (R Z7468 u16 16) u44 44) u52 52) u80 80)⟩,⟨Z504,(R u109 (R u102 Z1906 102) 109),Z4802,Z504⟩,⟨(R Z771 u80 80),(R u109 Z2313 109),Z5420,(R Z771 u80 80)⟩,⟨(R u24 (R u20 Z1213 20) 24),(R u113 Z2604 113),Z6395,(R u24 (R u20 Z1213 20) 24)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1349,(R Z2782 u120 120),(R Z6812 u52 52)⟩,⟨Z334,(R u93 Z1529 93),Z3463,Z7610⟩,⟨Z555,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R Z4978 u63 63) u127 127),Z555⟩,⟨(R (R Z986 u81 81) u84 84),(R u109 (R u102 Z2360 102) 109),(R (R Z5586 u63 63) u127 127),(R (R Z986 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z127 65),Z1409,(R Z2993 u124 124),(R (R Z7078 u16 16) u80 80)⟩,⟨(R (R Z403 u80 80) u88 88),(R u93 Z1582 93),Z3708,(R Z7785 u52 52)⟩,⟨Z605,Z2186,(R (R Z5137 u63 63) u127 127),Z605⟩,⟨(R u24 Z1107 24),(R (R Z2456 u44 44) u64 64),(R (R Z5707 u63 63) u127 127),(R u24 Z1107 24)⟩⟩,⟨⟨(R u1 Z195 1),Z1440,(R u109 (R u93 Z3150 93) 109),(R (R (R Z7422 u16 16) u64 64) u80 80)⟩,⟨Z486,Z1765,Z3875,Z486⟩,⟨(R Z695 u16 16),Z2269,(R (R Z5221 u63 63) u127 127),(R Z695 u16 16)⟩,⟨Z1193,(R u113 Z2512 113),(R (R Z5862 u63 63) u127 127),Z1193⟩⟩,⟨⟨Z287,(R u93 Z1492 93),Z3317,(R (R (R (R Z7478 u16 16) u52 52) u64 64) u80 80)⟩,⟨Z512,(R u102 Z1966 102),(R (R Z4825 u63 63) u127 127),Z512⟩,⟨Z776,(R u109 Z2318 109),(R (R Z5460 u56 56) u120 120),Z776⟩,⟨(R u29 Z1255 29),(R u113 Z2614 113),(R (R Z6733 u16 16) u80 80),(R u29 Z1255 29)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1357,(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6842 u52 52)⟩,⟨(R Z350 u103 103),(R u93 Z1533 93),Z3570,Z7702⟩,⟨Z561,(R u109 Z2116 109),(R (R Z5046 u63 63) u127 127),Z561⟩,⟨(R u24 (R u20 Z994 20) 24),(R u109 (R u102 Z2364 102) 109),(R (R Z5642 u63 63) u127 127),(R u24 (R u20 Z994 20) 24)⟩⟩,⟨⟨Z141,Z1413,(R Z2998 u124 124),(R Z7259 u52 52)⟩,⟨(R u65 Z434 65),Z1606,Z3724,(R (R Z7819 u44 44) u52 52)⟩,⟨(R Z612 u80 80),Z2209,(R (R Z5147 u63 63) u127 127),(R Z612 u80 80)⟩,⟨(R Z1143 u88 88),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z5739 u56 56) u120 120),(R Z1143 u88 88)⟩⟩,⟨⟨Z244,(R Z1460 u84 84),(R Z3182 u64 64),(R (R (R Z7446 u16 16) u44 44) u80 80)⟩,⟨Z495,(R (R (R Z1813 u97 97) u100 100) u103 103),Z3881,Z495⟩,⟨(R Z720 u80 80),(R (R Z2289 u100 100) u124 124),(R (R Z5257 u63 63) u127 127),(R Z720 u80 80)⟩,⟨(R Z1198 u88 88),(R u113 Z2552 113),(R Z6008 u52 52),(R Z1198 u88 88)⟩⟩,⟨⟨(R u102 Z291 102),(R u29 Z1501 29),Z3337,Z7498⟩,⟨Z529,(R u102 Z1971 102),(R (R Z4848 u63 63) u127 127),Z529⟩,⟨(R (R Z930 u81 81) u84 84),(R u109 Z2322 109),(R (R Z5498 u63 63) u127 127),(R (R Z930 u81 81) u84 84)⟩,⟨(R u93 Z1292 93),Z2626,(R (R Z6780 u16 16) u80 80),(R u93 Z1292 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1330,(R u113 Z2708 113),(R (R (R Z6787 u16 16) u52 52) u80 80)⟩,⟨(R u39 Z309 39),(R u29 Z1506 29),Z3432,(R Z7554 u52 52)⟩,⟨Z543,(R u102 Z1976 102),(R (R Z4893 u63 63) u127 127),Z543⟩,⟨(R u20 Z941 20),(R u45 Z2335 45),(R (R Z5531 u63 63) u127 127),(R u20 Z941 20)⟩⟩,⟨⟨(R u1 Z99 1),Z1383,(R u60 Z2959 60),(R Z6872 u52 52)⟩,⟨(R u24 Z363 24),(R u29 Z1555 29),Z3591,(R Z7720 u52 52)⟩,⟨(R (R Z591 u16 16) u44 44),Z2176,Z5090,(R (R Z591 u16 16) u44 44)⟩,⟨(R u20 Z1003 20),(R u45 Z2386 45),(R (R Z5659 u56 56) u120 120),(R u20 Z1003 20)⟩⟩,⟨⟨Z172,(R u60 Z1426 60),(R Z3049 u124 124),(R (R Z7400 u16 16) u80 80)⟩,⟨Z455,(R Z1655 u80 80),Z3764,Z455⟩,⟨(R u45 (R u29 Z634 29) 45),Z2220,(R (R Z5182 u63 63) u127 127),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u24 Z1154 24),(R Z2485 u80 80),(R (R Z5752 u63 63) u127 127),(R u24 Z1154 24)⟩⟩,⟨⟨Z276,(R u29 Z1483 29),Z3306,(R (R (R Z7461 u16 16) u44 44) u80 80)⟩,⟨Z500,(R u36 Z1822 36),Z4782,Z500⟩,⟨(R Z748 u16 16),(R u45 Z2297 45),(R (R Z5308 u56 56) u120 120),(R Z748 u16 16)⟩,⟨(R u24 (R u20 Z1207 20) 24),(R u113 Z2557 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u24 (R u20 Z1207 20) 24)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1344,(R u102 Z2777 102),(R Z6800 u52 52)⟩,⟨Z329,(R u29 Z1510 29),Z3456,(R Z7599 u52 52)⟩,⟨Z548,(R u39 Z2039 39),(R (R Z4917 u56 56) u120 120),Z548⟩,⟨(R (R Z983 u81 81) u84 84),(R u109 (R u102 Z2357 102) 109),(R (R Z5576 u63 63) u127 127),(R (R Z983 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z118 65),Z1394,Z2989,Z7006⟩,⟨Z380,(R u29 Z1567 29),Z3618,(R Z7770 u52 52)⟩,⟨Z599,Z2183,Z5100,Z599⟩,⟨(R u93 Z1083 93),(R u109 Z2412 109),(R (R Z5701 u63 63) u127 127),(R u93 Z1083 93)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R u20 Z1430 20),(R (R u60 (R (R Z3078 u44 44) u52 52) 60) u64 64),(R (R (R Z7416 u16 16) u44 44) u80 80)⟩,⟨Z475,(R u102 Z1755 102),Z3866,Z475⟩,⟨(R u109 (R u93 Z664 93) 109),Z2235,Z5211,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1187,(R u113 Z2507 113),(R (R Z5852 u63 63) u127 127),Z1187⟩⟩,⟨⟨Z284,(R u93 Z1489 93),(R (R Z3314 u120 120) u127 127),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80)⟩,⟨Z505,(R u102 Z1956 102),(R (R Z4809 u56 56) u120 120),Z505⟩,⟨(R Z772 u80 80),(R u109 Z2314 109),(R (R Z5442 u63 63) u127 127),(R Z772 u80 80)⟩,⟨(R u24 Z1215 24),(R u113 Z2605 113),(R Z6426 u52 52),(R u24 Z1215 24)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1354,Z2787,Z6815⟩,⟨Z340,(R u93 Z1530 93),Z3563,(R (R Z7612 u44 44) u52 52)⟩,⟨Z556,(R u45 Z2084 45),Z4991,Z556⟩,⟨(R u24 (R u20 Z990 20) 24),(R u109 Z2361 109),(R (R Z5597 u63 63) u127 127),(R u24 (R u20 Z990 20) 24)⟩⟩,⟨⟨(R u65 Z128 65),Z1410,(R Z2994 u124 124),(R Z7089 u52 52)⟩,⟨(R (R Z404 u80 80) u88 88),(R u93 Z1590 93),Z3710,(R (R Z7797 u44 44) u52 52)⟩,⟨Z606,Z2187,Z5141,Z606⟩,⟨(R u24 Z1111 24),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z5734 u56 56) u120 120),(R u24 Z1111 24)⟩⟩,⟨⟨(R u65 Z221 65),Z1442,Z3158,(R (R (R Z7438 u16 16) u52 52) u80 80)⟩,⟨Z488,(R u39 (R u36 Z1770 36) 39),Z3876,Z488⟩,⟨Z696,Z2272,(R (R Z5234 u63 63) u127 127),Z696⟩,⟨(R Z1195 u88 88),(R u113 Z2515 113),(R (R (R (R Z5865 u56 56) u63 63) u120 120) u127 127),(R Z1195 u88 88)⟩⟩,⟨⟨(R u102 Z288 102),(R u93 Z1493 93),Z3323,(R (R (R Z7487 u16 16) u64 64) u80 80)⟩,⟨Z518,(R u102 Z1967 102),Z4831,Z518⟩,⟨(R u20 Z894 20),(R u109 Z2319 109),Z5462,(R u20 Z894 20)⟩,⟨(R u93 Z1281 93),(R u113 Z2615 113),(R Z6742 u52 52),(R u93 Z1281 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1358,(R u113 Z2921 113),(R Z6850 u52 52)⟩,⟨(R Z351 u103 103),(R u93 Z1534 93),Z3572,Z7709⟩,⟨Z562,(R Z2133 u97 97),(R (R Z5047 u56 56) u120 120),Z562⟩,⟨(R u24 (R u20 Z995 20) 24),(R u109 Z2365 109),(R (R Z5646 u63 63) u127 127),(R u24 (R u20 Z995 20) 24)⟩⟩,⟨⟨(R u20 Z158 20),(R u60 Z1417 60),(R u60 Z3009 60),(R (R Z7298 u16 16) u80 80)⟩,⟨(R u65 Z440 65),(R (R Z1629 u16 16) u64 64),Z3758,(R (R Z7820 u44 44) u52 52)⟩,⟨(R Z614 u80 80),(R Z2212 u44 44),(R (R Z5174 u56 56) u120 120),(R Z614 u80 80)⟩,⟨(R Z1144 u88 88),Z2467,(R (R Z5742 u63 63) u127 127),(R Z1144 u88 88)⟩⟩,⟨⟨Z247,(R (R Z1463 u84 84) u124 124),Z3195,(R (R (R Z7447 u16 16) u52 52) u80 80)⟩,⟨Z496,(R (R (R Z1814 u97 97) u100 100) u103 103),Z4734,Z496⟩,⟨(R Z721 u80 80),(R Z2291 u124 124),Z5261,(R Z721 u80 80)⟩,⟨(R Z1199 u88 88),(R u113 Z2553 113),(R (R (R Z6324 u16 16) u44 44) u80 80),(R Z1199 u88 88)⟩⟩,⟨⟨(R u102 Z293 102),(R u29 Z1502 29),Z3339,(R Z7516 u52 52)⟩,⟨Z531,(R u102 Z1972 102),(R (R Z4855 u56 56) u120 120),Z531⟩,⟨(R (R Z931 u81 81) u84 84),(R u109 Z2328 109),(R (R Z5504 u56 56) u120 120),(R (R Z931 u81 81) u84 84)⟩,⟨(R u93 Z1293 93),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z6782 u16 16) u80 80),(R u93 Z1293 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1333,(R u113 Z2713 113),(R (R Z6790 u16 16) u80 80)⟩,⟨(R u39 Z310 39),(R u29 Z1507 29),Z3434,(R Z7555 u52 52)⟩,⟨Z544,(R u39 Z1983 39),(R (R Z4897 u63 63) u127 127),Z544⟩,⟨Z979,(R u45 Z2336 45),(R (R Z5538 u56 56) u120 120),Z979⟩⟩,⟨⟨(R u65 Z115 65),Z1384,(R u60 Z2962 60),(R (R Z6873 u52 52) u64 64)⟩,⟨(R u24 Z365 24),(R u29 Z1556 29),Z3595,(R Z7735 u52 52)⟩,⟨Z593,Z2177,Z5091,Z593⟩,⟨(R u29 Z1044 29),(R u45 Z2395 45),Z5661,(R u29 Z1044 29)⟩⟩,⟨⟨Z178,(R u20 Z1427 20),(R (R Z3050 u124 124) u127 127),(R (R Z7403 u16 16) u80 80)⟩,⟨Z459,(R (R Z1656 u80 80) u88 88),Z3823,Z459⟩,⟨(R u109 (R u93 Z654 93) 109),Z2222,(R (R Z5186 u63 63) u127 127),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u24 Z1155 24),(R Z2486 u80 80),(R (R Z5839 u56 56) u120 120),(R u24 Z1155 24)⟩⟩,⟨⟨(R u102 Z277 102),(R u93 Z1484 93),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z7462 u16 16) u52 52) u80 80)⟩,⟨Z501,(R u36 Z1825 36),(R (R Z4783 u63 63) u127 127),Z501⟩,⟨Z750,(R u45 Z2298 45),(R (R (R (R Z5309 u56 56) u63 63) u120 120) u127 127),Z750⟩,⟨(R u24 Z1209 24),(R u113 Z2558 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u24 Z1209 24)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1345,Z2778,Z6803⟩,⟨Z331,(R u93 Z1527 93),Z3458,Z7603⟩,⟨Z550,(R u36 Z2048 36),(R (R Z4933 u56 56) u120 120),Z550⟩,⟨(R (R Z984 u81 81) u84 84),(R u109 Z2358 109),(R (R Z5580 u63 63) u127 127),(R (R Z984 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z125 65),Z1407,Z2991,(R (R Z7069 u16 16) u80 80)⟩,⟨(R (R Z400 u80 80) u88 88),(R u93 Z1580 93),Z3619,(R (R Z7776 u44 44) u52 52)⟩,⟨Z600,Z2184,(R (R Z5101 u63 63) u127 127),Z600⟩,⟨Z1095,(R u109 Z2421 109),(R (R Z5703 u56 56) u120 120),Z1095⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R u60 (R u20 Z1431 20) 60),(R u45 (R u29 Z3115 29) 45),(R (R (R Z7417 u16 16) u52 52) u80 80)⟩,⟨Z478,(R u102 Z1756 102),Z3873,Z478⟩,⟨Z671,Z2237,Z5215,Z671⟩,⟨Z1190,(R u113 Z2508 113),(R (R Z5856 u63 63) u127 127),Z1190⟩⟩,⟨⟨Z285,(R u93 Z1490 93),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z7476 u16 16) u52 52) u80 80)⟩,⟨Z506,(R u102 Z1957 102),Z4815,Z506⟩,⟨(R Z773 u80 80),(R u109 Z2315 109),Z5443,(R Z773 u80 80)⟩,⟨(R u24 (R u20 Z1218 20) 24),(R u113 Z2612 113),(R Z6548 u52 52),(R u24 (R u20 Z1218 20) 24)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1355,(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6833 u52 52)⟩,⟨Z343,(R u93 Z1531 93),Z3564,(R Z7620 u52 52)⟩,⟨Z557,(R u109 Z2110 109),(R (R Z5001 u63 63) u127 127),Z557⟩,⟨(R u20 Z991 20),(R u109 Z2362 109),(R (R Z5607 u63 63) u127 127),(R u20 Z991 20)⟩⟩,⟨⟨(R u65 Z129 65),Z1411,(R Z2995 u124 124),(R Z7101 u52 52)⟩,⟨(R (R Z405 u80 80) u88 88),(R u93 Z1591 93),Z3715,(R Z7806 u52 52)⟩,⟨Z607,Z2188,(R (R Z5144 u56 56) u120 120),Z607⟩,⟨Z1140,(R (R Z2459 u16 16) u64 64),Z5736,Z1140⟩⟩,⟨⟨(R u65 Z227 65),Z1445,(R Z3179 u64 64),(R (R (R Z7443 u16 16) u64 64) u80 80)⟩,⟨Z489,Z1811,Z3878,Z489⟩,⟨(R Z718 u80 80),Z2275,(R (R Z5246 u63 63) u127 127),(R Z718 u80 80)⟩,⟨(R Z1196 u88 88),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R (R Z5871 u56 56) u63 63) u120 120) u127 127),(R Z1196 u88 88)⟩⟩,⟨⟨(R u102 Z289 102),(R u93 Z1499 93),Z3331,(R Z7494 u44 44)⟩,⟨Z519,(R u102 Z1968 102),Z4836,Z519⟩,⟨Z926,(R u109 Z2320 109),(R (R Z5463 u63 63) u127 127),Z926⟩,⟨(R u93 Z1286 93),(R u113 Z2616 113),(R (R Z6764 u16 16) u80 80),(R u93 Z1286 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1359,Z2942,(R Z6857 u52 52)⟩,⟨(R Z352 u103 103),(R u93 Z1535 93),Z3574,Z7710⟩,⟨Z563,Z2136,(R (R (R (R Z5053 u56 56) u63 63) u120 120) u127 127),Z563⟩,⟨(R u20 Z997 20),Z2382,(R (R (R (R Z5649 u56 56) u63 63) u120 120) u127 127),(R u20 Z997 20)⟩⟩,⟨⟨(R u36 Z159 36),(R u60 Z1420 60),Z3045,(R (R Z7299 u16 16) u80 80)⟩,⟨(R u65 Z441 65),Z1639,Z3759,(R (R Z7821 u44 44) u52 52)⟩,⟨(R Z616 u80 80),(R Z2213 u44 44),Z5176,(R Z616 u80 80)⟩,⟨(R Z1145 u88 88),Z2478,(R (R Z5746 u63 63) u127 127),(R Z1145 u88 88)⟩⟩,⟨⟨Z261,(R (R Z1464 u84 84) u124 124),Z3207,(R (R Z7453 u16 16) u80 80)⟩,⟨Z497,(R (R Z1815 u97 97) u100 100),Z4737,Z497⟩,⟨Z722,(R (R Z2292 u100 100) u124 124),(R (R Z5267 u63 63) u127 127),Z722⟩,⟨(R u24 (R u20 Z1202 20) 24),(R u113 Z2554 113),(R (R (R Z6326 u16 16) u52 52) u80 80),(R u24 (R u20 Z1202 20) 24)⟩⟩,⟨⟨Z294,(R u29 Z1503 29),Z3372,Z7519⟩,⟨Z536,(R u102 Z1973 102),(R (R Z4858 u63 63) u127 127),Z536⟩,⟨(R (R Z932 u81 81) u84 84),(R u45 Z2330 45),(R (R (R (R Z5505 u56 56) u63 63) u120 120) u127 127),(R (R Z932 u81 81) u84 84)⟩,⟨(R u93 Z1299 93),(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R Z6783 u16 16) u80 80),(R u93 Z1299 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12532 ok12532)
