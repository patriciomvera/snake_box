import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s33444 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 15033172008) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 1071941932593037320) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 7674674271766769500168) (lf 16443580645) (lf 16443580645))) (node (node (lf 22541666164741) (lf 3391869) (lf 22541666164741) (lf 22541666164741)) (node (lf 15906218149) (lf 8264843990133075312664) (lf 15906218149) (lf 15906218149)) (node (lf 128106595147913) (lf 1130533258775068692) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127393965) (lf 1153022669609173012) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161207443) (lf 864774695634100248) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460773) (lf 7379508363183486566428) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 1130538757407031332) (lf 1728595) (lf 1728595)) (node (lf 7986815033) (lf 1108016358136594464) (lf 7986815033) (lf 7986815033))) (node (node (lf 18143619768329) (lf 100063074869302) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565532881048) (lf 7084333445201925619756) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510321741) (lf 1130533262801600592) (lf 6510321741) (lf 6510321741)) (node (lf 3162391) (lf 1153035866970128452) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3539279) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 109962840309806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 1130511268005314572) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 9076734907762302648328) (lf 7986798663) (lf 7986798663))) (node (node (lf 5033271307) (lf 13087473688) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 918817891967893528) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1679437) (lf 1130517865746268182) (lf 1679437) (lf 1679437)) (node (lf 131407344877742) (lf 9076734915458884042774) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12147925139) (lf 918841536836894748) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855654) (lf 864777994169024542) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269451923604) (lf 1130537658029604902) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9445872513900345131228) (lf 7674728330355460833316) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12416393365) (lf 138551552344176) (lf 12416393365) (lf 12416393365)) (node (lf 1564827) (lf 900815590502498350) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 1099008061853302892) (lf 15101321431) (lf 15101321431)) (node (lf 3244321) (lf 1153052359779008582) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074084997) (lf 3473761) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 112162400469046) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 738675560569667598) (lf 1630279) (lf 1630279)) (node (lf 7584161833) (lf 7674737324360576057356) (lf 7584161833) (lf 7584161833))) (node (node (lf 95118293049483) (lf 13087703092) (lf 95118293049483) (lf 95118293049483)) (node (lf 12886327468) (lf 810731503327019032) (lf 12886327468) (lf 12886327468)) (node (lf 121510062301325) (lf 108862053597216) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577880275) (lf 1071947978161569824) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836387863) (lf 963877533244899358) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 7379508364282998194206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 1130534360702631992) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304157438144) (lf 1153056755543883812) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 85837127663780156267462668) (lf 10469310492) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107765) (lf 918844282663174216) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942032) (lf 8559955857719852957704) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457325) (lf 1153055660864077932) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764852231) (lf 3309933) (lf 4764852231) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 117661435084876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 85222083526676) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 1044913185855111182) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448981879698046982) (lf 15033720928) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93091568025198314593337380) (lf 7084261378811794538524) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1504262754050588686) (lf 747687708499165220) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7986896951) (lf 1044943972181000224) (lf 7986896951) (lf 7986896951))) (node (node (lf 118208171532435) (lf 138551552344104) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953542169) (lf 900819985864507432) (lf 35737953542169) (lf 35737953542169)) (node (lf 1558296054108602394) (lf 140754334285892) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3178761) (lf 8707908139066776682552) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140077751713934) (lf 100066161770526) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 137997836353544) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 1107960283042938888) (lf 1925315) (lf 1925315)) (lf 3359035)))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 1106053) (lf 1106053)) (node (lf 29140078370853) (lf 98967589650476) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187618913452064) (lf 1107970729612066824) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 15906676933) (lf 1153022668803866632) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205152082650513412) (lf 3506557) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915460010125) (lf 6420178589958019465240) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012101) (lf 140747891441684) (lf 15638012101) (lf 15638012101)) (node (lf 1135037413930401964) (lf 9076843000750429503508) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 29139004497941) (lf 963859940656201752) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 7527091322972686172188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 1130504672680280102) (lf 16309215443) (lf 16309215443)) (node (lf 206716105818168) (lf 6789149506826970382372) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 31337759285257) (lf 918844288233209928) (lf 31337759285257) (lf 31337759285257)) (node (lf 516147) (lf 7084369473998944649260) (lf 516147) (lf 516147)) (node (lf 6241755165) (lf 140754334384208) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 1153049061109858372) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 11677859886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 1130517865075179532) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 9076842994153359736840) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 10940039198) (lf 11476787339) (lf 11476787339)) (node (lf 12819226791) (lf 6420241640352802766872) (lf 12819226791) (lf 12819226791)) (node (lf 59928551661581) (lf 1071941933532561430) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 1153052356557783062) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516071190661) (lf 89620667564060) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669491) (lf 1134993975837786142) (lf 135802102669491) (lf 135802102669491)) (node (lf 1540295949585891398) (lf 882806692436803640) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 9335178535360133824700) (lf 8560226089090658467876) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 237595) (lf 94568200896536) (lf 237595) (lf 237595)) (node (lf 2056371) (lf 819754095744565300) (lf 2056371) (lf 2056371)) (node (lf 193520556802128) (lf 1130538762238869612) (lf 193520556802128) (lf 193520556802128)) (node (lf 3227941) (lf 9076843033735778336848) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 138550679928886) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023044231) (lf 1130512367651176462) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108541542600) (lf 8781587004781436207116) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552966797) (lf 12885450816) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691421747) (lf 864774698855563288) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 127553751547936) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727329415221) (lf 891813885987192864) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 47832446984211) (lf 1134996726899245086) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653868811560468630) (lf 8265006123018195828766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761433) (lf 891820488761327684) (lf 1761433) (lf 1761433)) (node (lf 3219847) (lf 9076626837863919976486) (lf 3219847) (lf 3219847))) (node (node (lf 990895282651873428) (lf 100066027552796) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559221) (lf 1008918474234003532) (lf 12953559221) (lf 12953559221)) (node (lf 876611) (lf 675614713043927048) (lf 876611) (lf 876611)) (lf 3457327))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 33538124849165) (lf 123159664394326) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729796874249) (lf 747682760227078164) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722712141) (lf 8560172033800502018062) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 86871016292486) (lf 1335408) (lf 86871016292486) (lf 86871016292486)) (node (lf 101716973740181) (lf 9297870667660967264284) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223433) (lf 882795697320525860) (lf 6510223433) (lf 6510223433)) (node (lf 7986667575) (lf 1107994367903711264) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782210711) (lf 864786790262095907) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639449) (lf 1135007169977434152) (lf 3825639449) (lf 3825639449)) (node (lf 1810587) (lf 1130531063107223622) (lf 1810587) (lf 1810587)) (node (lf 3293449) (lf 9076870042139403075640) (lf 3293449) (lf 3293449))) (node (node (lf 35736342749209) (lf 117658348077086) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228309023) (lf 828747552714588168) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 7674584199774221926408) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 112161729380396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559225) (lf 1130481581190922252) (lf 12953559225) (lf 12953559225)) (node (lf 15369543845) (lf 9076680864566774104072) (lf 15369543845) (lf 15369543845))) (node (node (lf 83572078723204) (lf 3408255) (lf 83572078723204) (lf 83572078723204)) (node (lf 25841409253391) (lf 7526983234382605828120) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035209) (lf 738675561106538518) (lf 128107132035209) (lf 128107132035209)) (node (lf 925807) (lf 1153052356423565332) (lf 925807) (lf 925807))) (node (node (lf 10182836931263069331474) (lf 83570400190488) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 9002857885867424645268) (lf 8265006121918684200988) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728661) (lf 936839992360697894) (lf 1728661) (lf 1728661)) (node (lf 2056435) (lf 1153012775078117412) (lf 2056435) (lf 2056435))) (node (node (lf 84122774184073) (lf 1135017070347386952) (lf 84122774184073) (lf 84122774184073)) (node (lf 11584834534455200006170) (lf 9298167914032467279916) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 16980386013) (lf 1130534363923857512) (lf 16980386013) (lf 16980386013)) (node (lf 3490077) (lf 8781587036667273412678) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 109963242962996) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953832472922519257092) (lf 1130533258238197772) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040911047) (lf 9076870015751124008968) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957888523) (lf 1597480) (lf 24740957888523) (lf 24740957888523)) (node (lf 16040452239) (lf 6641611576436974796824) (lf 16040452239) (lf 16040452239)) (node (lf 130306155323595) (lf 90170355646496) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657386792662171752) (lf 936838887815544864) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10537312389) (lf 86865915215902) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 774706004842872862) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134471) (lf 936849887965347896) (lf 14430134471) (lf 14430134471)) (node (lf 25636487230) (lf 9076734923155465437220) (lf 25636487230) (lf 25636487230))) (node (node (lf 1269907) (lf 105563317338136) (lf 1269907) (lf 1269907)) (node (lf 9224227824150015983770) (lf 963869283820683316) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556703776) (lf 1130538762373087342) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162407) (lf 1153051260938453072) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728185999369) (lf 123158187999296) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486466154191170060422) (lf 1062934733740933134) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638249672) (lf 8781695091172493295628) (lf 15638249672) (lf 15638249672))) (node (node (lf 918828892453707914) (lf 13423370312) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12282388627) (lf 918817894384107544) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 130852286480416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664576181) (lf 1107986671322202144) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84023517546404981246148614) (lf 100066497314856) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 900806794409476126) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843401) (lf 1044942876092203076) (lf 1843401) (lf 1843401)) (node (lf 3326211) (lf 1153049059096592422) (lf 3326211) (lf 3326211))) (node (node (lf 18144022421519) (lf 117658213859356) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685058221) (lf 1130480481410842632) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 747672307484590088) (lf 1990885) (lf 1990885)) (lf 3391797))) (node (node (node (lf 10134610055) (lf 3375481) (lf 10134610055) (lf 10134610055)) (node (lf 11068532857727317475340) (lf 138553498501216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13490512069) (lf 1130511268542185492) (lf 13490512069) (lf 13490512069)) (node (lf 62129722466349) (lf 1153052356020912142) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206178758790) (lf 16912769148) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573461) (lf 963856087935942684) (lf 134702322573461) (lf 134702322573461)) (node (lf 62128917192781) (lf 1130517866685792292) (lf 62128917192781) (lf 62128917192781)) (node (lf 135805928259798) (lf 1098992666072973344) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 7896026205551489900690) (lf 963869282075697204) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719541) (lf 109958679560232) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826971) (lf 1130534361642156102) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 8560181070686570725444) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777241) (lf 11543085096) (lf 53328528777241) (lf 53328528777241)) (node (lf 516127) (lf 891797947497889800) (lf 516127) (lf 516127)) (node (lf 7047258181) (lf 1153011673687425032) (lf 7047258181) (lf 7047258181)) (lf 3440961)))) (node (node (node (node (lf 1597575) (lf 3490125) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 138550008840236) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1597507) (lf 738675560435449868) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 9076689871766028861448) (lf 7047274535) (lf 7047274535))) (node (node (lf 109961364447366) (lf 3539327) (lf 109961364447366) (lf 109961364447366)) (node (lf 11142112669538808283150) (lf 774702701744554008) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 630859) (lf 1130504671606538262) (lf 630859) (lf 630859)) (node (lf 7449960495) (lf 1044917583901622294) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516071190675) (lf 878288799225069596) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 9298077833243826683932) (lf 65424767508519) (lf 65424767508519)) (node (lf 2007237) (lf 1062940781927301158) (lf 2007237) (lf 2007237)) (node (lf 1711436585662906428) (lf 8781478931584518651940) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10268893321) (lf 1135019269370642508) (lf 10268893321) (lf 10268893321)) (node (lf 1548443) (lf 7896026214343152943150) (lf 1548443) (lf 1548443)) (node (lf 1810589) (lf 140753058881640) (lf 1810589) (lf 1810589)) (node (lf 3440927) (lf 9076843028238220197958) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 12080513076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758963909) (lf 698139315632504846) (lf 13758963909) (lf 13758963909)) (node (lf 15503777959) (lf 1044912086343483404) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652997285959254020) (lf 11678277678) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8781505959233624260750) (lf 783709905562746904) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 101165472088096) (lf 130305886871693) (lf 130305886871693)) (node (lf 1990771) (lf 828753594659684384) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 864780749256523806) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 7379481342685233922078) (lf 135801968418967) (lf 135801968418967)) (node (lf 14967038103) (lf 1062950677531951160) (lf 14967038103) (lf 14967038103)) (node (lf 17249042624) (lf 1153049058962374692) (lf 17249042624) (lf 17249042624))) (node (node (lf 33537319477261) (lf 123155503644696) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362575901) (lf 7896107283534492270646) (lf 4362575901) (lf 4362575901)) (node (lf 15101305041) (lf 140754334679156) (lf 15101305041) (lf 15101305041)) (node (lf 3326247) (lf 1153056758496673872) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 117661166649416) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 1130537656418992142) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 747675606019473422) (lf 16040960235) (lf 16040960235))) (node (node (lf 25840603750411) (lf 14362632278) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638464533) (lf 1134990677303492632) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449747471) (lf 135250333057056) (lf 7449747471) (lf 7449747471)) (node (lf 1135041812513980596) (lf 1044942872669356064) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118208171548823) (lf 117658683621416) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543159) (lf 819754091852234792) (lf 4362543159) (lf 4362543159)) (node (lf 123159665246360) (lf 1130534361507938372) (lf 123159665246360) (lf 123159665246360)) (node (lf 3482023) (lf 1153029269094957112) (lf 3482023) (lf 3482023))) (node (node (lf 855771350710796430) (lf 10603528222) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091053) (lf 1130484879457419272) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 936823494652723208) (lf 1990887) (lf 1990887)) (lf 3408183))) (node (node (node (lf 13355901063) (lf 3506553) (lf 13355901063) (lf 13355901063)) (node (lf 15906218155) (lf 6641530511643681980440) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035271) (lf 1130517865612050452) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639757) (lf 1062930883167911956) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5570207763) (lf 711652308504789016) (lf 5570207763) (lf 5570207763)) (node (lf 101716973625493) (lf 9297933718055750565916) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027423944) (lf 1130533259848810532) (lf 14027423944) (lf 14027423944)) (node (lf 135805122822326) (lf 1071984262045827104) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1253401) (lf 1135014320561684532) (lf 1253401) (lf 1253401)) (node (lf 105565532897460) (lf 112157702848552) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056395) (lf 140754334302278) (lf 2056395) (lf 2056395)) (node (lf 3178773) (lf 8560226106682844512324) (lf 3178773) (lf 3178773))) (node (node (lf 10625756967207516209176) (lf 12885426216) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819292335) (lf 1044920334828765192) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 8707610875103090622472) (lf 7852564549) (lf 7852564549)) (lf 3178821))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 917544) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568160) (lf 1130534357481406472) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241477) (lf 8560117987306438590472) (lf 15638241477) (lf 15638241477))) (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (node (lf 12684992653) (lf 702645112269930520) (lf 12684992653) (lf 12684992653)) (node (lf 14027399365) (lf 1130534358286712852) (lf 14027399365) (lf 14027399365)) (node (lf 1135037413930598604) (lf 1153030366190682132) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7748434236364146507923) (lf 864774695835664408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 810733702350274588) (lf 134702859460757) (lf 134702859460757)) (node (lf 12470512451469747699730) (lf 140748495478820) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7852597305) (lf 140753461166112) (lf 7852597305) (lf 7852597305))) (node (node (lf 31337759301641) (lf 1135014320695902262) (lf 31337759301641) (lf 31337759301641)) (node (lf 516157) (lf 7527055302971760164908) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 1130534362313244752) (lf 8389402717) (lf 8389402717)) (node (lf 3211543) (lf 8707908145663846449220) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 112161863598126) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 891797947766325260) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 1153035862943596552) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 10940022812) (lf 9597722763) (lf 9597722763)) (node (lf 11745452199) (lf 963853888912687128) (lf 11745452199) (lf 11745452199)) (node (lf 59928820162629) (lf 1044920335768289302) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040935598) (lf 8781695096670051434518) (lf 16040935598) (lf 16040935598))) (node (node (lf 86321931657349) (lf 963856087936163868) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 900806791724859422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1130538757541249062) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345131196) (lf 8560172045895129923620) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416393353) (lf 85772107743256) (lf 12416393353) (lf 12416393353)) (node (lf 2056383) (lf 9298059828740921819182) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 1130537662727225452) (lf 15101321375) (lf 15101321375)) (node (lf 3277089) (lf 1153056757825585222) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 117659958689846) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839069255) (lf 747682759824424974) (lf 5839069255) (lf 5839069255)) (node (lf 62129453998121) (lf 8560181039900245147660) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112710479093899) (lf 12215148598) (lf 112710479093899) (lf 112710479093899)) (node (lf 1573038) (lf 819738702581776408) (lf 1573038) (lf 1573038)) (node (lf 130306155323533) (lf 138001997414432) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224480056519836713138) (lf 1107976775717404704) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47830433718279) (lf 1008913529518686238) (lf 47830433718279) (lf 47830433718279)) (node (lf 9076653869361651925142) (lf 819742001116659742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1130537659237564472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 7674674288259443916838) (lf 3162371) (lf 3162371))) (node (node (lf 103914386137229) (lf 94568469331996) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094009373) (lf 9298077857433082495048) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 8707529810309797806088) (lf 843877) (lf 843877)) (node (lf 3506477) (lf 1153056760375722092) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 123158993305676) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 137998641659924) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772246187) (lf 1071934784021987342) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938911371) (lf 15033172035) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 7379409283991684235292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 1130494776941264932) (lf 1712209) (lf 1712209)) (node (lf 974935) (lf 1062958370958917664) (lf 974935) (lf 974935))) (node (node (lf 118209782145171) (lf 918841537910636588) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543157) (lf 918834384642424872) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 936857584546742342) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 1153049060304551992) (lf 3211529) (lf 3211529))) (node (node (lf 18144022470681) (lf 105563719991326) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592287) (lf 738675560167014408) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 140746615422984) (lf 1925283) (lf 1925283)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 1138821) (lf 1138821)) (node (lf 29140078338053) (lf 100067101294636) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575609) (lf 1130538755527983112) (lf 12953575609) (lf 12953575609)) (node (lf 15906676901) (lf 7305793433487435923464) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605869319544422404) (lf 3539325) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 6641539518842936737816) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490495625) (lf 140754333892628) (lf 13490495625) (lf 13490495625)) (node (lf 9298226494919463764140) (lf 1153049057888632852) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 29138736029701) (lf 963853888912908312) (lf 29138736029701) (lf 29138736029701)) (node (lf 9002857885867424759956) (lf 9297978754052024352796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 1130511269750145062) (lf 14430134419) (lf 14430134419)) (node (lf 206716105719864) (lf 7674593222366639472676) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 31338296188937) (lf 963880277192015939) (lf 31338296188937) (lf 31338296188937)) (node (lf 516139) (lf 7527172396562072010796) (lf 516139) (lf 516139)) (node (lf 8389369885) (lf 1062977065811017832) (lf 8389369885) (lf 8389369885)) (node (lf 3375389) (lf 9076861041537218084932) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 138550143057966) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 1044920335097200652) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 1153049057083326472) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 10603749406) (lf 13624270987) (lf 13624270987)) (node (lf 11745419407) (lf 6641602569237720039448) (lf 11745419407) (lf 11745419407)) (node (lf 100344237589254090412032012) (lf 1107970730551590934) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856946257) (lf 1153056754604359702) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268876933) (lf 85769423708188) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091751) (lf 6420241643651337650206) (lf 105015777091751) (lf 105015777091751)) (node (lf 1540278906820018198) (lf 1130511270958104632) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 25636552814) (lf 8707800041680603316260) (lf 25636552814) (lf 25636552814))) (node (node (lf 253979) (lf 95667712540696) (lf 253979) (lf 253979)) (node (lf 1400987) (lf 9297978767246163886132) (lf 1400987) (lf 1400987)) (node (lf 1585320401323032608) (lf 140754334613612) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3260709) (lf 1153049061915164752) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074183301) (lf 3195235) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 109964048269376) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575462789314) (lf 1130517865209397262) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638249700) (lf 9076734909961325903884) (lf 15638249700) (lf 15638249700))) (node (node (lf 774704907278172292) (lf 13087801408) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282405043) (lf 9298023787849274884120) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 138004279394336) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389566517) (lf 936849882931986464) (lf 8389566517) (lf 8389566517))) (node (node (lf 47832447049751) (lf 1134993975838007326) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 864777997390446622) (lf 1515577) (lf 1515577)) (node (lf 15101255881) (lf 1130512371275055172) (lf 15101255881) (lf 15101255881)) (node (lf 3260675) (lf 1153022670817132582) (lf 3260675) (lf 3260675))) (node (node (lf 990895282651873420) (lf 105563585773596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559213) (lf 9298167931624653324364) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 8559964864919107715080) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506479))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 14362214486) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101532526851584983048) (lf 1130494775867523092) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 68726792478765) (lf 1153030365788028942) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95667109314694) (lf 917571) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025331) (lf 810733698323644444) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965257) (lf 891802896575283236) (lf 7583965257) (lf 7583965257)) (node (lf 7986896951) (lf 140750776483872) (lf 7986896951) (lf 7986896951))) (node (node (lf 118209782145159) (lf 864790088998453300) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543145) (lf 918844280247222312) (lf 4362543145) (lf 4362543145)) (node (lf 1827027) (lf 1062958374113345606) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 1153055657374416952) (lf 3326217) (lf 3326217))) (node (node (lf 53328528793625) (lf 123155906297886) (lf 53328528793625) (lf 53328528793625)) (node (lf 516151) (lf 1130504670667014152) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 8560027915313891016712) (lf 1876069) (lf 1876069)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 1138823) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 117659287601196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17248559293) (lf 1130484879725854732) (lf 17248559293) (lf 17248559293)) (node (lf 1892455) (lf 1153029265873731592) (lf 1892455) (lf 1892455))) (node (node (lf 900803497552822404) (lf 3441023) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026049810447) (lf 8264852997332330070040) (lf 61026049810447) (lf 61026049810447)) (node (lf 15638012041) (lf 747682760361295894) (lf 15638012041) (lf 15638012041)) (node (lf 7584210991) (lf 1153055654958497812) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836929063844724740) (lf 83570400452632) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1499191) (lf 9298023790048298139676) (lf 1499191) (lf 1499191)) (node (lf 1810629) (lf 1130517866820010022) (lf 1810629) (lf 1810629)) (node (lf 2056427) (lf 7674674287159932289060) (lf 2056427) (lf 2056427))) (node (node (lf 101715094462613) (lf 963882483530252364) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564861) (lf 7084360467899201519662) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 1099005862830047336) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 9076734941847163109446) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3539287) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298439) (lf 112162266251316) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681079912863791333380) (lf 1130534357749841932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 1153056753664835592) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932939) (lf 11543085091) (lf 42333143932939) (lf 42333143932939)) (node (lf 96218744414351) (lf 7084333434206809341976) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082829) (lf 137999715434528) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657386792662171728) (lf 1044925280483049504) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12147990677) (lf 810737553727979550) (lf 12147990677) (lf 12147990677)) (node (lf 135802102669479) (lf 9297933719155262193694) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134423) (lf 1130517868027969592) (lf 14430134423) (lf 14430134423)) (node (lf 210014640652350) (lf 1153035864822644772) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1269899) (lf 109961363914776) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 7527136373262611120182) (lf 1548349) (lf 1548349)) (node (lf 15101321425) (lf 140754334629998) (lf 15101321425) (lf 15101321425)) (node (lf 3211559) (lf 9003083079038570184784) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 12885819456) (lf 1400875) (lf 1400875)) (node (lf 1035945575395639430) (lf 1130533258372415502) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638233288) (lf 9076861010750892507148) (lf 15638233288) (lf 15638233288))) (node (node (lf 7527046286980775231620) (lf 13690830883) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8929043885775664726162) (lf 9298077831044803428376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898083468) (lf 138004682096672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980549861) (lf 140749836845088) (lf 16980549861) (lf 16980549861))) (node (node (lf 87421443301523) (lf 109964249595944) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655861) (lf 9298059819944828796958) (lf 3825655861) (lf 3825655861)) (node (lf 1843353) (lf 1130531062973005892) (lf 1843353) (lf 1843353)) (node (lf 3350935) (lf 9076861025044543668262) (lf 3350935) (lf 3350935))) (node (node (lf 10551816850933027127318) (lf 123155772080156) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12685058205) (lf 698136016694919176) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 828737101985218568) (lf 1876163) (lf 1876163)) (lf 3424565))) (node (node (node (lf 11208351879) (lf 3408249) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865973856059404) (lf 16912449648) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595147973) (lf 891797948303196180) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792233005) (lf 1153003977911222292) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1204243) (lf 16912449603) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 1008892084880736284) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192777) (lf 1044925283906158628) (lf 62128917192777) (lf 62128917192777)) (node (lf 135805928259766) (lf 1107999865461932064) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 7896026202252887867526) (lf 963877534721294388) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 1135017065582231592) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728715) (lf 1130537660177088582) (lf 1728715) (lf 1728715)) (node (lf 3260685) (lf 8707755023276515573828) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293661) (lf 11677319208) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575607) (lf 1130512367248523272) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 6789149491433807593480) (lf 7047258149) (lf 7047258149)) (lf 3506497)))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 1204363) (lf 1204363)) (node (lf 1026919682631049378) (lf 98967723868206) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 565315) (lf 828747552983023628) (lf 565315) (lf 565315)) (node (lf 7986864231) (lf 1153030365385375752) (lf 7986864231) (lf 7986864231))) (node (node (lf 109961364447364) (lf 112163272884259) (lf 109961364447364) (lf 109961364447364)) (node (lf 11142328850567594852390) (lf 810731499300388888) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15772262603) (lf 1130511268676403222) (lf 15772262603) (lf 15772262603)) (node (lf 909359) (lf 1107967979624333334) (lf 909359) (lf 909359))) (node (node (lf 10268876947) (lf 878300893853155356) (lf 10268876947) (lf 10268876947)) (node (lf 65424767508503) (lf 963856089681149980) (lf 65424767508503) (lf 65424767508503)) (node (lf 1613973) (lf 1130533259983028262) (lf 1613973) (lf 1613973)) (node (lf 1711436585126035516) (lf 9076626836764408348708) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 12416393367) (lf 1008923977362178134) (lf 12416393367) (lf 12416393367)) (node (lf 2056381) (lf 819750797209681966) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 140754334580840) (lf 16980353229) (lf 16980353229)) (node (lf 3473695) (lf 1153049061244076102) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 138550545711156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 698140415144149006) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 1062926485121400844) (lf 1908841) (lf 1908841))) (node (node (lf 9887797112474035109892) (lf 13087653934) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12953444525) (lf 9297942723055982067736) (lf 12953444525) (lf 12953444525)) (node (lf 121510062301381) (lf 138001057775648) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986913395) (lf 891803990382395424) (lf 7986913395) (lf 7986913395))) (node (node (lf 17044108140563) (lf 864777994370547742) (lf 17044108140563) (lf 17044108140563)) (node (lf 105015642742935) (lf 7527055295275178770462) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577650887) (lf 1130533261190987832) (lf 16577650887) (lf 16577650887)) (node (lf 141304157438144) (lf 9076861023945032040484) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 33537050976269) (lf 10201464856) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389140541) (lf 9298059833138968330294) (lf 8389140541) (lf 8389140541)) (node (lf 17248821469) (lf 140753998405750) (lf 17248821469) (lf 17248821469)) (node (lf 3375405) (lf 9076861061328427384936) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764803079) (lf 3342697) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 123158724870216) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 1130538755930636302) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 828740400520101902) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080497675) (lf 14362001475) (lf 2080497675) (lf 2080497675)) (node (lf 64325255864357) (lf 711654505716105244) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449665551) (lf 138005219033120) (lf 7449665551) (lf 7449665551)) (node (lf 2023543) (lf 1107993268392067104) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834823) (lf 117653516083240) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655849) (lf 864790088797028392) (lf 3825655849) (lf 3825655849)) (node (lf 761939) (lf 1130537660042870852) (lf 761939) (lf 761939)) (node (lf 3514795) (lf 1153030368606601272) (lf 3514795) (lf 3514795))) (node (node (lf 999886538786652302) (lf 94568603549726) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980091037) (lf 698140414741495816) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 1044909887320227848) (lf 1892547) (lf 1892547)) (lf 3424567))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125925) (lf 6715317487938654404632) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 1044920335634071572) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127639725) (lf 1107966880112705556) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10134659219) (lf 878288798956634136) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 7084333436405832597532) (lf 134702591025317) (lf 134702591025317)) (node (lf 15034097868) (lf 1071946881670430756) (lf 15034097868) (lf 15034097868)) (node (lf 1112522164304265398) (lf 1108013059601661984) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 18143619768341) (lf 864791188510081078) (lf 18143619768341) (lf 18143619768341)) (node (lf 864792845495992472) (lf 1135019264605519912) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1663131) (lf 1044949473161969744) (lf 1663131) (lf 1663131)) (node (lf 3195157) (lf 8707800059272789360708) (lf 3195157) (lf 3195157))) (node (node (lf 303139) (lf 13422362664) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 1130531058946473992) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 1153012773199069192) (lf 7852564517) (lf 7852564517)) (lf 3195205))))) (node (node (node (node (node (lf 286739) (lf 3162439) (lf 286739) (lf 286739)) (node (lf 1466531) (lf 16912449576) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702560) (lf 1098963530357309448) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15638241445) (lf 8707691939896383438856) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740061028098481635332) (lf 3441021) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15906349229) (lf 9297861658262689251352) (lf 15906349229) (lf 15906349229)) (node (lf 128107132035269) (lf 1130537656821645332) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135037413930598572) (lf 8560226080294565445652) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1220629) (lf 900827138058944536) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 9297969746852769595420) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761491) (lf 140754334023716) (lf 1761491) (lf 1761491)) (node (lf 206716105818216) (lf 1108019656671526944) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 18143619751945) (lf 1008911876090257472) (lf 18143619751945) (lf 18143619751945)) (node (lf 499763) (lf 9297942734051098345516) (lf 499763) (lf 499763)) (node (lf 6510321693) (lf 1130537660848177232) (lf 6510321693) (lf 6510321693)) (node (lf 3277079) (lf 8781695121958818873412) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 117659421818926) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 1130512367516958732) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 8707908112678497615880) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 10469531676) (lf 11476770955) (lf 11476770955)) (node (lf 11745452175) (lf 1008889885857480728) (lf 11745452175) (lf 11745452175)) (node (lf 44535388872717) (lf 1130531059885998102) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040902830) (lf 1153049058022850582) (lf 16040902830) (lf 16040902830))) (node (node (lf 99516339658901) (lf 963877533110681628) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957927) (lf 918821190502776862) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003847) (lf 140748629696550) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445872513900345000124) (lf 7674737337554715590692) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 828746454143238280) (lf 86871619387416) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466539) (lf 9298077843139431333934) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 1108015258624950299) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 8707908152260916215888) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 123157516910646) (lf 31338833174537) (lf 31338833174537)) (node (lf 5839052807) (lf 828747553117241358) (lf 5839052807) (lf 5839052807)) (node (lf 7047028777) (lf 1153030365653811212) (lf 7047028777) (lf 7047028777))) (node (node (lf 95118293049477) (lf 12885426211) (lf 95118293049477) (lf 95118293049477)) (node (lf 1573036) (lf 7527136356769936703512) (lf 1573036) (lf 1573036)) (node (lf 121509793800333) (lf 114359611818016) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007157) (lf 140748628738080) (lf 2007157) (lf 2007157))) (node (node (lf 47832447000599) (lf 89620801781790) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 7379562407478526738462) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843415) (lf 1130538758749208632) (lf 1843415) (lf 1843415)) (node (lf 3187075) (lf 8560118003799113007142) (lf 3187075) (lf 3187075))) (node (node (lf 846763051944411276) (lf 95667980976156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8389107757) (lf 963880278936961096) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 9076464691784659927048) (lf 843843) (lf 843843)) (node (lf 3359023) (lf 1153056760509939822) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764917767) (lf 3375473) (lf 4764917767) (lf 4764917767)) (node (lf 24741897609229) (lf 13691125836) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 738675560972320788) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 1107963581577822222) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911367) (lf 15033983072) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593222676) (lf 8264852999531353325596) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223437) (lf 828752501791981604) (lf 6510223437) (lf 6510223437)) (node (lf 974903) (lf 1071965570347876384) (lf 974903) (lf 974903))) (node (node (lf 100615985488007) (lf 107213927350316) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339638497305) (lf 963870381587218472) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810635) (lf 1130517868967493702) (lf 1810635) (lf 1810635)) (node (lf 3227913) (lf 9076861034940148318264) (lf 3227913) (lf 3227913))) (node (node (lf 35736342749213) (lf 109961766567966) (lf 35736342749213) (lf 35736342749213)) (node (lf 532543) (lf 747682759421771784) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 6125057697579801018376) (lf 1990851) (lf 1990851)) (lf 3440955)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 105564659515436) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744825) (lf 140747891343368) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547845) (lf 7674728314962298044424) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205152083657170950) (lf 3359103) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8707709974640019669132) (lf 7084261376612771282968) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638077641) (lf 85222217744406) (lf 15638077641) (lf 15638077641)) (node (lf 1135037413527748780) (lf 9076861015148939018260) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 29139004465157) (lf 1008889885857701912) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002839869819446395028) (lf 7379562406379015110684) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728709) (lf 891803996086911014) (lf 1728709) (lf 1728709)) (node (lf 206715971502136) (lf 8560036937906308562980) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 10330428900450345598996) (lf 963880284506996808) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516123) (lf 8265060173910305767468) (lf 516123) (lf 516123)) (node (lf 1843421) (lf 1130533264412213352) (lf 1843421) (lf 1843421)) (node (lf 3391773) (lf 8560226107782356140102) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 100067638165556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55530505150469) (lf 1130531059214909452) (lf 55530505150469) (lf 55530505150469)) (node (lf 15638257831) (lf 9076861008551869251592) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 13087522846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040452263) (lf 6715389545532692463640) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939109294114947084) (lf 1130538756467507222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856913489) (lf 747687700647411744) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12147957909) (lf 107212853608476) (lf 12147957909) (lf 12147957909)) (node (lf 105015777091735) (lf 7084324430306089467934) (lf 105015777091735) (lf 105015777091735)) (node (lf 1540295949585891350) (lf 891813891691561016) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 210014640652350) (lf 8781587017975575740452) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1286299) (lf 98966247473176) (lf 1286299) (lf 1286299)) (node (lf 2056363) (lf 7896107282434980642868) (lf 2056363) (lf 2056363)) (node (lf 193520556802080) (lf 1130537662861443182) (lf 193520556802080) (lf 193520556802080)) (node (lf 3309861) (lf 9003074071839315427408) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3260771) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999397) (lf 112163071557696) (lf 57728185999397) (lf 57728185999397)) (node (lf 963880284776317062) (lf 1044920335231418382) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108541542600) (lf 1153035863212032012) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918820095354028164) (lf 13423108168) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12148170899) (lf 7896107267041817853976) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 129752774836256) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13724936101522781798452) (lf 1044936275599491104) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 84022336846697872777953286) (lf 1135014319085289502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953558581) (lf 9298023791147809767454) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101255833) (lf 936856485035114564) (lf 15101255833) (lf 15101255833)) (node (lf 3293443) (lf 9076734924254977064998) (lf 3293443) (lf 3293443))) (node (node (lf 8117414155484147122316) (lf 109961632350236) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 1135030259722092640) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 1153003977105915912) (lf 1892581) (lf 1892581)) (lf 3522863))) (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (node (lf 11068316684945203691532) (lf 138552827412566) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12101532530700077006856) (lf 828747553519894548) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 68727060930637) (lf 8781587005880947834894) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95668115988618) (lf 1597552) (lf 95668115988618) (lf 95668115988618)) (node (lf 99517816152213) (lf 900805692213231644) (lf 99517816152213) (lf 99517816152213)) (node (lf 7584096337) (lf 1130512369127571492) (lf 7584096337) (lf 7584096337)) (node (lf 7986667575) (lf 1044949469739221024) (lf 7986667575) (lf 7986667575))) (node (node (lf 6715326495144419672198) (lf 900827139937992756) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362543129) (lf 963880277192015912) (lf 4362543129) (lf 4362543129)) (node (lf 1827019) (lf 1130533262130511942) (lf 1827019) (lf 1827019)) (node (lf 3178765) (lf 1153056756886061112) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293663) (lf 10604118046) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228243487) (lf 882790748243132424) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 8707601867903835865096) (lf 7315726437) (lf 7315726437)) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3490121) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 123156845821996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17248559289) (lf 85221546655756) (lf 17248559289) (lf 17248559289)) (node (lf 7449944167) (lf 7674737322161552801800) (lf 7449944167) (lf 7449944167))) (node (node (lf 109960357789828) (lf 3473791) (lf 109960357789828) (lf 109960357789828)) (node (lf 34637770711055) (lf 711652311524687896) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560226109437932765320) (lf 1130494776001740822) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584210991) (lf 891795194289324054) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836931263069331460) (lf 1134996726496591896) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339772796967) (lf 900805694897848348) (lf 31339772796967) (lf 31339772796967)) (node (lf 2007261) (lf 1044926383417786406) (lf 2007261) (lf 2007261)) (node (lf 2072701) (lf 8560118002699601379364) (lf 2072701) (lf 2072701))) (node (node (lf 10268893333) (lf 1008918479804039244) (lf 10268893333) (lf 10268893333)) (node (lf 1548467) (lf 7379508373079091216430) (lf 1548467) (lf 1548467)) (node (lf 1810637) (lf 1130537662458789992) (lf 1810637) (lf 1810637)) (node (lf 3359007) (lf 1153035867104346182) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 117659824472116) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11953940559313576148996) (lf 1130537656284774412) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781959) (lf 8559928838321111941132) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957888517) (lf 11544059948) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403384971431) (lf 7527055291976643887128) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871749) (lf 91269867290656) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657386792662138960) (lf 1107975676205760544) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12147925125) (lf 810734798842003486) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669463) (lf 6715398556030482104350) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038151) (lf 1044936279022436408) (lf 14967038151) (lf 14967038151)) (node (lf 141304224555201) (lf 8707908128071660404772) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1286173) (lf 112160387203096) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 9298023804341949300790) (lf 4362575925) (lf 4362575925)) (node (lf 17248821471) (lf 1130538762775740532) (lf 17248821471) (lf 17248821471)) (node (lf 3260711) (lf 9076870055333542608976) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 3154485291) (lf 138551351017536) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 1071941932995690510) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 1153052355886694412) (lf 1925227) (lf 1925227))) (node (node (lf 918828892453707908) (lf 13691543628) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1482805) (lf 963853890657894424) (lf 1482805) (lf 1482805)) (node (lf 7449747527) (lf 134150821412896) (lf 7449747527) (lf 7449747527)) (node (lf 139104664461493) (lf 891820483057057824) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 87421443301511) (lf 112155286634531) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558569) (lf 900814488306286632) (lf 35737953558569) (lf 35737953558569)) (node (lf 1646745) (lf 1062957274601717828) (lf 1646745) (lf 1646745)) (node (lf 3416479) (lf 1153052357631524902) (lf 3416479) (lf 3416479))) (node (node (lf 10551816850933027127310) (lf 10469900316) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 16980091061) (lf 1130481580922486792) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 882780298318970888) (lf 1876131) (lf 1876131)) (lf 3473717))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856010252) (lf 5829873772398985314328) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 110514274869385) (lf 1130512368053829652) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016824881924623630630988) (lf 891794094777696276) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1543675923) (lf 16913031292) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 85769423487004) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473473078755400) (lf 1130531060825522212) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 135805928128694) (lf 140751447654432) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 7896026205551489900678) (lf 98966986162228) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719513) (lf 963882476215304232) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056403) (lf 1130538759688732742) (lf 2056403) (lf 2056403)) (node (lf 3293453) (lf 9076689904751377694788) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293657) (lf 12080021544) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575599) (lf 936833943771676680) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 7674593206973476683784) (lf 7852630117) (lf 7852630117)) (lf 3522881)))) (node (node (node (node (lf 1335435) (lf 3457359) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 100067235512366) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 581699) (lf 1130504670935449612) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 8560226073697495678984) (lf 7449927751) (lf 7449927751))) (node (node (lf 1138699) (lf 10939990040) (lf 1138699) (lf 1138699)) (node (lf 11142328842320922066958) (lf 819738698689347608) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 13758980235) (lf 891797948437413910) (lf 13758980235) (lf 13758980235)) (node (lf 16040935654) (lf 7674584207470803320854) (lf 16040935654) (lf 16040935654))) (node (node (lf 99516339626131) (lf 864776894858919964) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 1134992876326748188) (lf 65424633159703) (lf 65424633159703)) (node (lf 2007189) (lf 1071947981182058534) (lf 2007189) (lf 2007189)) (node (lf 141304224719085) (lf 1153022670682914852) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101715094446217) (lf 1135024764781297750) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564851) (lf 7527136368864564609070) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 1071986464089030764) (lf 14832738461) (lf 14832738461)) (node (lf 3490079) (lf 9076861042636729712710) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 105565330604086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758931077) (lf 85221680873486) (lf 13758931077) (lf 13758931077)) (node (lf 7584161893) (lf 1107962482066194444) (lf 7584161893) (lf 7584161893))) (node (node (lf 9887797121270128132100) (lf 12080930868) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12886327468) (lf 7084360455804573614104) (lf 12886327468) (lf 12886327468)) (node (lf 130306155323589) (lf 107762541953056) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577896691) (lf 936839987327189024) (lf 16577896691) (lf 16577896691))) (node (node (lf 17044108140551) (lf 900827138461597726) (lf 17044108140551) (lf 17044108140551)) (node (lf 135801968320663) (lf 9297942726354516951070) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430036119) (lf 1071957873766367259) (lf 14430036119) (lf 14430036119)) (node (lf 141304157438144) (lf 1153052357497307172) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 85837127663781805736280084) (lf 138548666662936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094074925) (lf 963870383332311094) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474257) (lf 140754334695542) (lf 141302345474257) (lf 141302345474257)) (node (lf 3391789) (lf 9076870070726705397868) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1543626759) (lf 3178861) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 13422690376) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 140754333843470) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726059) (lf 891790796242812942) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154239499) (lf 14362894422) (lf 3154239499) (lf 3154239499)) (node (lf 64325255864341) (lf 6346391615862070296604) (lf 64325255864341) (lf 64325255864341)) (node (lf 1504262754050588742) (lf 17181138976) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 974963) (lf 140750642249760) (lf 974963) (lf 974963))) (node (node (lf 118209782161559) (lf 10939662376) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655833) (lf 900818886352863272) (lf 3825655833) (lf 3825655833)) (node (lf 761931) (lf 1130538759554515012) (lf 761931) (lf 761931)) (node (lf 3547567) (lf 8707800052675719594040) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552459926) (lf 95668115193886) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564735) (lf 1130485978969063432) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 1062924286098145288) (lf 1892515) (lf 1892515)) (lf 3506487))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12684992677) (lf 7084252369413516525592) (lf 12684992677) (lf 12684992677)) (node (lf 15638012103) (lf 1130531059751780372) (lf 15638012103) (lf 15638012103)) (node (lf 130307900154029) (lf 7674584206371291693076) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 783709901133471768) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 7527055294175667142684) (lf 134702591025301) (lf 134702591025301)) (node (lf 15034097864) (lf 1130534359360454692) (lf 15034097864) (lf 15034097864)) (node (lf 7986913385) (lf 1108015258624950304) (lf 7986913385) (lf 7986913385))) (node (node (lf 13745439023113) (lf 963870386754863158) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717040857240) (lf 1008923970718318632) (lf 101717040857240) (lf 101717040857240)) (node (lf 9224371956932425629850) (lf 1130531063778312272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277077) (lf 8781587035567761784900) (lf 3277077) (lf 3277077))) (node (node (lf 319523) (lf 13690830888) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 1062934733338279944) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 7231952413996934955016) (lf 6778560549) (lf 6778560549)) (lf 3227973))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 95669054717996) (lf 1351717) (lf 1351717)) (node (lf 1441187619047669792) (lf 1130537656016338952) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16443613413) (lf 9076626821371245559816) (lf 16443613413) (lf 16443613413))) (node (node (lf 9740205143286557491204) (lf 3473789) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15906218125) (lf 6346391613663047041048) (lf 15906218125) (lf 15906218125)) (node (lf 114912455598217) (lf 1130538756333289492) (lf 114912455598217) (lf 114912455598217)) (node (lf 1067481769849749676) (lf 9076734914359372414996) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 15944596496403) (lf 918841536568459288) (lf 15944596496403) (lf 15944596496403)) (node (lf 6936804533563976614036) (lf 7084369465202851627036) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728659) (lf 828753601303609382) (lf 1728659) (lf 1728659)) (node (lf 1693418338862825528) (lf 140753998102560) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 31338296188949) (lf 918844280247222307) (lf 31338296188949) (lf 31338296188949)) (node (lf 499755) (lf 7527082324569524437036) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 1130538760359821392) (lf 8389369933) (lf 8389369933)) (node (lf 3375385) (lf 9076843027138708570180) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3342675) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 123156980039726) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 936833944040112140) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 9003056017858387312648) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 13087506460) (lf 13624254603) (lf 13624254603)) (node (lf 16040452267) (lf 83570400231448) (lf 16040452267) (lf 16040452267)) (node (lf 59928820162573) (lf 1062934734277804054) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877742) (lf 9076861016248450646038) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10537345173) (lf 1008913529384468508) (lf 10537345173) (lf 10537345173)) (node (lf 101717107957911) (lf 86868935114782) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426780905495) (lf 140754334040102) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513899808129212) (lf 8560181053094384680996) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269787) (lf 10200875032) (lf 1269787) (lf 1269787)) (node (lf 1466523) (lf 1008901981559586862) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 1108015261108060268) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 8781695128555888640080) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999399) (lf 12214730806) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821732469624815622) (lf 1130511268139532302) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 8560226075896518934540) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112710479093893) (lf 12886237248) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 8265006119719660945432) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 138002668584992) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389566579) (lf 882806686598234144) (lf 8389566579) (lf 8389566579))) (node (node (lf 30238650327059) (lf 86868935335966) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651826838) (lf 7527136360068471586846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761481) (lf 140754334187576) (lf 1761481) (lf 1761481)) (node (lf 3195139) (lf 8707691956389057855526) (lf 3195139) (lf 3195139))) (node (node (lf 990878240020267148) (lf 98966515908636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389107741) (lf 9298122893429356281928) (lf 8389107741) (lf 8389107741)) (node (lf 843811) (lf 1153002877594271752) (lf 843811) (lf 843811)) (lf 3408175))) (node (node (node (lf 4765048839) (lf 3408241) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964941) (lf 138552156323916) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259970569) (lf 1130493676355878932) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930667) (lf 7674584203072756809742) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 783713206178758790) (lf 917539) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740197) (lf 711654510547943452) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965261) (lf 1130504672546062372) (lf 7583965261) (lf 7583965261)) (node (lf 7986798679) (lf 1098987168514752544) (lf 7986798679) (lf 7986798679))) (node (node (lf 118208171532423) (lf 1135014320024813612) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825639465) (lf 100063074762792) (lf 3825639465) (lf 3825639465)) (node (lf 2056413) (lf 1044943975603830854) (lf 2056413) (lf 2056413)) (node (lf 3260681) (lf 1153051259327840312) (lf 3260681) (lf 3260681))) (node (node (lf 53328528793629) (lf 112160789856286) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228309039) (lf 1130494775062216712) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 6789140484234552836104) (lf 1990819) (lf 1990819)) (lf 3473723)))) (node (node (node (node (lf 1335429) (lf 3375433) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 109962706092076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17248559295) (lf 140754333794312) (lf 17248559295) (lf 17248559295)) (node (lf 16443547813) (lf 8560172030501967134728) (lf 16443547813) (lf 16443547813))) (node (node (lf 9740205152083657170948) (lf 3383707) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1433647) (lf 7379409281792660979736) (lf 1433647) (lf 1433647)) (node (lf 14027399305) (lf 137998775877654) (lf 14027399305) (lf 14027399305)) (node (lf 1957999) (lf 1153051256911921172) (lf 1957999) (lf 1957999))) (node (node (lf 83417800140907063963435012) (lf 1008913529116033048) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 7896071240443822080028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2007251) (lf 1130512369261789222) (lf 2007251) (lf 2007251)) (node (lf 2072827) (lf 8707610890496253411364) (lf 2072827) (lf 2072827))) (node (node (lf 10330428900450345582600) (lf 1008916280780783688) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 417835) (lf 1008900882047959084) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 1071984265065775208) (lf 15101305037) (lf 15101305037)) (node (lf 3440925) (lf 8707800060372300988486) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3473751) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360903) (lf 105565196386356) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940561512800755778) (lf 1062934733606715404) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16577847527) (lf 1153051256106614792) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 1335336) (lf 1155085) (lf 1155085)) (node (lf 12819226767) (lf 774702706307989528) (lf 12819226767) (lf 12819226767)) (node (lf 114912724082885) (lf 140754333909014) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722695761) (lf 828752495148040224) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516339626117) (lf 1135014318951071772) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505339063) (lf 7379472335485979164702) (lf 135802505339063) (lf 135802505339063)) (node (lf 1540295949585793046) (lf 1130512370469748792) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 25636552766) (lf 9002947946860493013028) (lf 25636552766) (lf 25636552766))) (node (node (lf 1302683) (lf 100065759117336) (lf 1302683) (lf 1302683)) (node (lf 2056347) (lf 9298059832039456702516) (lf 2056347) (lf 2056347)) (node (lf 1585320401323032608) (lf 1108016358136594459) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326245) (lf 9076861048134287851600) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 117660629778496) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035937878814244998) (lf 1130531059349127182) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108541542600) (lf 8707908114877520871436) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918828891447050372) (lf 13422362691) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308936883) (lf 9298059816646293913624) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 138004547862560) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980549875) (lf 1062950674377408544) (lf 16980549875) (lf 16980549875))) (node (node (lf 84023517438318590189256710) (lf 107213926793256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772813353) (lf 7896107270340352737310) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430052505) (lf 1130517868833275972) (lf 14430052505) (lf 14430052505)) (node (lf 3318163) (lf 8707908129171172032550) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 112160655638556) (lf 1302559) (lf 1302559)) (node (lf 16980123837) (lf 698134917183275016) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 738665108095631368) (lf 1925349) (lf 1925349)) (lf 3375413))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865973856059428) (lf 15033303136) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455614661) (lf 1130504671472320532) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930605) (lf 9076861011850404134926) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95668115988614) (lf 16912449571) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702322573477) (lf 918820090991149084) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843418185) (lf 936838892849070116) (lf 62127843418185) (lf 62127843418185)) (node (lf 135805189939383) (lf 1071971067906097184) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7895918115861830975622) (lf 963869287243235380) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 1008916274136809512) (lf 3825541145) (lf 3825541145)) (node (lf 2056415) (lf 1071965573368102982) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 7674737355146901635140) (lf 3195149) (lf 3195149))) (node (node (lf 35736342732825) (lf 138549069316126) (lf 35736342732825) (lf 35736342732825)) (node (lf 516143) (lf 1130511267736879112) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 8781388844198808289288) (lf 7852597349) (lf 7852597349)) (lf 3408193)))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 11543642156) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 137998104789004) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 8560181037701221892104) (lf 7047274567) (lf 7047274567))) (node (node (lf 900803497552822404) (lf 3506559) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026049777679) (lf 9297870665461944008728) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 828747553654112278) (lf 1663051) (lf 1663051)) (node (lf 909419) (lf 936831191234117654) (lf 909419) (lf 909419))) (node (node (lf 86321931657363) (lf 711654507528044572) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 9298059818845317169180) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810581) (lf 1130531060959739942) (lf 1810581) (lf 1810581)) (node (lf 1711436585663037500) (lf 8707691955289546227748) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 101715094462601) (lf 112163273179212) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548459) (lf 7084369475098456277038) (lf 1548459) (lf 1548459)) (node (lf 2072797) (lf 1130538761970434152) (lf 2072797) (lf 2072797)) (node (lf 3408159) (lf 8707908146763358076998) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981531652258) (lf 123157382692916) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11953940561512599404548) (lf 140754333827084) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781927) (lf 891789696731185164) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217805837) (lf 13087637548) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384938639) (lf 7895990173451506008088) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 137999849668640) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792527921232) (lf 140748494503968) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 6641530511650192507012) (lf 878300893987373086) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 100617327796375) (lf 7084333437505344225310) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577716439) (lf 1130531062167699512) (lf 16577716439) (lf 16577716439)) (node (lf 17249042656) (lf 9076843009546522525732) (lf 17249042656) (lf 17249042656))) (node (node (lf 18143888187405) (lf 117657945423896) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362575917) (lf 7527172402059630149686) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490641) (lf 140753864188020) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309863) (lf 9076897076931306881104) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543577607) (lf 3228009) (lf 1543577607) (lf 1543577607)) (node (lf 11745468587) (lf 112163608428616) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 1130534357884059662) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 1153056753933271052) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 13691805772) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 1008889886931681304) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436399631) (lf 138005084799008) (lf 5436399631) (lf 5436399631)) (node (lf 16980549813) (lf 936856480001851424) (lf 16980549813) (lf 16980549813))) (node (node (lf 100615985504407) (lf 112163272884264) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558553) (lf 900815587817930792) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101141145) (lf 1130533261996294212) (lf 15101141145) (lf 15101141145)) (node (lf 3449251) (lf 1153056755678101542) (lf 3449251) (lf 3449251))) (node (node (lf 10551816850382935736334) (lf 138548935098396) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12684992669) (lf 698139315229851656) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 891787497707929608) (lf 1925351) (lf 1925351)) (lf 3359031))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 11611234469) (lf 6420169582758764707864) (lf 11611234469) (lf 11611234469)) (node (lf 14027399367) (lf 936833944576983060) (lf 14027399367) (lf 14027399367)) (node (lf 110016382146554406048989228) (lf 1044916484389994516) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3422724115) (lf 878287699444989976) (lf 3422724115) (lf 3422724115)) (node (lf 134702859493557) (lf 1134992876326158364) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085556937) (lf 1062939682415673380) (lf 123709085556937) (lf 123709085556937)) (node (lf 1112522164304265398) (lf 1062977062656868384) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026205551422750854) (lf 98963563241524) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703129) (lf 1008918473160097832) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 140750777180230) (lf 1728667) (lf 1728667)) (node (lf 3162383) (lf 1153030369411907652) (lf 3162383) (lf 3162383))) (node (node (lf 10625756967207516225560) (lf 12214255656) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575583) (lf 1130517864806744072) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 8560036922513145774088) (lf 7315693637) (lf 7315693637)) (lf 3547567)))) (node (node (node (node (lf 1597579) (lf 3490127) (lf 1597579) (lf 1597579)) (node (lf 1026919682161262724) (lf 105564793733166) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 614467) (lf 882790748511567884) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 8781587002582412951560) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 10201096216) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 864774695634141208) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1053954476615417994) (lf 1130512368188047382) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407344877742) (lf 8781587010278994346006) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10537312403) (lf 900827138327379996) (lf 10537312403) (lf 10537312403)) (node (lf 93694038668630720082395158) (lf 819741997224230942) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443285653) (lf 1130534359494672422) (lf 16443285653) (lf 16443285653)) (node (lf 141304224719069) (lf 7305793448880598712356) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10268876937) (lf 1135024762163740739) (lf 10268876937) (lf 10268876937)) (node (lf 1564843) (lf 9298023799943902789678) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 1130534364192292972) (lf 16980353181) (lf 16980353181)) (node (lf 3522847) (lf 9076870049835984470086) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174565) (lf 109963377180726) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 137998239006734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584161865) (lf 140746883858444) (lf 7584161865) (lf 7584161865))) (node (node (lf 9887797121271134789636) (lf 12080144436) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1425580) (lf 7379508360984463310872) (lf 1425580) (lf 1425580)) (node (lf 114912724033677) (lf 138001863180320) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662515) (lf 1044926379994693664) (lf 16443662515) (lf 16443662515))) (node (node (lf 30238650343447) (lf 963859941058854942) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 6715425577628246376478) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577650839) (lf 1071957876786708536) (lf 16577650839) (lf 16577650839)) (node (lf 17248813248) (lf 1153055656032239652) (lf 17248813248) (lf 17248813248))) (node (node (lf 85837127663781805736280076) (lf 86871887822876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094074909) (lf 9298077853035035983936) (lf 4094074909) (lf 4094074909)) (node (lf 17248821457) (lf 1152998479547695112) (lf 17248821457) (lf 17248821457)) (node (lf 3440941) (lf 9076897092324469669996) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (node (lf 15772016811) (lf 138551887888456) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 698140415546802196) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 936826793187606542) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154370575) (lf 15033172003) (lf 3154370575) (lf 3154370575)) (node (lf 64324987297813) (lf 6715326497336932417564) (lf 64324987297813) (lf 64324987297813)) (node (lf 1504246260973486094) (lf 17181925408) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7986896983) (lf 936857579513495584) (lf 7986896983) (lf 7986896983))) (node (node (lf 100615985488019) (lf 13087146024) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542185) (lf 864791188308672552) (lf 35737953542185) (lf 35737953542185)) (node (lf 680011) (lf 140750642962500) (lf 680011) (lf 680011)) (node (lf 3383707) (lf 1153035866164822072) (lf 3383707) (lf 3383707))) (node (node (lf 999903581552459918) (lf 98966650126366) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592311) (lf 85221278220296) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 1098953083653980168) (lf 1990891) (lf 1990891)) (lf 3522871))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 7526974227183351070744) (lf 11611185293) (lf 11611185293)) (node (lf 13490512009) (lf 1062934734143586324) (lf 13490512009) (lf 13490512009)) (node (lf 139104127590605) (lf 8707691946493453205524) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013723795) (lf 819738699561877528) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 6715425576528734748700) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 1130537657895387172) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986913337) (lf 140753326932000) (lf 7986913337) (lf 7986913337))) (node (node (lf 31337759301653) (lf 963877534855512118) (lf 31337759301653) (lf 31337759301653)) (node (lf 105565532897432) (lf 117655261069352) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810525) (lf 1062963871671484496) (lf 1810525) (lf 1810525)) (node (lf 3293461) (lf 9076734940747651481668) (lf 3293461) (lf 3293461))) (node (node (lf 1351843) (lf 14362001448) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 1130533257969762312) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 7305739390291907379208) (lf 15906709733) (lf 15906709733)) (lf 3260741))))))
set_option maxRecDepth 524288 in
private def p33444 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6bc080857c823f047c8a651558c6e08f28a9c0eb04b2028c14647e991320e443fb87e8a2a30c8c8a7c8930fb721dc3ed514d8b3210220e5c1ad0395452e1fa869ea293028c0665147836606b40665145814603a28a1c20304b200928a0c9a51346079c4dc511da23a0232206c40d0e7d44fe313869ca27b0c64115513b851e1a8289cc0170bd144de15691358c661a82899c423087e002c24f51318c621a72897c41d00ce111a896c2b10d4521b6431886ca2570b2c1d85129861e0e0286bc19921ad449e10086330bd144961159123a0121d82890c3990af9447e04487a78f4e21f43b147458e8a444288ec80510f61d8288dc9c103ce276288cc015003603a288bcd850dfa361a88ac46908ba2fca6efcddf0dfa3782642cd4305b23212889ca5313aa07944f646c18bd21c44360857ca22310740fe87b1100a08ac3748446a21f189c3254af389da2bca886c5510e812a962768aa491030f84200475591021d54885c83d0b5921d644287090eaf1d5c43a5109883610ca883c7a5220b21ec40251038ad215ec265510186322d82108c1fb042143fe0358092a1fb06dc4e050fb934a07944d850f9999231ec0c2817b17f201ac65150f798be2f6c0bd8bd698bf06140c08c5ea1eb189c32450f394ba191450150ed8c0e1c748768684a1e3106c2f88463086543be13c83b0a1db1ce415d86a2a1d70b642f98037042512ae36b872481ab12642c084aa81a3034400580d4a01f0fec80750dda1ba16b2874c1ab07d204fc0e950e783560fb406f81d4a18b0f8486250e58da61b3c2f450e38dc61caa870c3c50ce61c6a86fc5af21bb101486dc843108a1fca0eec1af03b943662c3866d1fd91c9e2cd8726813707fc020860f05f6087a04cc09b0012026286bc06b01311d2600387490e8d12ce05384b3019d43562d790af8e6242567ef883a8f1321dc3c4477f84020cc411d474f8be60842229c425215d03be84a8639084a03bc0b48452821f1eb4087874f0efd434e23c8650a1a314ec22850cf840218b411c50cd867a42da865c0a90566039a864c595099d431e1658340a18b0eec20250c381f605ca85ac4252169430621181ff009e009285fc87d0ef5315662b8c550af942f6308804f087d42ee41c8800a17321f43d350b78d7a1bda85ac53d08ee1132859c479216318ac85150af8a7a11dc22847af81fa0ec23a9c7530f5d02b60d980aca15b0aa415183b0a153109422650a3884a113a800c42521511e5685187948f371d643cd481da0022072855c6590d3942a631c844ea14f18dc11d47918b261e42852c3d70391428e447883aa14304c408f8024a13f046c0958024a13b177c36c41c98b32072284dc42508a5426684185aea12f109431c8452a10306b48405095840218e411e50938b1e13dc265477190de1dc283fc1ad20fd206e447881aa123044c847c7ff0efb218c3be485f90de217a846c70f0e4d422e43e87faa11318e411d508790be21bc3fe4829911e20a2842c78d10791d663ac881c8f7b220c3de50839fd620f2418c845106120b63ab882c8fbb20c442287dca0ef06b483b50818b3a41fe1e681caa0fb166c2684fd18b3a3f427edc5cb1fb61fe283bc59f20ed41ee3fd887d10a941e60d781b301d141de1ed81caa0eb1b2c1e08718a0e7196434250719fbe1cba837c88d0d6541b6317869c8ca71b9478046518ca21734329506b86ce082475750698bb2177c34e50678b9a173c34e50658eb62222831c62f0de5219e440866f0eaa219c35b50618d22415435a888d911a223c432475f8ebe2234398505fa05219bc44386b310d31d644345029878640a282ec72f20b73f7c43f50599122415e7f59034a0ab1a443955035877e40d2828c69120a1414e2008385064541463fa8730a09f0edc7ec504d86920e9415c504b818e072a824c203040a0ec2823c3e50d22410e8218402a08b0ee47ec50439faa1cc27ecc6911fb141063d8887b0ff11d163a2903f8ec2022281ec49d0af940ee38783d90d021ca281cc6410d6940de1218eb4a06b162c3658718a0670f7c809478d91061e32818d01f0801077e07281de820304040ee47d191061f42817c427085215f2466c8d1119a0092816c2c905c540ae3378272a053162c337871aa04f0b2c812c25707a20ec2811c1a90b1606f2810c3630d96100438b901f9fd61fba80ec36d06c62afa80dc3d3024a102280cc0df13c9405e3af88290a5940564d981ef1399404e1648322a023162c38c500f835e055c0ee500d8c021922805c7a5201321ec3d846a59faa101a351c6a30bae1a92076c0ed002603ba3fac89908021d763ae87f48f9b1d743e650078ebe223480150058d261b9439650038d221b9439548498e8a21242e5500190d622527ffc3fd05813ff63988ffb853e3fe644a87c990d61f227fbc6910e613fd634a87309fe70fd439c47c5911e1f127f8c0fb00493fbe0d781de9fdb1acc38d88671fd7220c4404fe980d203a27f3c1ab07c610140ea8fe58fda3f8e44787949fc3225c3cec8450f393f7e447888c9fbb15742704fdb90f621227ecc3e50e623f5e2028fd5911a223c3f64fd3871609ca7e8c1ad01921e461eb81ca8eb71d6c3c84fcf89da16ba7e6c3db0b3e07260d68127039110260d681c8880f10241c184069f9706a42c283b903e606f27e4c49b09913f1e1ab83df080d) (ReplayFast.packedGroup 6 0x189412281fd02f246d48bf808b051e0a5c3b587691e5a1fac41c90ef0c4e20343db8f310a7246c28c6c527063646328aecf2500a63c4c6f48e9d24263c2c0398e670c5a005c8ce80731cce18b411784db22b9467611b82ad23394856122808b22464842909c2450c4a4492908c3172371483e0cf803f012548361009088a417074473352099cfa3c4c797830d05ba2afa903c3350dc63cc2902ce7d02f63ac2040cf29010248046f452038b32071a900c4930ca14576796915d0c9547fe32785d10de147f643d8780a3f70c5c11544c78846012426350638a3614748318f20a3f30a941d851f785ea0ba41d8408f83fa023a8fac6570ced423e8478434a3e703d40a851f185aa0bd473e80f5022547be23e8650a3db18ac212847d230547ae15590cea34b176c2ee8024a3470a3c07550d1a346202a263c4c7087d131626284b70af91d16045802b1cf90a16212862908fa4342040cf2901021d148d28f0b048a3c4c142865109123c842fc8f2f221a3cca8ebc2a504f202a4130510d882a44328decf2f235f146479051a58bd64702877c0590632475c11550638bf23cba3a2d1d30e891afe35f83b08e8b170c792805b0e8a17ac32548018a3a39f23a2c62d0c523c2c79891b50e890a1679585f71e4217d48f340819e52418c04085ff050a0af6315864a850b02048d78f2523d2175c31686271e1609147898f31050a0af418e8e9d0336469215ed1bd10010a1632884891e4246d40fe8f310c42016c20e85ff19e233bc1898801057a0a3c1fc822d0f661ee443e87eb0ff62034219918b09423a743438327050a43ba15ec2bd1e651e8643e884b0b950af60bc8cf119de105415e8381050a09e416583b1065a1e82400d1b503fa3cb4798862100b62004043876910721edc34c822ca21b1c7488651e98bfe192a8d7c5ff22e318a43254fdb840208ea3bfc62b03ef11cc8b84081a3a63c9402d8f2b235e3c4c3bf8f0b03ee189c3148f2d0cae20040408fdaa37b05e48d24fdb9e56189c79686570c523cc431281fd083a3f6c403887d10961fec2e591bd0d76479e28c8f2e9fb7189c79686570c523cc431281fd083a111c8dd8f21086a1b7c7ed51bb89121942400cf310c4a07f402d841d236a021c3b1876b10fa1fac425880d23d107de79581f702f220048d2d1a506fd200679581f7236a1dfc785862503fa016c20e831323763cc432585cf0c0618047908f2f0d76479c4008839109e1edc2e5822d0cae44ec79651e98b961b7c22351e7883a10d28f2c2fd23c739f48e8c1851d6146ee19a87a1a32a3a720fbd1b50efe3c2c312805b083a021c3b1876b0ed21d843b2887d0fd620e443d886f10961fec3a3880d0f6e1e043d084470a4646ec8f086f71e62462c74e819b06fe05c48e883ff039e169c0fb8eb0a3c3174432551bb83fa0c4c116828f23763a7419a8f310c96173c30086a11e5e3cb435d86570b9546ee8dd80f5237e39f23bfc05b083a0804316877f04763a741998f312316201443d876100b646d48ca8086a35f3c9412291af1e15477e32c8f2ca27b07f402c808f8c4644f2046c08d0002023a8eec3330475476e20d91d9805e10d20c9c1932185475e3d8887b0ec246d404450639e52474c83151d584be0ec28e9c62b089f109423e844ea0c7418c79251cfa0ce192a831c05b1e5246d4044876910721edc83183132372473c78551d18ab212248de51cf9e5246be3168201047246bc8e6c2ab23973cb48e4c4db1ccd471e79791c58d7a1bc28e0c62d0c9546e60fe86250455418e02d91b501121dac3f5880d083a470474e918b1e62418c7858625237147063b0887b2381470e316877ea38346dc798862122223c2c100862d047546fe28d91bd886a3c828ddc14d000e073c04e80db01e2399a831c62d20c646ec30e90691e5946ee20e91b9a352111a8dbc53f0de946d6017802b1cfa146c790512583fa060c18b9125011946ce0c58eb0a0c7107437b90630a463cb430e8446a36310740fe86250456111c18985230ded447688e8446a35f0ab486751ad8a323cbc3818f132357068c04c51a98a461bd28d3d08b100d469620a8f32a34720e43db51a18ada13228cfc62f20c614e62ef869e8a6714e4299857ca33b136c79641c38506070c8b1519b80f640028ccc41b00ca1164293918da31646340a8519780ae0544001808aa32b06047585193863a45f28c8c5f11e41463e20e8447029e46368bc8808a31718842938446a313022c87fc8390ed10e760cc90fe868f18d40378450868b0d141ce8346a30f00f48ab518580ba07440a750eb83f643aa8bec1fd22f9460e29e8450a30300240b7517f83fa09141149123011545f630c80630455112e212844aa2f707f407a817f062e08ac0a887b522f3218c3c2517789260262188c075089d0c3618883950619422603d9088a2eb14ec2255173890a45c6301864882eb00f40488013019d05c60ba801502e145be8b791711d66092c7665171849e0944757516f9bb6374c1268dcea2db07fc0238218957b0f8c86e468d86de0dac55e40fb81f604da344c68d0b9e1a228b5c48f0b8145a644387c190d61f028b3c255053d45963088220a2c7028c06551618d7a1b6211ec3fb07fa08f28afc3f9067d45762e7869ea2b71fac42d5159814603aa8abc0a3019d1be6387873a8deb1bd42ec86f88203)) (q (ReplayFast.packedGroup 6 0x201443d8761010d20068c28eb08b8f01f46f48f2503260924785820104a23c4c2e387b1866201dc3d845c79bd23a748ca8e9d0b8e39f428d88009e5308041998637046d20066f4807d032609447898e9d0b8e39f40d08f2508c218ec24a8acd1002149c798485b840208ec11c83252159171e792885b0b8e200479845c780fa37a40c982491e1601cc733817d08c2149c2e3480180fa37a40c982491e16080412888011e25216e6f4817d01ea01f47928461083a064c1248f0b0402094478986551e62462c293880910c61e14425c15106261ec611d82350c66473232ac20123a1064e6f4807d0326115423384611e423c94211865500a6016402b8f0b1d3a18e48c146559bd201f40c984671e42146c6f4807d0326119c79084611e4a115432a853d0846485a32acde91cfa00ac03e819308c23c9422a8e9d01ea05f43d885230a763cc432a81510f0a218c3da917d23363c2a3d8c07d1bd2064c2308f2508ce3c8422a87b11e62212c03d8f0b1e52464a425c07d1bd2064c2308f2508aa119c790842308991ec621187698c6a45d23a2c70323cd1bde03c90968cd30aac8ac465586260c749068f0a832701f46f481930a461bdc29d8f310a7a3a743808f1319e233bc37e8f331e5e19547859193063a1ec43da887b10c61d843c29195232d195620a820100f618e48448239064a42b417b85490701064e37b8de90e8a48540c9443383fa0a5c1144193832637a403e84331e621bf4797851d236910ce0c986f7238e3a7403c87451bd20cd4892919083271bdc8e38e9d00f21d146f4807d0ec61dac3b4911d10fa1fac41c8f0b10961fec42d87b703fa18641158313032639f401591d71e6201f437086fd1e663cbc8d7807d083617c421985cb0c8e128432a86691e56181c8d851d780fa18d48ae90b708e23cbc79085ef2397106c21a51c79bd2471c8ca9190a38f01f43b488390f6e4474785919323be45f288ec76310fa1fec37b84251bd201f403d863908a211c4790841b0be247623a2c7451e252a8e0fe822a8e8b1d1437b477b83fa18648fd474580fa1c047988635238d1bde6f48f2500b61bdc03e8617083a1dec2918447100a21ec3b08745101620e43db8aa30a7e464479886fd1e5e3ccc20a91dd1e1607f4115831323ca0dea551ce9d1bd23c943bd8523232a2a8a888c65d23ad2a8e03e8617083a37a402d911c8e8b05e40d0874490030ccc31b823b046e01cc8e5477b9e4a1bdc5518e9d03361dec7988de900b601f430b86fd1e663cbc20a91dd1e16444443d876123223ac40c28800a3bb0cc41bf4aa38ef63cc479286f71bd2016c20e918b0a4e201443d8761232a022c551802b034239f23bdcf250dee1dec8d9c3350de944960c991e28ef73c9437b877b1e163a746f491951d3a464403e876910721edc8ee917c8def01f478992191e16449474e86f70a7e473a37bd2191e163c4c6f4805b23661da437b88391e621edc04751b39e2637a48d99191811a37a237bc1fd00fa185c3b587690fd620e442d87b7045608a4189807d0e061bdc797862f1e5a1a543238519232144966f4805b00fa185c89252199e2601f48e7807d0c2e10746f4805b2432148c223880510f61d84789853f243e3a7290ccf1300fa473c90c8f12a43f060c046521d867a1bda8aac07704020cf48aa521b8556472e15691ca8def01f438186f70d7a3cba90cc637238f01f438191c6a4270804909521780f2113290ac059242a0804785521580b2015c7858e9d24270cc484451ed814e15f28f0c335236d477e79891dd86261bd28e8c63723b9473e3808f30a37f18dc37851b59cfa00ac8e8808aa3631c74341515b8ed6456c323519d88aa428a8bdc07923d91446288857ca2bb109403c854108a143be031917a8eef21ec3bb4f298f6221ec3b0808480fb3ca403e906388aa19423f0c88f0fc20e4229cc78510c61d9a03ecf2923de01f2040c245224901f60408f290a7201f43c0c1a322ed01f6794807d01010ba62eb864a80fb01f40388e671e4a136c79682b58c4e473a03ecde91d3a46546f491b5056a01f474e8f251e16189420e8053010e1d8c3b587690ec221f43f5883910f61fec40687b70f02462c2238f310a460ba48318e7c85d30ba4189862923c21bda174c0f50c4a07f4116814d051e073c07642b59bd214e4029807700e643bc03b8e9d232a14e48da80731cce01dc74e862d1e4a014c00b841d19e233bc043876b0fd620348c584db1e623cb4199837d06fe08dc1e483f5056a0ec417482cf1cfa1bdc29185c6a1df399c74e8de921de3c922e3c02b01ea171c04350ef82f246d40d08e7d01ea021c2e385230a4e3cc43bdc3330de914e69008f251bd214e478980530ef601dc0388f0b1cce46d48d98625048a10748bf808b051e0a5c3b587691e5a1fac41c8627101a1edc223808f2372148c79883130d42177c37b477ba36a3c4c0298e9d21de1dec78550ef830648523bdcf131d3a060c8da841d00a6021c3b1877b10fa1fec831d063237d1dee73e80f500e6399c3168f13083a014c00b80190ec61dac43e87eb0ff61dec406918b1e6243bc2448f21086a044c16e85eb0bee3cbc79586bd09b6477c2f445c78ec221ec3c0876b0fd620343b1887d0e8e1074223814f0b8e036c00350ef8c5a403490445399e4a014c8ae807700e23c2c7898de91cce) (ReplayFast.packedGroup 6 0x20e43a6480b9072202a3bac8390ee9204e43588128fa721dc3e947e791061f9a3a5c8830e95205e44188168ac3223c2b047d7911e1f5a3f2c8630fc91e8e43187a2904721bc411476f90fa1dba3a1c87b0e85172e42885ca904f213c2e54825909a172a2b0c8350ac11f9e41b85608a07209c28147e5904a140a1c8c7e507211f8e3f383908e971f8c1c840078e96001a3a1c743000d1d363a680068ea31d440034f318bbe1a12797c1ad24053cb603391b886231094188423d840208f2795c1ff22c91c9e38787269e4b09348754f2180f242d2229c07908a53c4e03990ca8f2306b43c841038362040a361c7110d85098610182608473080411c4237840208da24fc427093d07160d681c4838f06b40e341cd835a0732110c1ff0441087e0ff821e843707fc10d421d83fe087211ac20104691c9638787248e471c3c39147218e1e1c82228c42508a10b4e10282d2843307fc10c41db835e076a0f0c1af03c107660d781d88e531c3c3944f0b878e404221fc423087d3ac631a915c9d3b01dc8e14e7d84064442733c07323d533c621190bc889b166c81d42f7897e10fa115c3a5073e0d020c9c0250bb608e203ec44d1e4a08ac0338f0b032601f403582f700c2399c048800b19df0aac07542f7889a3c9411580671e1601f40c9819705ee3c4a425c153004911360c9807d00d6109423f853d08990bc617883b08ff701b410082ab047101f63fd819300fa01b474e80650f0a3c923fdc19300fa01b411587858c721d1e23f90a280fb3a74785807d00c6064c115847f235501f674e8f0b1e2601f4031822b03260cbc8e747458036032a21ac63121450d1e23f806f20010cbe23f84250a760d1a115c07d1e4a0cbc11584591e42146479787030dfa1d14789422b886a3c4c1158179065e3ccc20a838106fe0c9c196884a886b0cbc115807d1e4a1c0c1b7835d1e5e1e1428c8f2105ee3c2c21a91b90ff639f217bc2f700f90cbe1158e9d240a08ac0bc84351e261d1c7988f33082a0dfc1c082cb065e212e6788cef109537a60368090898f1824263484b8586409416247b987f2409a3c2c07d0bde17c48de422b9e4a064c03e822b08aa11648d68f20865301b432a422b8456064c0cf803f00fa3c9430b83291e1607f421a8f130e8e3cc4799841506fe0c4c04880691cce1e1440588390f6e08b43d8c28f05851e1603e8617083a111c26d85231e5a41a4404477b8fd61ee23a3c07d0dfa3ccc79782fd0a7310541c0443580fa1c0c21a4329832608ac03e806d06523c4c32a8f310dfa10d628e8f2e8653064c036807d0e0214e479842f78e023cc431b853f24390bd6123877a84770c941d8422b8456064c11d82eb88aa46aa11dc22b04763c2c73e807d1e4a107417a8e9d05d63cbc37e8f311e663cbc0c981a31cfa10541bf838106520c3c17b8f210916026217bc07d0bde00e484791f085d703d40c981a300fa185c6788cef0f621d1c189831d044a0df41bf8f3105ee0bac20583b11d6210d48c781d11cce0a944d5474783261464790803901ea068c0fe807d0c2e10748cc8f31135e0ca4197884b045a1ecc3da887d10c61d1c3c28007029a02740e780db1fd2399a425c19303460a3c4258f2d052e399c0348804909701f40c985191e4203d48cc8f31034633c4677862f1bd20e04208884a9bd301f407a91991e6218bc6788cef05ee212e1d886612275202631786f08f63064c0d189a6886b0c4c8d442f59cfa064c2e38f21007201f430b841d05ea111c403887d0326171c790807d0be2107421a42f58a46064c0d19207032601ac17a4745a3c23cc22e3c04309160e7211dc193045601b4792807d034608ec22a8459012e010c790423b832608ac0d1806d0caa3cc41008e7d00fa3c9430b8cf119de1bf479785191e4208ec74e80f50a4e463c8cc8313046a0df41bf83c905d60fd41d88eb10566482a11dc07d032601b432a8f310dfa3cbc0d182011e4a33c46778331046a08ec1be837f0c660f2417583f51e5a0ec415991c885eb05cc006809084573c4c03e8f25045611643a28f2084573c4c73e807d1e4a185c0c982f51d3a06642e38f210be21ec478581fd048e1c0479887fb04560c4c8db47fb807210743d9887d086b1fec21a47b183260bd474e807d00d63c4c3d891ce900b0244400c00b01d51ec6100833d214d171e0c985190916482217acf131cfa3c940c980f50b8e3cc417a8f0b00da14e217ac07d048e0bd229ccf250c6e14e22e3c41d231914e6100921b04710bd603e841d0ef61c0c3d98f2f10fa14643fd8f210be200e421a419380fa37a40c982511e260bd402d92151e490bd66f4807d0326094478982491e16171c9098e9d232a01f46f4819304923c2c2e3807b0c7209447898cef19e2216c208853905ea06841c0453980fa37a40c982491e16171c03d86391cfa46746f4807d0326094478982491e16171c9098e9d040201ec31c82390556399c84483131d6203d401581d1029a14e404345c780fa3c946f4819304923c2c10082511e26171c3d88e9c8b8f37a48ca807d1e4a185c20e8de908c2171c29184471012218c3c2880510f61d840c982491e16212c0398e67010e000c400484b80fa3c9430b841d1bd211842e38523088e202443187850326092478582011e56000c4254f2b9bd201f47928617083a11842e38523088e))) (q (q (ReplayFast.packedGroup 6 0xa261798288a3e301b404b51eb8e861db405e51e7a21241ec32351e580720b64109406380c60c5c55151e38c1e087a8f0c2cb07f20d0a8efc5cd214547660358197012d475e302821ca3a342e442a8646a39f200c3a98212a16742cc7d751cd8be23e2a144c289043146168c28efca39318b430291bd9fb608e410f87b904394046308821e909b1fa439647ab83a2279a087c4d91cdd02760878f53209a3ef404e8e6f0f5646b2243c043090e02523d5c10f1ea641347de806d013a39bc3d58e53007a025423d84d91f5d1eae0878f53241a0c4c036884d1d1a0274737809f00621eac23d8877012a02642918043008205e40ae8f8b1e763a9c20d81fb00ba03d480881508f5702747378faf021e1eaa8dac27f043946c60358197012143f67298e8d1dfa071487e4805882a3f0a087c09d1cde043c23f848f100a3e72825c0410431043e087822323563d9404c81992379043e22a809920963cec0878f8b0bfa11548d58f65047e2134746803905b2084c3d291fd013a39bc02f81991dfa3a9c0e883170299412e4268e8d021e3e2c01c841b08aa46ac7b2809d1cde017c0fe8041012a0e740378ea71dfa3e7407a831703a211640a68fbb0f0618143a4821d013e09fc729410f88aa412c7d791ab1eca088c4268e8d021e3cec67884bf0b8e394c75383451e5e3bf418b81b71391043e4268e8d08aa412c7d791ab1eca14647df8043006e17ec11f91b11f76180c08782f71ca546b626d8f9ca097115482586511f75412e22a845d08c63e747c5806f0086146404b8fbf03461c0c7b2484d909a3e740378f1f88fe483a426c19f0132123c7d7809d09ae39ba402c4d71f5d1eae7a9904d09b23ef204ec069109a3d9404e81a3012102764028f530f560274034800b00823cec1218fbb090212447ce8faf09aa03ac1588fbc900b21347b280690556068c402484d813a01a46d48da7109a3cec0208f1f1f76091c7a987fb0556173411a821d043e0b2c13e827707620fec0764f1f89261eaa426c24d047e3eec7338f528f5701a404e809500823cec04c884d1f76399c7a9823f0f55213612687ab83463d9204ec069013a3e2c021848b0129027604e8027008200fc01e8f3b1d1a394c2fe810f08aa11fc249848f1f3a3eec7d786171e3d043e04c91ab02f206647b28efd1d4e0b640db80f5021e084a21dc77d0f550276034809508aa01a404e8fbb0926025204ec843083610ec7298035033e068c0cc8e8d1eca3a9c07a884d1ea60d140fe806305ea1ecc3a4809d2392412a426c43b109a46b48da51c980d2123c23f8faf1f3a2a0444187f8a38716fc7e151bd9d4e0d1482551b18a3246be3818fbe887700f403480950876122c7c5443b88763cec034803d012a11548de91c31f5e46bc8d891871ea6184c3fd443b80d200f404a8455237a470c7d780a304fe033c10e85cd08761fec7c591b11ea546f6051803d00d246f40488f3b04fe45b406780cb238f04941e9859d081146f603482432379470e034803d091e02528c3c03b0be6191c42a908b2172442410884a104c6461a8dec6691ea546e62df84fca36f12fc27f51b5891e3eba8d7c069235d46c630c8f1f235a028c04a91b1235e2af28d8c853110611fc7ce51af8d5a3ef41589158a35b138c2158e532347133425289fc9e3f010401f803d1e763a347298a810a2e200c35687531f7a3f0c79282b123163d923ecc03b2395159622a847108ee3e2c7d786ad1579134e30c824904510b5e3b1876121724024109821104522a8c1de82d704aa0f9c3a587d906451336266856509a5220e31280672012468c11442b7856e220a28bcf1f1501144628b8510829b03d40bf814ca19b18dc86651a98b5a1f9c41e51a785960c1a8cec6370471465e12f85e8a32b040c01251938c4e47a28c8c59d2221463e25190f0a31b1ee41bf518b882a0b0a8c1c41505891c862c88720a2ff1e347e54327864e05ca8bac06305e945960908102950300d4540515d8d7a2022892c5f923954476314864ea2230f3420450ed87ee0762875c0a70199434631491fe9e371b8c78d50cb80da025285ec629238942d6523814b14d5429e2ce81c6a11f00d430b8a812113469c223504d80da223a825c317147d40ee2d181daa067027c3a4502b89d22802812c49d015933b66758ced0af940468bc8006a0030fe48264f3386b60d9c59f4f27894a442278fd07b15791e8e3d18f2708c63c7a791cabd0be200e442a8ac7a116472a55ec5f10c8d2a4e8688f2c9503129487847a388ba115c79141f98b463fba05dc09f036e00c405d81f90f461dca447c2ad110718cc11c487d8efa001a43dcac71526079454048778c721142437c0d90e9121ae02c917e90c707b455e48518cb243b2427c3c520550bde21182f6909b01cc04a4845807a0242421c069012120e620e918a906f019c908474f83f61d3a255c70f0955035627280d4837b06a40de41d58356075241ac59d209508560fd8214841f07ec107421383f6084a0dfc1a9037d07060d481c0885f106c2174431883610c221bc41b086d1fde1a6903283af06ac0eb41d38356074a116c1fd0459089e0fe8226888f1074223422983fa08a20efc3fd03bd1f7e3fb87de8f3f1fdc3cf47938fee1e4a40fc84510852066422881e902b211440c47eb908a20523a8c7eb0ea11dae3f5876a8e9b) (ReplayFast.packedGroup 6 0x3ebc7e191831eca0b648d18e8d1f7e147c2b285bf1f1613fc250910885133ef40878fbb0c2a0abc04e8e2d09a62a8c1478353058210547b2414f821e3eec0798f3b0be6000415781790512053c3b190b904260b541b48fc30a723d92144c4c11f3a0274716805700b23a9c7a9853d0ded053e00082af013a022471640f380020abc04e8e2d01e639bc02a808901e60a2473740f3a2923a3402381ff000213047ce8425021e3eec157809d1c5a028c03a802501e645140e791f9240a022c3b0900923fa33bc2918161029e3a9a902c09d1c5a015c02c8ea71ea6058484b51f9813a481c71647678efa1d9a8a4c4c11f3a45240e18e6e99df01d404e8e2d01d6426c147863919dd070e023842503fe01d4051802501fa36a46d3914501d60ff40e191f8a2930274716805500020abc0448289813a38b402a8047021e3eec7de876120120a247a98741852e134a000c4c11f3a0274716802f1f1600b479d86111dfa3ebc000810f1f763ef426c8e6f014601d4075828f2292214c80484d30e81452604e8e2d00563a340178f8b005a3cec2608f9d0c223bf47d78fbd021e3eec3568615055e191c2f7851f1f7d3bf623782f6898313040138049008e01147c58f3b1d1a0abc04e8e2d00b63bf487f920701153bf60878fbb1f8617c415787ad23ca1d3c7b28263230533be2698f5289833ef426092048513043c7dd8da91b4e09fc10e82890c1e46bc7b244c1813a38b46778faf244e0274716805b021e3eec77e8cef1f5e0abc2608e8d030a022c3b1908b24523e2c25f914922ae0f5c8a644c18a3a1302914c5f123951d061558f52898333bc7d7810f1f763efc3818fc31eca070c2df841509f61d042608728a44f00b40178f3b1f164896308848305ef012417b5223a4323e2a910c605243f0be410f51a385b6468a90ec09d1c5a0224042818303123a9c746917b0a363e7422d8f8aa16301e4858521b8a323efa904c5fd2211468e2fd8212821f19448d18f3b243a115404e8e2d021e394c0149209055e3ef404487632116486490d8f8aa43317f479351a3a0c6468c3159218a347181432691a3243b3ebc831847924333e747de861d013a38b40878e530052482415780890ec2136c8048e6f1cce3d4c50186950451468e90c8f8b021e394c15784e3234548668318605055e3ef490c84851f5e27ec90dc47309aa3e72242c4850c99486683182af1f7a18ac7ce84d51f5e12144fd52178c56193290ac2cb0685043e8e4810ea4130274716805900aa3d4c7338e6e887710ec089428383163bf2087cfaf1f7a0a0c08792149107180c244864e821f3ef40878fbd0c3e0abc4418efca3ff0d14869c31716c1220e7b2809d1c5a062c441845f21a63e72441c0a3013a38b402c8f65010227ec0468ea70ec201c4441847d1f390a0e4028fbd1b52369c162828323fe3d4c3168e67241147fe04e8e2d20c60b1413f8f3b005a098c1578fbd00b2187c044809d1c5a016401687630ec242e4804820f15460b548ff52159ea6399c08751d38c3e016414b8089224608a2677c4d51f790abe7de82af19de3eec00491d31f3a472426a8faea40f061477e51ff86260de28e4c48d0ca146b604e8e2d02fa45ec7534cef804e0024005809d1c5a09241278f531e76013c0258f8b1d1a46b47ce84db19de39ba8d6c5f1013a38b423382511eca09247a991ff242639bc753805502fa021c8b9cac70ec50abe7de809d1c5a36a46d391ad1ca60abc8b98f3b20c63eec124825108c23d4c7b292151f3945ce04e8e2d08aa093c1208fbb1ea618b474e8f9d00f642c2869c09d1c5a1dfc8698f8b08ca3eba74ec09d1c5a117c22d8faf22e63e2a157c09d1c5a0abc9038fbb23923cec120824b1ea63d9474e92031d4d472604e8e2d1b52369c302821f043a0f449058ea723923d4c1228f6504ee485a8e4c0772391485e9058ea702f236a46d382e70762102c196837ea4170274716818302fa3d9417c8e8ca40f02747168da91b4e0924128824f1ea63d9479d90b300f601cc90350b3a422216c2e6821f043a0b9c13b90ad07620cac11a42af813a38b40148da91b4e0abc7ce920b1cde015404387630ede42cc7dd824904a2093c7a98f651e76485603d863910b6484613e82f3043142ce04e8e2d013e484479d82411ea601ec26c90b2a42318ac04e8e2d0052181410e8263017a12849088f8b094a3ebc23c864ca42311cc21f520b813a38b48ff8fbb1cce3d4c1208f3b0c0a0af28ffc075013a38b41248f5305560c9631c8238855f02747168da91b4e136c73782af1f760924128824f1ea63d9479d8073055608d411c83250656173410f821d05e647ee13b83b0855f02747168da91b4e399c7a98241048a3cec7b28605043e087413e827705ce0ec4157840b058546b67de809d1c5a36a46d391fb1e76093c120824b1f763d4c7b28e670c5a39bc8ff8283235a216a8ffc09d1c5a47ec79d82411ea6093c7dd8e671cde092c7b28e9d1d4e3ef477e818103a247fc15481d9013a38b41258f65134a276c10489df06ee0b128ffce6723fe433a904d1ff10b5481e7ce920589b639ba901c1811df947fe73791ad80f646b28fdc09d1c5a480c7b291fb1ea609248ff5203813a38b412891ff9f7609fc8eb51fb9b52369c144c28904fe08748b685cd0b9e0b9c42d90ad002608dc130832b0761)) (q (ReplayFast.packedGroup 6 0x3eec230800900020a547a98059041e087c2f582b78c223e2c01791730115020600080b9052a3d4c3128ea7013a38b402c80811ec9083e05c8001013a38b414a8f530482083c79d429580e60ada107c001013a38b412480ef95ae3eea05cc09d1c5a03bc7a980b9041e090416b804b1e75083e04e8e2d052a39bc02a820f1f1600bc044876321160c548928fbe862b147405c4295813a38b41078f8b08ce3eec23291c91f5d09ce2f9802d0c3201543b18761217240243a7821309a62a8c16483bd05220a543f087bb04e50b5e05c80ef1ea602747168241048a092479d8f6524423eea107c51b01710376023821c81733a3404e8e2d01ba3d940c480ef1ea609140158e6f00aa02e404287612012083c114828f057d083e737809d1c5a01540778f531d1a00ac06e8f65048a0624042820f1d4e189430c8f9d22f63eea107c76123fa40243b181fd00c60c5c07a85c5044e21bc0a641bb8c22013c10e40f9881e0ec205cc0b91d1a027471680dd1eca06240778f53048a00ac737805504c60f2c0428763217206ec79d827f21f902e605c85c31d1a027471680dd1eca06240778f53005603e43d8886a83770b6410740f9817217ac000845501f243d47dd40f98be21bda05cce8d013a38b406e8f65031203bc7a98245005639bc02a808501de3d4c16b8fbb0c3203e47d78e8d013a38b406e8f65048a00ac737805500021a3c6d287630ec243fc3b790b92012216479284d305ea2a8c79d828f05220a5475383150582098c13f8e53013e02e40dd87e310d20de47ce84610d66191a1bcc0010c62114a16bc0f91f5e3a3404e8e2d01ba3d940778f53048a00ac73783790ec24024161828f05ad0de604e8e2d00aa487216bc0ef1ea6027471682451cde015411482270c4a0c5c7ce8ea708f242c207cc0dd1eca03bc7a9809d1c5a0914746802b1cde01540c480850ec2402407c8fbb05860a3c11383171d4e135c8bd8f9c81f302747168e8d005603bc7a980dd1eca09147378055031202143b090090f62134a06ec0dd1d1903de24191b681bb0b5c7dd80ef1ea6186404e8e2d049200ac7378055090a02243b18761217e4024551831301ba03d40be8fc3082a03dc16a837881ef0274716802b0225037673782d71f760274716802b00aa03bc7a98249090a02243b0900909a607f41a5861915460a5406e8f9d000218c4753807908750376015805501121d848828763083a111c06e874901ea03e407b83230fba14b2242c09d1c5a00ac02a800108aa11a42308faf1f3a18c4229844b1d4e148c07a817d010a1d848fe918485af02747168485235a3e740778f531dfa3cec12080010c4e00ac73780551d3a0b5c044448581de3d4c04e8e2d1dfa3cec120802b1cde015416b906301150b5e000876120121d8c0778f53013a38b477e8f3b0482189c1a5802b03fa39bc02a8da523de3e7420e862509ae08a47d7828f01ba1a843a485cf01ea121416b85fd1f153bf60008ad78c0a443a3a0c04b244119a62fe87d88cc316947f745658c22013c8de45398096183c182821e8983139456b443b8a7a426a157c61708c200b42f984c0851309dc3308260821f00bc04540ef80020ab4351800181de043c7dd8fbd055e10ec3a08f3b0be6185400086470d5a3ebc3348efc81df159475382891ea601dc04e8e2d00aa016c7378f9d055603ba000c5651d4e10ec0008e531f7a043c7dd8615055e0274716885921fe369c73780712266027471682af0002394c21d8538a29343fc8a44289813a38b415780590002394c0878fbb0e823cec2f980291f863bf43b18761217240243a7821304c60a228a4c0290111369e014805501111d0604e8e2d0002394c014843b22921d8c845810f1f76369c7c585f1221212847de87410d5a3ebc7e18da98b7e13ea6d3cfbd021e3eec3a086ad1f5e3f0c2df85651d4e36a46d3848319e212ec25785190a663efc381855903363d923a0d14921fe21643a051498aca3a9c21d80011ca63ef40878fbb0c2a0abc04e8e2d1dfa014c899c05900b63d4c7ce91331f5e1ab428b8f8b0a7a11c443b51338c72114a77ec43b013a38b40008e5300520abc04445658876027471680011ca600a415780570aca02747168057087600047298fbd021e3eec1578763211619a47d7853115021bda677c2fb043d1d0621d8fbd021e3eec30a82af0c8e2af437bc5ef24363e2a334c7632116470c0878fbb09fa19a424191cc8cd310ec04e8e2d0002394c01484fb09fa128424191091f151596901808a8a7300a442c90ff011114c601486150d5a13068ad80888877130421d8ea68983043c7dd809d1c5a11a47d784611e423e7221dc0011ca602747168029055e015c21d9203010910ee04e8e2d021e3eec2338f8b08c23e742348faf08aa36a46d38761201210ec2608513029e12bc85185cd0bae44ca21dc10f1f763ef404e8e2d00f601d421d44c1813a38b40878fbb08c23e7422a90a888773d4c3a08e6e829f14d4298857c8003043c7dd82af013a38b4000845508d211842338faf1f3a3e2c25f8efd19e217ac2e6860d1e76146c2298fbf005a3a3475382df02fa03d4079c43b0425000604e8e2d0002015473780591ea6014c3344001829e043c7dd80f31e7617cc00084c11f3a3ef430a82af013a38b4045876321fe422c85c88590e9e084c32382630d5a) (q (ReplayFast.packedGroup 6 0x4a362c9901aa5170494924c3db081122161c88a4a8e2f1b2c1e2866f0e2e221444387d30f824922944c4011faa1cba8a8c58b0f8d42fe3ee86e522a10e464f283910aa642fa943c7d70f9d497e2c8925e9ff71a6c7fd8732a50b160c83a450b8a16040a941c3f5057d4a0610483670c82105478a50bfa4fa42fa93fc81f09da16a293ec3cd039149ee90d9028a4f30f3c39a8268a4ef0f241bb8416a4eb01cc11a52738d961c22938c6410d221ac2937c3f10e6149b63388bc2a4d70fcc1d8526989e216a2933c3ed1fe949961de820906ce0b92931c68f21b1498609281c4a4a319b4926c4f11cd941be305821c8f770a7c3dd84e0954b0414837439193ca2a9452e8391136607ac52d924d24a1497e39a908ca49b164c1e68a0f0cde493439a8a5ea4a30e4455289e514ba26cc0f58a5b079a164c2048a0f24a2297c1e2921b0e2e1b2c7468a30a4a31cd4928525da4361c6a92dc5870e350e461c889e4a4b30f2420b52578dc6495643a8f0aa4a71c246d2872ea4a31474392524f8dca3aaa3e5c7cb053d4936332866f211a297a3f1c60b04350e464d981e313990c7e11283e903560e443f187db0f920c7a3e5c79d0f95492e1e6914ca4930824137838f05c1491e1c58ff6a48b2254434924389da1ad2920c21b247f183c3058728a47b09d491dc7bf05c948e61ed908ca46f161c87047bf8fa61efa171c38905c548d61f291c2a46710043f692319fbe4562917c7ed245b3f7c7fb522b845e457a914c6e3244f0f943974aa5954a2792911c6f70a5947e62d4881f10f12a9655291f9149548867ef921d87e2456290dc87f24173f7c903c3f11fed47e60f291f9139948161af8400a4070b2c18551f9a14a3e723fbc6e90fed47be0f68a5aa0630eec8188718a39b407c38d51c38d2239b28dec6ed0646453c39751b78c821c2a8d7c69109c146b61649133878244ca8c2c7db0f31219631982368e0f1b943978da50e0d1d7e3af8864a2b7141c08151598dc61cba18fc31f03a20a62899c2e30fa6221438c50fd8c821ada85fca5b03ce2732858d0770b3e0a1c8464aa58576297455283f114b627ec51081e70c821a4c4e687311fa2225452b886909e21ad2837c6c506150c861128320a0bb0b24372822506421f6c44987dc97731b8c3728bb8954b154c5524ff1893213827e1c12d06153efe32087069f7b1a4c73644738ba211ca552caa513653eee4448faf903e16a2552c1e303d227345258fd1154939b683787308f371e6c2704aa594ae0aec52e86a309f22a940768a2109ce40647364f9d93ca07a44d94f8b8b46403a426c6ed0592213259cc3ef07e22ce2552c69115493d961f8872f1ea73f840ea4f3b8c6a112a77ec49910393a9e34d87309d3b04240de481d8e62207427044ad893212b2746c133081139be3728fc49ca7416c38c4e2d8e1236963ab8892902b205444b4ad78d361cca552c69b1741143e287857c90df0414435c593222120c6376872e900b3f7c3eec3eb0f9b1b9439747c787d61b9482e90748f771f3441047b18eae221237bc831112d177e40a88888b87183c10d4485910a1d5c38644798c0e1b64239c5df0d050de60258218862b04e436d834285eb181410d42d78b2641fa15bc59303950a0e03c90a884d30fcc1ba841684cb26ac06f89a4841f1814020821c81fb06248f287a7011903be0388ff081731894114409d81fa0b4a040c5f3005a1d8c3b090b920121d3c10984d3077a095430c805909a60adc5514001841e02e406b80010d1e02747168da5052a3d4c02c80811e7600b4077828300ea02243b187612172402416b91591ca60bd47dd86190be61d3c2698aa3042609a413282b785920f9c15b42f5800202e414182d700ea456472980ef013a38b414a8f5300b2083c0408f3b005a02243b1908b038611e423992231f5d0b5e00082b101710a0e7ce8283000202e414a8f530c4a03bc04e8e2d01023cec0168059041e035c3478da501121d8c3b090b9201208441098f2d04520ef416483e704aa0ade3a587c7053d0a0e0408f3b0be63eec00085eb221d03be05c8001013a38b422a81c31f3a11840778fba838701d421a40ef8002189c74e408180020274716808101de115421a8f9d08c23eec31386050c9903be040809d1c5a000405c82951ea6016410780ef1f3a18c421a909b05063a3423e8fbb08e211dc29e854f1f163ebc753802f03861fe440190090ed645f417a808b06263d94905837c838702e454081c31ca50a0e04080ef1f3a0004318909b086a0a0c7c582b71f76181432542b7813a38b4015800101720a547a98059041e18642f884770a7a153c2a58faf1d4e05f40458aa522b50a0e04080ef1f3a0004238843481df0004077809d1c5a000405c82951ea60164107828305ae0c54746804b0a720be47df821f0bde0ada18ac283000202e414a8f530c4a02747168059041e00ac045876120120c5411442d7800202e414a8f530c4a3d9404e8e2d05060b5c746802b10d60c5614786a285af14e48d74283813a38b416b82831ec90b5e04e8e2d05ae0be49038e8c85af05e440283808103027471680b900e23a9c90180b900e201d47ce809d1c5a3bf47dd84610102000414a8f531d4e0b5c17c8e8d01ea02747168461041e016417c8e8d0056022c3b190bf05aa044a16bc09d1c5a02e403a8f9d1dfa) (ReplayFast.packedGroup 6 0x31422e2c1b30362108c2278025040234640d38d8b07560e8406b88cd08c235ac21a85319b3a0ae414b88b888eb1dc43b2444f836606c48608cf7009a31fc02f8c2f073206b41d385191b420c3c16f8ccd036e271a02fc1a71b1602046bf81af04e6355402f803d17fa119c960405f834e362c0408d7f089e35ac21a8d9d0c2a10941398d550be206c40d681b3234a032c56d80250622098c68c81ff18a233dc02f82970076090c4ae444f834e362c0d7844f258109ce0248272889f02046bf846108b22ff46aa803d04e712fc8a341f7808a032a0d3c081239235fa0a4c03d012902060fb8c510b8a1dbc0408c2f0092052423a806f260505260a48bfd0ede069c2348b24834f1dbc2118081185e01240a48adb1a322ff422781f718a201542988cf7005a069c0448273164b1dfc6c5414983ee052256dc1b10366080403d80248edf07dc628876f0b89113e298844f19ed1dbe27185690af613246aa81f718a214c467b8081185e1dbc8a38263007a2ff4232805515b6113e120824f1a32113c6c54adb8bfa00ec3bbd11f042107de2988cf7010230bc271857b0ad206cc0d7876f04c61ddc03a81f701ce3554264828f05620aac01d85fd228e367468c803d0c3e2ff4120805912bb402c1084777835e1ddc493c2b101d91dde6b584d51b3907de0408c2f0092108c2988cf7036206cc0d7807501ce00948d282b10556367468c81f71b16090c356895c8edf15ec0d68569036603440658049099114c60408c2f0877011c113c1ad036609fc06541498b8a3142040c43b18a21ddc040917d1a3102064938bfd00b2088c040843b18a2052412292ff1a72181429880751ad61354113453181021d0463f8605124e2ff401481b1036643046aa84a5199a06dc0c280870ec6422c3b79125017e368413192b0829302040ff892717fa10ec62884e30af615a405784cf036206b40d9814921823554252895715de0094025912319990526014805901121d8488290090ec607f42bd8569015e133c0d681af00ea01c46b58ca7083a18947968447029605245928adb01661d22040c92717fa00a421d81a719ee3c9c6c58469049e17cc90c8d1900b214c40408088a43310ec8cfcc5122fb0aac9784f2799ee3c9c6aa917d0eef249c3bb8bfca2fb06bc24492c09e4f249c5fe80290876314423292191006399c3b58d1900b20904044492788764be4628443b89c615ec2b480af099e06c40d9809f08762ff47938d1909b2135c6ce8d6b084a18c4037917d214635542408035094a362c54087fd0ee202f4131892711aa0092493c1ad00824c04493517d80de010c97084750baa10fa793c43b17fa41347935123836e31fa227c62d00f6113a21dc43b1e4e0ab419285c589ae35aa21dcd190b8a10ea793c4d91b3910ee3bb8da7224610ea3bbc45f08d211946b58d8b0efe355221dc09f00aa346426c8d9d0876329c0148da70ec61d8484580e109ae35ac793917d0eee362a793c28f06260c748cf80008eef18c40fb864b1aaa17ac793443b89b2367426b8d6b00f218c421d45c5a5fe090467b860509b2089e8878d9c81c307f43bb90090452089c07085c5028e1d0a981d1a521454c061218cf6a5ff34641248d8aa5fb17b41248646a5e306cc0d7807301e1308e0d681af25e206b40d78c22a5f727ac0f189d2a5f301a483c52f78b160f1c38d52f59fca100a192c07b064935be26c84d71add4bce67d824f1b1d4bc697889bf03da274a978c1f303ca27aa977c7dd1fc243a2976cbf108ba4b549658bf490fb21f408952eba5aa2fe2974c1d117bd4b9e2ff864c98474a545284c1f983e30ac22c8c22a5774aec65e52e5836e31ea8e8c5f323a14b8e22e84631a914b860d881b30846010c01252df88ae35424a1ca57139a02dc5074927938227f405b89f0921f243c49381e312854b760c482d9157d4b6e0d881ad00960be40d08136a5b334b422d8d28a13b4274342520b9f9e482c41d500ba01608a296bc45508b610d46b3529180964a4296acbf108b22fb2969d2d308ce11a46a652d397ea118c5f642af80b60aba89dd13b04514b4602d8446a593182496452cf86661bca966c1b1035e14f40b752cb8c12120c964c4bd087d46960d881b323494b1e2ff848d0c914b160d883a1074e06bc0b7817703360d023d3c7a701094b0e0d792c18722333295fc47708694af602b817d01094aee660845919914ae695c804f00862f8a95ccbed008233a295bcce908b633aa8f9c5230626015c0be91f2a56b14ec1a152b387c6100a613cc27094e128c60f4c27984e12a46a644ab8b2e0f5425545658c7201ec2b252b185f6086a957c0b7037d4ab62c28e9ca55741dc0229248a55307cc0fa89a282cf05840b38024a54f06a42c287e6a5230c1494852a58846109c26444ad8b0212b236ac6d10daa17a2951c7dd212a16b2950c3fb0b4a05a40ee529f87f6055c0ec41598b4a05640ed482f8eb220ba94ec5a502b2077294dc3fb02ca076294cd0850b5d4a5e0ea82758f2a16b2138c275070e09c294ac9cb03ce278a7bccf791c3a116c7c64f9d88ca118c71548859f02384c2348f88872322141c88f9ca527196c24f51ef87b61c921c8c39113ca154c8f78a4aa473167c91c52498b3e4922948c60f04414a2e2cf928aa4d31604934528f824e3cba930c3d324c143862c08fbb21c1))))) (q (q (q (ReplayFast.packedGroup 6 0x2ff60d6808325b247241bb8c1f13461914972478587320e841a5878505020b148dc84168ff709441228d148f0b069c2988651044d193695b8be28a6309341288be2844f2fe41258cf2834f0e641d083a7035e069c11382150c9a1e141c8853100da195490783070ff618dc04c8c1903320d0c7998645189a074465147fb834e14c40368785044e06bc1c88655209a1fec7ed8bfd0c8a1d9233dc67b1af52ff603683a1074e2ff232ac62d25cd14c63c2864d042a069c29886510ca91e163268215034e1e1429884930ca91e1623f82150c9a41340368c1908761e1260cc1b3035e0aac07347858cfa09343b2cc4d1ace136c6c7467d8af615c42b4857719da310426d8cfa8c9b089c0d38765035e193433e8785072119f6036820125c20e841d3867d241a2ff684b853d25691e1623f904d1a7e34b45fe82ab0f092ff6036904d1a7e06cc0d780e70f0b136c622464da09a17fc3168e670c9a311424884811ade34c23b2c1a7036606bc3b28fe9188906460c880908ecb069c10a85311a6a341c11383ab036206b41d081b301ae1e140358765050e306c5fe82b91a7e0a5c45d89c5117206dc012803f18d92ff62ff849321e91d961d583a10eca0afa3c2c227034e325c0e883a707420cfc06b81a7042a14c469a8d0707560e840d789e1044a27743b2d193057119f669a8d2d08b234a223cc60b05160872113c479044e10ec65a4227834e32e411f82268cab33cc11f8d148a6314c4126824719c114c667282431a0d11e60d38cb91992093411341a78346069a227c4c3228d10ee31691e8844f085465841a7834e06c40d78215044e3244035816f02da0cc44228ce118324804679827300fa4b34291857b0ae215a42bb8ced08ba019c2e3908f19d1089e11381a700d201b4037806b1876324c64e82431946464c26d8ca8844f08540d39201089e11e429883310caa0264247843b20f2089a33dd2df1acd19560d39201089e4b34298c5710aee328c1218c930caa1e142a14479836215c42bb81af02da328c1218c930caa48342a1444f836206bc0b78ca30486324c8268ca9212e327423c82350556113a23cd04d1952327423c87fb089d11e664e8ca9036606bc11880e7089f136c61d4215808202020d3c531004e010c020803d007e069c2e785d70eca098c33e867b089e30546588cbd0bfa09cc66284a508f208543d690bb24122a0422a864d199111e663082d505be11e466a444f813200fc02083990ae215a41d3844f22d6105488691288ecb14c45fe8531007a00fc02182730af615a426586890aee337438e8520834f14c40d3857b008615a401e803f04e6132c0208399074e30bc3b24bfd8ae215a45fe8099058a10548b54c2f882a1a241c0871d061d2ff62278098919b17fc343476f8bfe485a227c009007e25740bd847f091e31cc83c8c7709ae30e20d3c531001200fc02085710ad20264466876f082a0aec8b58239089e25740bd8c690926069a227c0991962124c227476f8132002401e803f0082010c3b7847f091e330483c8cc509ae30f23b7c57b07320e9c61190930edd2c9687d89a2919b14c401f88cd013215a42b8841522d633744ae817b191125760d781ad228123362e680990a6200f402188cd0d06123c88148cd8a6200fc0208399074e0e0436b830e8edf1dbc30391288edf0e641d386832252003c00886d5070114c629880908ecb0e642b486890d0e181c39245c5836206cc2f085e3004914c6421827300de01b404087810a6210ec113c5c509ae089c68645c5989a090c62145318ae215ec2b4857700fa33b426b8c40889f32d41218cc8887734441218d7a84e7123c04c42279ace090c67541a798f6090c6324081850241ba02fc05f010235fc21d82731ad6016c0d38d55044e33dc01d805f08aa02046bf848d1b16093c044822719ee017c0d38d550bfa00ec22a917284e7017c04084771afd089e02f80811afe09cc1138027034e355402f8455010235fc2468d8b0be2472c02f80811afe12346c58617044e01045fe805b009631fc013800908aa06c40d787f9100644143b592d10a46021c0bc817d02de329a113c0811afe017c113848d1b15089e0408d7f00be089c21dc48f17f9089e02f80811afe089c139c4771ad5089e31d822725fe094469c92db18fe09cc6ce84db233d10d63078cee84e7069c6aa888f0c660ab403b82371e52329c189800101ea05f48cc4227834e355401785f100be1154113827322e6369a139c61718a2016c0d38d55005e017c22a903f00b606bc804907901da01cc14782291a31089e1138c2e834f02046bf848300bf02046bf805f2586069c628807500d209ca079c5fb05be03ca0d3d2c300be02046bf81a7194e01ac03c827397fa35ac2308434834f33340e880811afe069c6aa8273185e06b40d789bf036e146c63f41a7835e4b040408d7f034e2ff42338435a392362a0d3c42b00be02046bf857b0ad201a4036806f00d631446b584591b16069c21d84d109f1069e6538ccd03a234641d083a7035e33dc3c08d39067e08fc18b8b1e80bf0e640d683a7034e362c02f8c2f089e355421a92c308ce2ff401f8041235631fc67b8ccd1a720c1c0db82d9138d10d683c844f1aaa069c6c581b103664b0c22c8d6b084a10d40128c51040234641d583a10a61113e2e28bfd089e02522e2c5c520f2) (ReplayFast.packedGroup 6 0xe841d3929117ae208c22885230a764ac45f4834321de48345f2467d88762fe433e805e90470a2c21d84f525d62fe4969845317b611541888bd3187630041d583a1074e002403d843517ca0ae45f4833f052e0c5c31f8b9a89eb10ec5fc84f50bde208a33ec701181a19f45f444f589ea208e28c8c0489eb0a2c22a805f098e2f3c215843b17f20e641d386c509ea4ae4026804f17ae05b618782df0c7e06b40b68b028b8b114437e8c4c89eb0a2c22a805f098e2f3c211843b17f230ec600861500a24bb43c28bf50d5a146c5eb803105d22f5c56d8be50d8a06c41cc83a703662f8c18782df12ea084c01287a500a601d48048c68851710ec5fc8c3b18021854028805f036206b40d981af18462fd43568c6518da30142f7864710aa215c85c882305162fb4211860918a22f8c6398c39004a17144a289290d0e13d40f38bde98e71ab430a864710a64024004805309aa2fc456d807517ca31a62198bd298a30ba402f428b88762fe402886ad0c2a17bc32388552116017c628851717c62f3c634828a98db10ec5fc8c010c2a2fd43568c6500a214645f68517157a2f3c42a908b18e631b45f14c73835a06cc948804717ae034c01c84a121e131b621d8bf90be21f62632c43b17f2014402f8281006647445f144f5894213d2611c05f18460a040198be30f5a42ec6328c050cd214645f64c65887631945fc4c69804e449261cc027009a084c16f8bd6889f12f42274c2398462f5c61c8be92306303261cc1af181a16fc5ef8391030e30e2611c43b17f2308c5f487030a3a3012632c70317d2308e60684150b7e308c5ef4c5180762b1a5dec53d2589214637e88511809113e5f684a109861fec01a8bce806710ec5fc805100be098c1438281179e2f8c019874e887710ec8c9805e8877300421d8c5117e2113c02f8629258d10ee6328c0108762f946288bf10ae20e841d38577036606bc60480e900e22f6c1a48543063a149c3488bbc98cb30046288bf109b62f4a21dc43b00bd317e9748b3498a3017c2ff82bc988317f401d8c40989b14ec6044c45a5c6358c22c8d4c98874064510428b835a06cc14580ca9883449416f91ce987b189403390092275089e1138684987742ac02f4c1f803244e25fecbfd031246243d64c1b83e607b453a4c1983ce29f207ec5fd01f92ff62fe91e492bb225c3ee47fb8be244223c2c46f25911d9684c871a88f3011c23c467d8e3a14c620a873889ff012c040444f89aa2fd2174c04f0101089e38e8c0c80a3014402f41a7a2fa2f4a0b6c1b717bd01460d3857b0ad205b402882270c1602041408047009e132c17484ff22fa113a27fc67d17f22f941238be8889f05b41138081001201440d3888f089e1fec29884ff1a6209446bd45319a7e09446c744ff89b231341288c44889f182c8e0422780a2069c227822717d214c421d8bf8844f069c028844f044e10ec4ae4227834e0144227843b044d113e27f8be317ca08fc5f4405182da069c2bd83a10ad20e9c0d78765089e17fc8b886510c96464c24485d70c5a1e1414384cb0d0601448d28c1901da01c415d834906fe155c39f8bfc98330eac1d082b90586105446687fa80a30eac1cc83a10ad2002402890790a3a0ae48c587248f0b17fc8c9864b0c5a194424483ab035a0e840d981af05d20afc88182b9019600248a247658af60e642b4860b01020a0402392b1009e132c8c187250d11113e3c2917d089e223c3fd92f30eca136460c444f8f0a01ec2278bf517e2135c5e9444f8eca113c26b8c1980fa093c6bd4bfd981a233668182411a490ba617488cc8ff72fd45e984d918011e1660f8bfd17f11d96626824f1881113e6b3824f19d505b60d3816d17be05b42278281058a1d9420a8cdc8ecb472465c8251199119f63fd8c1a889f05b48e4844e89ff13fc125824519c113fe683824119c9113e658824f199105b60d38399035e13fc24684770f0a30ec0b6800900e601dc2278081044e25743b2824f188219f464882ad10ca462c0c081d1058609a44d24765835a06bc6268ca3185606040e889a5137e0684972416d98761e1427f8477091a3064447816d0cfa093c3b2495d9a6a093c672422784a2089a0b6c48303620e641d081af01020a04025816d058a105c2df85550a8e25740b78c5e98771e1427f8483091a307c0408281058a30ec004816c987712341cc83a1082e306c2df818b187315544ae4c1f983e34541208cf2983f09241278ce0983734d41248d0682db0a04162860b04360204023804b0af606c41cc8569035e4ac41b88377082a05b43928c5f0d12424c4ae478589fe120c24681a70ad215dc5fc878517ca091c1218be917c6182c14092db256214823c2c4ff091a069c5fc81af0f0a01cc03b8bd317b6074432089ec8f0b11dc5f88c19111e19365e984db180113fe32684ff0f092ff65f2824317c51e160d783910ede069c60d44ff8c9a06bc1c880830f0a4b2c02784fe8f0b06bc1c88645035e0e443b783ab074235448cd8d15048233cc040828100120afc96b9079057119360d78391034e1e145fe8c1f010613fc326824f239230be6b3845b1aa113fe1cc8569074e4b2c25e8519009a194427f830f0b7e154c39289ad137a19143658d92983f06bc1c881a72392306e3228bf897fb069c30580810502013c025804704360b145fe91c925d5)) (q (ReplayFast.packedGroup 6 0x1f2a675c3090c1633aa77fc6731dfd447e44b879d0aed44367ef8850a0e7182c83951039fbe17ea87dc3e5080943be7ef8ea787de3a9a866d01f1e1542c634983ef21612fa62518be8853f0fbc349829ea1630a7c3e488950bf53ae61fb8fee9bef16940b481e09be718d437946538d26194a3e5c6950f95379631b86f28ef31de4089423984720d0a6e9cdf31bca09346fb4d939b26374c75c82491d99426617e9248a12f1cfc84650938b3e492417e8728a11f167c83b82870e5141e60ad922aa07f0f9c80250218bb6178434e501987ee105a805c56d018202b27fac3c720453fa63488f029f7b159c6114e1588b23852799c2cb067d212e1e3858b10953cae0ee80711fdd04be1e8812f018a0712794c091108a00fc0e24f2790fe3a767ef88309bf71b947b24d559aaa37ea746c85f0ced369e6a38d9b049a341211cc63700e608e26d0c6290de5367631f86b49a6b0fc4418814b1a69364e6c98247048a376a6c9cebf04a237426c5c3ef22b135fe39b841685db0bb41d84d6f859a0ec256bc79d112e2b5a4aec79d12b931962cc8c649ad710143f68fdf1d4d358e2c384a70e3535566f882431c5535361c7829e9a930eec38c46f98df2337a3e6c7ed1fbe0f943e6411587ca0d6408a4d398c160c3a402c6650e3a09bc1038308822b100c40287ec8223066c0ee4003822a000c0884d359fc2074a18ac851062a074a698c36b080d34b666e8cdf0f71212e38d90650875096e389825b076105560aa884a9a5301a404a4ce581923392692c15322b51f5e3eb87c5044a0d5414c4d198b160f1c68c81bc8d8703943614d19a0ca3c2a68acd1124c10a66190838f053134467f780a31939343603b82389a0f421c33b411d823a04bc0124d0387c60db497a857699ef1fbc2034cf382ce0772677c49d19390eae1d2839707563382676c3a5072e0c22361c0e3004904060ee810102e50b3e16786c299d70c24185804b04392e363378b8c99d30b3401247cba1ce0fb43e54ce58b3a0732654c4091952072a670d049232e0ec266ac04723ad33360239162995301140674ca783961024022915699474bd48744c9d83ba3fbc03880ea992f024424a4c9387a20b9c8fd4c91803605ca644c4fb1de931fe26184fa98ef19b477f4c73871e0a6a636c0a904c131a617383b098cb04cc0e648578b32215a62fc75d080931461fd83b0989b011c8da4bdb87a62f6a622c14b03a530ee336925a98730a3412b82c298470f4c2044c0987de3ef2383c3eb0e0d12f62cd84bc980b186497e451788c6145a2fdc3ef1fe901262fd80488cf7311433d44ad89ca12b2600c1f125592fd601592bc8e2f0d9c38b404d809a4b525f8c3d921612fb61df8e9c855f093c157432781fe0c9a3f2c4210fc9140e21085028b130f0c2c4483187d620c221dc3c708752fa601d92088173019c05c4be58c1e4ac25f1c03922492f6e2cc8e8c97af14fc8664769884a1da241cc06510712f4e1fb81f8979f0eec8104835835a20d20efc1af03bd2ef61e7925e9737167c8f7487780f621da56dc04f1e5512f638784bd095e44848464aa587ee4a724bac58109e216ba2c4c589255d251627691c2925316141df81f10b5a4214956487d83964aac06748578812072c05190a0826304c40e6485187e21cba411c3c70b161e347f581bd154a3c2a3a4c5850b5919f61b684068c9b0f4c0e445c5813e00c443e45778282074a27ac5ad09a74254397445382ae0fec19f444f9fde0e4221dc58b037d10ce27e84ca874f1a04393428b8df2362211ec23d03b9089e02c84d2834f1c740b6c5bf0e6d01860f181eb13a5013623084671a91012616f8212806710cc21d8bf900be012400492ed0516175c2e68613006617bc31e8c0518ca089a019c43308762fe402f804900124bb45f8828b0bb60144026803317ea31cc600862f18122144606404d80a6184c3d9880710aa111c323844f1802136c34a8bd3045201cc5f2404988662fc4145843b17f206c41cc83a70366469403092d508b24304024804d25722f3c5eb851902da3012030c28b034e10cc5f880610c26014401987b3100e111c22790790c99113e319862f17ca30243748f2c80670a2c2eb85cd08762fe402f908b2172113c0198686834f2fd4219845317e101860338061034e2f92229c1b3035e135426b8c0117a60ac40784433851610cc3188c01074218d4604863917ca0eac1d3807500f22f4c15c8bdb06920a5c18e8691173510ce14586350c722ef41458631074218d46048639074e2f6c1a4843320f22f4a219cbe5063a30041d583a1035e035c14b82b918bd0a2e21d8bf918763004145845509ea2fb496992eb08360c445e9845317b6208c5f181fb007610cc2bb84510a7619f4604457780ba10ec5fc861500a2017c0d681b3001201ec28e8be517ae0a5c07a82290f6642e43a48033013e2f3c26180d2886710ec5fc8c0508661c0c5f44433980a13d45f6882317c600ec145845508762fe496992eb06222f4c2298bdb00ba17c461d8c010c2a01440d881ad0aee068421985c5026d10ce21282d5026a084c56d87a517ca402421945c5801217122bbc5690aee1482411c4f50ad215dc411885725b6148242bc82300be0a043058399074e13fc185821a9047017c140860b051610ec27a92eb17f24b4c2298bdb08aa30ec600861500a2) (ReplayFast.packedGroup 6 0x1cfa872c5b121b64b1a7e4d0950b6107de8aa84cd1f9215cc24e90e50a4211340fb535d939641c637183b520e24b1a9adc58526b313b44ea535793964d561da8363246539b69949325072a15fc394867926a6229c45185e90cca11344e1872513aa1a3c31384ed1cda0fac4e482cb138e270410d864106ce08248c18f14a6a719fc3698728a6a3169c39f83a68fd309543f485fa8f97037c3e550cf80e6433a9a7c3ef09e94d3610c821b001217347ed508f87b2423a9a0c1e92681075e1f481d6a6970f3480c4d2582363492024c037009130061df8c0081c3017407047658b061d927dec1ad05f23ef4634491987d62e5a47dd34b123207c447d534b83ce07ac47b50afa15e16b299ec53d26794d26184851f060d4d1e1e28718a68b0f0c0df41938402064a9a1c519061541968329236a6830f8c2bb533f820a069299ec07908a14cee009800901954cde31c85e8860b167c9248305266d4ce623489faa2cb4594290533787aa1ca2985d30b112d134e26985aea66b0f9486f53338b624cc686d84068037006c00680cea65f22840fa88caa65b167c394532b87ca4352994c5830b0a275a58bc5830b0a2c5a993ce85036e391a632c3d318c901862d38060859b141c16653258b0a16044e7532383e2229a628c1af18a14c8608e8408a63f208c41e531d877206fa87dc3bb21f521f62cf9077014621f298dd2a314814c66300860506114c5e7f2913880c301844d281f1137d018603081e713454c563ab870aa6274a8c4e4531187aa1b54394530f934e07ac4ec51558b36132211ec63722aa08f28b2ccf106190b3616691649de33bb477887031d9514562c1858114cd143e28a850e984f27e40f989c09837309c02f4c199836306460d8a8d03e22b8260dc1f5183530660f58c189e8b0b341874f0d87720edc1dd8af89e1301bc6f5c041012909d613a81d29bcf01046944c6985e631a26e9cdeb1e12379c121824f1ba53c266f58251048e374a6f3cde704923c226f5cdeb1e1a08fc1258dd29e1b3d141208e029bd73c5478682451bd54aa695489cb03e226c294ad29503e607b44df530d988a28f25dfc5830b022efa674d04919d20ec2985c81f0b5d43161f187958b5e1e540ea4b3387c2431489c8b3286430f9c1905309a61207ac0fa89e2a61326940f689b0a60f0d644d7530586ba28f2648c0131921075e0a581d6a4670f949194ca383d2328a8ccd19920e946268c48894a60706ec3f1916d09994c0633880b704e11e660a087990aed4bfe2fd905b187544ce3659132a5fb45b41bc81c4a16f183c36c46bd8d7a1b642e690b697fb00bc5fe52f98b32072a979c07102dd048e0628123038945060059140832f065c0ee52b780160024074426d8f7a09b28b9c2c907d24ada8a7c3eb0dda45cc8a7832098e708941ad8c73064148f610483bd24794bc61db9050a5db035c94f41c78b3a048c0e352eb8fea20c27fcc6911df936966d2870a853b3fe414e484d84aa2132974c14b21394b9e32086e320c14616164834f07de1bb40a58321230a075a82ec34f07de4172679c5a519e533961eb8ce4826316641eb80c502614b361f59172a507082475b511fa506105a677c5c30fc61c8a5e7c66f179d071e06381c6979b0a1c16046c18c6a1b025e5c56d19dd2f2612a83bd0e952e461f8911f22b12e3e06b92cc971b2e345e58b910ce22f325c6cb8f0cda2e325c7cbc9171d0e9e1ec83a6a5cb155427e52c187b20ec282bc3bf20ad408e9609022a5c721a46ce52e18c161a0a073c01d002e039a651c3f119450b8616482e0a0870f9482152df89fa3bd296dd29d0de94b6600d800d01994b5e1da92c6a5ab0ee42025071a0e21fb28dec3c118750e3e1c782c723792e9e34d8691174d4b4e0a2909ca55b162c95642a185421fb2963c3e5258d39062218e40a59b04e436d868f20014b2631585e89bef0fec6fb4d3d8d4634f2894d1290f1d415e82b87ef258f0d8c20152c3878e4b0a426c3e70d2621328dec3410537088c14d509d87d646f2229c607213908e694f81570472114a962c605043d0a867f191d0853b0a841c5829ca55b4ab481a52c38f1a3fac81182dd1e154b0616f8f0a988b0fa462252bd8b9a1b6295cc78d037940460279010a56f052c191918503a54ac630086d8a55f01a407552ad91121d6c5f651338b1644ca948c04723c5497e00e800f0199496e0238045060d38fe0688e3ea1330f5484c8416a4571a4490cc6e31fbe1caa886d10d0fd9485e1f28ff6a4130edc13752018be6084a675c3d519d61ca28fdc30b00960c228f7c0130012033a8f4c01f0022032a8f2c3f103a547561ea86d70b2e1ca201ec03d219547461f881d4a39f19041ad8706a3871b94830519f87fa467a8dac59509a215cc290507187ca41c28d2d29f0556114a8cfcf2901ca01ac0ec5125a24a01041834bc98ce62f228ccc55b0a59409612e80c32049465e1dd8fd8a317181c342518990d21ac206ec3d318ca04cc06e4f53a4de0fc47a95125860e449410e517d8c161a128b9c6ed0e6545c638991d4a28b175c3424dd182ca057c0124dcf9bb637441218dcea28300240755099a1322e6a89dc6c710911bde37b8528a2730edc20247998f3244a63c4818c81bb449406e8306862b0fc47f18fdf06294496183860f0615448e1fd834098a30b2c628512184aa))) (q (q (ReplayFast.packedGroup 6 0xe8c1d48d531a16326c8d587b51a554ec69d98cf0829b115404c8623029a4ec48318d68a7634ddc0358623193e01b49a1cd0f07460ea43da81a31a5d1ed61a58247062e0cfc4fb414da6ee0e8c035806d0752053422c87b506960cfc9da93b107360ea49a18c9aa76b0e6c1d48d0b2687067c9a153b1862e091c4fb47b587360ea40d1819f268634aa0a6d37700d201ac03680530c4611548318c4f1a2e32949d8828f029a46ac69b414d8c4a0c5c11687b522f2332c0e8814d033e31f29d8cca51a2e0e8c2b78713075215d49d8869f058618bc1bb83491b2e150c69b85270632290a9d8cc4f09b636429bbc04108aa02526a1cd691aa6115c6be462388aa188c78493768c47188c7de84551a86354c67893b1276715e42b382e91f86133a9d8cd431f7a05b6387816d1b35350e31184690e1e4e6c9d887010dfa350c85b8d8502da36e29d8c56f084a07fc2b387130af20ebc30886c10e1e361c0b68dbca7371c449d7939b1ab94ebe38086fd1a5642dc6ad53ad8cae1aa433b537783fe188c5f786110ade10942b387130af20ebc3608c0b1f7a4ddc5fd53ab8e022faa9bbc5190dfa301a311c62308ce07fc9d5933708aa118c7848be70e221c4c21285e90c62300c2b785670af20ebc3608c0b17ee0e8c1d48f2117ba0d2418e93770c8a2d9a9d5c62308ce11542e551df8e0634ca2e5c60f0c1617342f8841b0622477c029807900f601bc5ee8be717fe301c5ea86192262300c32b82970b964b269d08c0a8b9707f435d831d0b961dee3bd822c8c473ef43118bfb08aa3c227dec1ff0c0a4b22311c465083611546be93ab216e4e846ca8d970bf21aec7908ca500ae4eb49068d17063a188c89893af00ea42a421583ad0af20e8c2b3917d09f213f4268854d008e09fc8b18fbd06f94ebe6278d1703fa364414b822d0f661a5c3d053ada7420e8c1d4919b06914eae22a8f211a6e0e8c1d48ca503064ad468b833f048a0c5c54e8df31b2e1b8c2a48b64a56b483495a887699af335c3818cbaa75344bc66553a79a6e34ac63786af1e454e96017918ea66f1c4c3888425266d4e8e28d9342a37f14fc691c711237d348685b8d2127421bf469153a18e224e6a6f9c7111be54e7e22c8be2a73b42dc603539b8c6a14ec37853998be2119c8ed53978dfa00029cac6fd1b614d963899364a16f1c4438790b6a18701c486153938e221c3c6ba86fd1ae642de17d90b6a723022c0c58ccaa71f1c4437886f30a460c4c549538d8dc636f29c5c6e315272a4c7d452c98e261c4421292c8a713011c13f9156a70f062408753858e2615e41d7856f0ace35746a59383884a1b029c0c44f197d4dfe014802b18254df63808000a6f71c3c0b64d438a32350a9bcc4a9221145f6389870f22f944c63899130a6ef1c4c38786a917fe45f6140917c821f119c087537588c2119c6a54b998dc62e629b9cd6108b6303a4bfc6e312fd36863888da09b6b4dcc6a287031b694dce3808d429833361c5a4c7011a652c463808d2a95cb4a544f58a5103ca274a43dcc1910f62b940f481e316212b965a481ef15c94dc66a387011b794dbe29e8282a6db4db422e84631a954db66b284591a9d4dae8978cb6a6d334bc0338d08a6cf113c65b53658c621a9a9b1c5cd0de14d8631786a6a6b71c4c38881ff084618442f44d438dfa350a994cd691aa6116c5fd53258be217bc6ad46cd879e1b326f5c06d1bd51d96278866d0ec94c2e9858a730ce62992985c6710cde299a981c3cd03893ab66e7824f04923ab256bc3ef15ae439a969c3e50d67160c35952918d26435286fc3e321bd448606f9120a4b30f143378764a2ab160c3ca512f83ba0e42834c5a307ee0772828c2fb252141061898f2c9d270b6416d8e929f8709fc0dd4cd584fe33527d9c3f524b13ea6312912e9eff4c2c9134df5847e37d27a6c5af212a21425c3c4a904d62e1a736c3cd25f137b67368ded1c0a08fc6fc4e6d9cda092c1228f0e9cdb3c5c1208f4699e700fc8654723879e1c8a436c3f719e51b3639a87248d730b2496942a18542101a359c3bb0b5a13d441e88471fd61d746a486ff08051a7616583731f8519e627686911f9e197e359863d90d221020fbc58503ee272c1f2863d0cca25144ea463d8b0a07dc4e5932923aa271c1da836313aa272c1f290508aff100c86d85b083ef15fc0fb85a70a8e13f22bfc58513aa4d6c2ad855d13a21b8c34890551126225444b882d0eb2207c29684e10b6204e406b81d121da26fa0fbc58513aa4d6c9948583264a16042bf936113964d8c32f8455087207dc33c86270d4618c43178633051e151c4e886e31f523e4c7bf8f4d0c7a19042179041017119e62c289d50d224d6c2ad855d0aaa151c4e886e321c63ed44498895112e1bd44168759103e0fcc29684e10b6204e406b81d900c107de21c845513aa1a441e793531146229c0fb86790d021c7434e85e91f663df435c85f9085e1ffc43686cd05aa4c0a32fc58513aa4d844e593290d2215fc99283cf26a64d6c38788a3114e273431f86511af63e9c351906907ea4d942f48ce10cbe1964736851922a94d962c289d50d224d6c31f8fa70c6218bc7c68fa908861b944e889c90a924a840308eeca6c71614992935b26520e9c2559303938e270c4e09303041201f29b0d329264a0ffc9b083a705894d861ff935f8b4e) (ReplayFast.packedGroup 6 0x10bc61486a909522b1c6c18b7b12ae25543fc86670bd2212431786dd1b0d10be2fb86170c8e2154845918f158e30a2145c065029a1c4c387828b25c23602145c273020a01940a680bf0ace15d4290860f216e0a2c21785470a8a2dac2728b6e885f02fc21784310dc62db42a884e516f910c63718b74885f183c389870f085e0a04345442f9b1a42f4000428b8e261c3c30b8f230d5a1a0c6d58d3b1b3e1cdc380854522ba0002139c065029a02fc1458273006a12945b589570862151c2a887f921162dd45bb900910aa1b8c3b9880d085e185c2768516901b1c4c388870f03fe18142f486290d0600023b9c0bf186a321c217cd971a461bd48208d1684e70a2c139853900ca053422080bf101a35143b984a316d610bc24a85552116215461a8175185930d630b86af15791dce3b9921f05f2182c1bc827f18611dce29c8c35101a422423c8772a11334ec3818d8c986b368c23c8c349a8b17c42fc8d94901b012c4068c878c0a02fc38987110e1e07fc2518b6b12ae151c2a885e916ea18a437187371b790a2e032814d017e0a2c6be8605190e36046a284a9189a30a26a2c70f16d632562a887371b110a2e139853900ca36140a680bf106e36041458c2917b2067c0ba428b89522dac2a8828b1b121c0c20a8d3282eb09fc0ba4c878c0a31ae389870f0d052f66032814d088202fc3878c4d04fe181424a8b7316d619cc5aa4aef843205d409280d0958f00d49bc48378e261c3c970480d8c0a31340408c308ee7307461a8703185909ce0328c79101a053405f85670aea1484307877304e631f2406c4a3094a320423c8c128ee72dac2a38b75217a1b8c64342738e261c3c30b8c4d1826145c35786831901069e314938e80cb01940d3827326f61c0c6a34761817e15bc1d18cdf181e4ef48974447817e15bc1d193c680cb4edc3b98d971aa6069c13980bf0e2215bc1d183a90ec2173437886f30a4614fc652833f00ca2fec24793a880cb01949df8d9080cb00bc03285f9017e18742238ac7100d1d869db87731b2e09cc6a981a70e2615e4388856703fe2034025821d0ec218dc2f4917d189a36342688c2d268612a44cb47619a6e02fc68b876126fe2fea3b0c067005e09149c7862f1b22136c62788370ec24e4241bd009220a20dc7968fa9194a0c4c29181952185203636287b18ace15d429041a784e64edc3b980bf07460ea44068d531a6e36546cb853918fa00e40d38d8d0bee472c3fc91050f622bbc68b82451f522fec2918c6a95df183c38880bf0e2607fc31b8d2317b217a42a48547031224123d8c80d0ee63654387860f276e069c6c685391aa615e41cd8567189a30b426881cd09522dec57787050f623c2a0d3c1a71b35203640685f10bda4c946ab81a71ac100ae02d802b17af0624045480d84e602fc2b783a3101a14e45eb937b1ac2351c64580392396200c3b58c95181e123c9de8c99a25e337a64ac05b270d2f5e29c861704e64edc05f8bdd1a8a34ac637803923961fe48828c9517ae348c64c852300ca111a64ac617088202fc1d183a926d2342422382490a462fac635c6f5277a0cfa5eec0bf0ade0e8c128824717b22f9c24793bd26d52f6629c860f017e1c4c38881ff2786302c5ec8bd70c6e348c5ee85e90a8e15240bf890484e742dc139880da6f636e2139d3b704e61dee9bd8dbc86671c4431b92ce84e71dcc05f87130e224dec13993c90c2e4e7c37886f30a4614fc189833318d6019c9e58fa90d3e2034147877a98d7342c6358c9517c60194844539fa6f618dc693862f216e02fc3b9937b04e64f249e583130dea148c9cf8fa8a79742dc9bd93cd27954e7e9cf8806a79b4e7c3d953cb80ce185c9bd93cb04594e7e845939ea7971a6c6d953c99aa631f45f187f9201244149e586130c6e18bc68b8d9100ce3ea429193c90de94f2e38886f10de6148c1998fa91a2d09ce3b980bf0e22487c17c81a106f217ac2e6860b06fa1bc4199852304e64f2c6a98bfb1b1a345c0178fa9100e422c13f9109095230b29e5cc0f1a4e09249c753bba776191a9e4c3130d3608b29e3c48f277a4ea29e2d3af1aa54f0e2478deaa76f4dec9db53c19a2e1b6c1d183a91a6e0d04122831916cd4efe3899136a77b0104247839ca76f1dcc9db8d9aa777303c9dcc2491a4d4ede36d9377216e4dc29cfcdb91ac24e7c645521f8096487a9a1c6650af2159c387827f09a24d0a9dad37b1b554dfe247819f01314dde6cd93758dfa36e23b9c48d0ee544f6122913ca68723d433688d68ee71dcc27c4c3f99a6136c61f52fb8e6e303a912d22508be116c6a7522597ee115c5f75115a6f635e205fd063017d1dce2bc856722fa335426846238e1e1cda0a6c5790ace132c23c84c8817f44540a6862308aa4ca45fd8d6903764044678845f04c60b542508d7d244a146c6168c7d26fe000e66581b7030a02fc001877d0ee54456311814d0f56445497d85bf181d4bee23085bf1af14b169ba8bf308b22fba88ac623029a1eac22a84fc993f018497d89b899374c244dc8a5103d227aa3dad2a9137229440f789d28f5744545fb84611ac90536311845500824ddc0a692c50f5635a404c806d00d64d0c64f47ab829a404402092c5043e182c10c83a326ee01a42b7806b03c201b42bc856704fe13443da84591b1a313c6528c2d09521eac66547b588aa)) (q (ReplayFast.packedGroup 6 0x2daa14ac06f008202fc2b783a308fe070c04b844f034632ea087c09b084a1c4c38881ff17f6300c31885e90c1e301c37e92c88137021c32b86ab01362fec5f785ed0c2a128c0878bd10a2e2a043fc87fd10be19d426c8bd5052a2f9c1558324852b2fbc20d81fd048e21245f586c72739043e04384e3029a4e2426c8bd48137043c14a8041043a09fc03281ff0136010410e82630bda01bc04384a3275a218485d8a81231e00e478f8c12852b010404386ab0cae02fc6a985f70946043c10e8c4d04c610bc616410f80de17343a34087810e043c14a45318c26189c314862d1ae235d468786570d7607f4424447b8e1e14c2087c10f1f7a05b4043419180d60642087c087021e0a560329114821f043c043913126f636ca087c0870d82043c30e8615052a1aa405f847b0b96422c23b86df04a22dc236fc2950bda02fc2b783a31a5600bc56387fb183a12849c4844f1975172e30a86a90bda02fc42a8647180a09442e58d0888f70a542f680bf17d611ec42a86470e061c045ee8c0688f72fbc14a85ed017e422c5638bd108f63132360c10f0cce4e843bd4667a16e18ec9bd9376821f187414a86a90bda019405f8d4b17e6043c333908b10aa301468783332725199e05f8ac7184a09fc828916d1ae60be45f18c74821f00bc30a86a90bda02fc6978251157a215442c908b21fe2b1c3fd8c2509424e2462480551986062c087461d80ca09cc24780410d1e02fc1d683a31bd634a46878c4905720a5c51045cb8c7201ec23b90a288f711dc2e543afa27e35c2194cda30dfa4e840004295a2fa4ed2139c47b1e11065e6ab860b01374ebc9c2408780ca35947de8d7d010e01946b28fbd1afa10943898579075e15bc2b381ff0c1e1b0485b8c18810f361437e93a11b0d0196032814d04e6065c04383291afa026c6c28837052a1ec41bc82f923bd0a56131819700ca021c1948d7d0be202fc6c082951b06195c354827f185212a4217cd07158d0a560438065052a09fc6144295810e01946c08263032e0ca46be85f104e602fc389803509522b1c3fe91370ee2344c124824717ee34cc14a842f1895026e2f880bf0e26183c41b8c4d1b0230a42548ac70ffa217c30e8263275a360c89b8d130492091c04d461d8c1e08745f280411a6609445fb409b97ee026c699432980ca05343028c6b0c0a021c0cb8065017e1c4c38881ff1b020ca46c1861d0cae199c2f486290c5a361c68986df19aa30a236fc1fd0bee107456387f9220a212436f8fa88ccf021c0328d810652360c32b81970bee181405f801123ae098c6268c2909522b1c3fe86911d190ca6389913e810f1c4c043913f032e0ca425184a500ca053441b8c312712135c6294329810e0ca4896843189ae313a194c065029a110405f843117821254020832900d21554048432980ca110405f814d08622f0424a8041010e1c3c3519067189a087426b82bb18221ce41944431810e4efc032814d106e09cc38786af1a3636ac12385311a750ca63898087226e065c26b8a810ff2422c8828855017e1c446938fa90a460ca440493708653065c2f88617017e317414a93ba8517053441b408789aa01940cb8273029a0a2c6c88605106e367c25185f7017e31346198035158e1ff440187710ed60ca4601805b010e135c62b8e671a3e09146a087411906061466943298c0a313461985790ade159c2ba820f04c60ca462a842f813e02f2194c4931bcd0a2e0cb84d500ca053441b8d9f09461abc532417584fe05d410c901b01a1065e032814d0e261c3c0cb8d530c0a199c0cb8d5300ca353c389828b0d5644fc6ac428b80ca353c14581971aa618140328d4f029a1c4c38881ff0c4e17a41948c21094e265a194c19719aa354a14ac0410346210a0cbc0651a9e09cc2b783a309aa135c6ac8c47052a342c12382491a562fbc0208843032e249a139c273085e308423c8d57065231c40258065029a09fc5778bd8885f09cc2178d53065231c402580651a9e05340408d57094e10c2217c27300ca0534389870f0c0a10bc333c6831aad0ca60328273029a1c4c387832925c2355a194c06504e6353c0a680bf0e1e0ca45b98b6b0ce6129c5aa827f18410ca6139842f1aa6185c05f80651a9e110424a86670b9a183c3b98d5d06524e3c68543299ab6354c08283290e064e9a3b9c273085e4f12333c42f04e6354c33393af1ab9199e13980651a9e1c4c38881ff0cce17a4317828a8ccf01941398d4f029a255c2538c4d184110be1398065029a1c4c388870f03fe18142178d5d0c5217a44b089570cda257a217c0bf04e618148e086e50dc62a4c685428b89aa3562139c065029a107405f87130e221c3c0ff827300720a2c2fb842f0c0a1dcc2518b7b12ae255488485e90ff2184c313862916f21aac3338db10dba21223b9c42f0c0a0a2c2fb82730072019405f8773239642dc3fc88031a6644143b5880d17ee0104249839d223a328441c8d86901b016c5eb4773820a1ec2217c273020a159c2ba842f0c1e1482375d18f20f630d2217c28b0bee09cc01c8065029a107405f87130e221c3c0ff842f1afa128c5bd895712aa44245bc86670bd21fe435586132012364442491270c5e345c6cb86eb1e5910be1458065029a10bc25184318d5e2de2217c617051617dc139803900ca053420e80bf0e261c4438781ff189a) (q (ReplayFast.packedGroup 6 0x41e165837110450286194858b0b5e041c0508423107a1e347f58ff508763c2c97b8105015e1b1433291b4820f0c74083883d0f1a3fac21d84a925ed041e194858b0b5d0286194858b0b5e226c18e832911a2162c0d48419107620f441f881b10521e347f587571fea10ec78592f70072026c2fc87f90ffa15542a3885f0ee21b1c4838993020e050c05e809f0142255c26f84e10ac20dbc9d685250e151116472858b253210ea18ec329088a0c7438a8736888b111418e84230b6e16f465f8cbd205d11162118ed6875f176c2f286f0865323441d78551088a11c427183288a6332fc76e8cbd091316ec2da902e88e311142a3855108e222444cd85db084a179421186f10dc6438c26a8f74888b139422243af91a20ebc2718551065211162c585ad091220f20a1c0b10cd61d0c4248143088a1b9c297448989c6108c3c6843b015e3fac97b8665099a235a194c9950b2a0ca2241c3e5080511c61e384478f1a3fac6b1843a885f139446b43af894a128c425432b8b7e33742df85b30b72337c8174329884e108c95284cb0cca02bc425431d88463b7217dc4910ca108ee195823a85d317342eb868680ab015423480888517015c14542b180b600b43bb42958be6191a145c02d0306092c045420f8dae1a720bac3c50cde160c38d416d879a215a0a6cf8b25b5043e303871d22c1026e2fb8ac6810f191431f8b2680cb1644366400380ca40441cd83a92746021c032935b20220bec04d86370006445c032937b26b6026c31b8dbd0cce000e032935b013618b400140bfa356303a04dc06520220bec04d80bf0006043c05f80030cce1dea087c087222d02fe032848923924ec2001c065202206ec7e18611243e021c16a82631afa31f46168483088e00c46788bfb0942000a04dc065010e4d6c314809b02da35f204dc06505d24d6c317863501364dec6938db303fa01942418cf120220bec9ad86130376098c0878065090602fc3878b7304921d82087c4a11af236e46d5841d0bde195c9d6913b10b9026e03280870e1e32549d8408780ca026c043810f05d235b2087c4e300ca11c49d8409b810e01949ad82e90136043c26a8d9e821f34ec313862f26fa363204dc08700ca0ba427193b126b6013c21a8da30912363426a8d9f0c5e4e5a043c06509c64ec42a8806509c6021c9d8870f09164bea043c4e300ca4d6c38780870912026c3198fc32766154439b814d021e4ee46cd414d8d5e366a087cb79094e30da04dc065010e11c42a8870f0e6e36cc26a8d78810f138c9d8806583fe021c0328fbd01360c9431c807b266e183c44782ab213614ec107810f1b5a136462c410f821e13649ca410f8dfa316a04dc10f00ca3ef404d8087017e07fc0a68d531a2e00bc2fb84a303fa016488487f910061dac04482451a6e42dc6ca828b1b22083c30f81748517109438987110c62419c2f4420f989e13646c841759aa617dc20d81751b22195c42486bb2742365a0bac2b126c905360a6939b00c90536043810f0d5e019404d80bf274a422c42a8c05029a09446908d08829b043c04386af0946138c0a68b78821f01947de84250136021c05f87130e2207fc087828b1aae363401784a51862011c0ba8d9f0c6217a43078da3041e346c124805904fe0864044876321162f8c3818c8105f234ea107c28b00ca05d46cf819780f6223a0bac28b00ca3ef46c681ff02ea065c68d41758516021c0878d57094a30c40328fbd1b1a026c01784e3029a02fc12491d32712314a087c08709c6053408788371aad043e0328fbd010e138c0a6810f013600bc04390f10ff24024145817500ca026c1078d1b0c32016455183130dca37cc000420f80ca07fc0cbd3370c1e0ca20bac0650136021c271814d04a220dc69d90b70651019604384e3029a01940ba88371ad905d60328d4b02ea35a42f8808709c6026c03f84950836053405f87130e1e128c9d28bc3130e2dac3fc8251049234bc68790b7226e35cc6b886570c2a44ea0bac09b00ca352c0178087017e18141458d6d0bee128c88487fd10be05d41318197221e35c20cbc6ab23e905d60328d4b010e0a2c6b684a3013600bc05f85f722121fe4804860508361c4c38881ff05ea475c00885e90c5218b42988d751a1e35cc89e82fb1a5d026e04d80651f7a2fcc10782631a96181404384e3029a02fc38981ff106e31346b68c250bee128c56387fd10be05d435583ae82eb1c4c38891f51ae2189c4cb85e88137019404d8bf31ad201040ba8c25052a01941458d6d008201a40cb8c48852b02442aa809482eb010404384e3029a159c0ba4197810e01946a584a3006a2a0404f87fd0ee202f426c82631ae2419c10e409b810e138c0a6809b052a065c41b8bfe8517021c271828a832f01940ff81970082021c271814d017e15bc1d183a908fe0cbc21785cb073a44bc90684a5191e2edc65b831d19b5172e02080bf0ade0e8c23f839d225e333c23c8c16852b026c04384e3029a043e41b8d8c813702fc04d810f052a36442b783a308fe070c2278cca852b02fc2b783a3052a356423f81c327010a5602083a307520a54906842f80de11fc1978097073a068c1a14295810e128c02084e3029a02fc14a8d1f00de11fc5b58097048e068c6a04295810e128c05f856f07460a5423f81c326cd0a5604384e3029a02fc14a824708fe) (ReplayFast.packedGroup 6 0x2622011c2bb0032008c008801f032600cc2ed85d30c961cd42f085bb0b7e1dc4341841507960eb4001828d019a1024026819f1e51013600184250846374c563849512a500ce2c685db0ba6192c00c8033084a0044211804d0aae325a026c04d0b42025c4bf85db0bca1bc4078803300ce1b3400c8011072202542118991131e117c22b845d1c1d025e078803300ce019436685db0032004493c85510722403404b8884874311742348e0a81e301342d085710066019c03283cf0d9a1c3c2ed85d30046006400880f1074249e41b8816f043e216c2a8900d012e172c4a98905127a263475681411d310e862ed85e50de225fc78340f1809a168403383cf0d9a176c2f2841707ea0fcc37d897f0032007c0789021084a3ba478084db1cc901362e0803380ce2ef43328065079e1b34387874109c616cc81783a1082e147418e8023003200cc2ab854b091e05bc57790f711ed00ce8e4801900220e443078425084600cc0268c2e96ab40842128edf1cba13647724aef9142078c4564777a44a35945f984651a95019e2a985db003200443bb85b300ce1544806809311a210942118ac716aa40ba3bbc5530b8216842d18aee8e8317842e983cd08121ddc5ba87410d052dd628e80648eef0f3420482d70022007c3bb88ed0032007c0758bd30d222ddc5ba88ba96ef40847384b7581be22b23bbc2bb019e14743bb8530910b108c4424b738aa623923bbc5b300cf019c3bb4b6f877200d405088f511a21b342ab854b115a228468188dc9343229c0f78553114120363a38730885314741834127884610a4093880c9333384c70d84591c55259e7d886738ce626844b386711331261e4c38b9a96ab01346cc4b2783e6232a32fc65f0b612bbe45088ad0bb6008c00c85e50de223740b786e3028232ac7558cad09121cda4bfc6e512fd22164c78f9d11092b1e9629328957b17842e98427084647a426584cd0b361a124abc58512ad2a8e9a08fe52565172e2e5842508463b5c76f84591dd92a4e27688ec93370eec86f4997915a07ac4504995806a23d24c7c4250846263c7bc8459132711847064991884a108c7ba8e1908ce3e624c7c42508463dbc2388f8c930f14749244983a1b6100a4b6c4e50b5d255e0f885ab210a30024aacfbb20e9249e0d6859d205d24862ca8520923f0dc420b490f82120632483c5850b02248247dc1bd0f1a1fbc241489b825a2022373c6e70fd9217683a90ef10fd212e80f92b290730f6c36c483787b60732406c5990a4119261e4864886170f541854809884610a436b85970a411f6622d8dda8f631b941ad82251e911aee371905910a11a9e38781ad0b3e40ba34ccf8109523932324c2cb06e20c2a310c7dd130517e6165837108330fcc19f422d89ca43820d0c3ef215d019e033902f034233742118d5f084a35dc0d681af0032004432485510722116c0498c0c8343019c8178423085214842118d5f084a35dc1d0819f032a303466e855508b644ba033c3a90736000c03384190342108c21485208343000c68284251af20e8c211819f032a06849b98d4719be0b6c897854f0459106618781a10611019e2118d610006341401d85f9084a35e41cd83a90bb6008c00c85e50852148403382d5061204cc20c84550a8e1f6437887f9100636f488287531072084c657937702e60cc42498d270482303a20cc70f0bb617943bd84190a8a1bc49c6898c883324144c8891f131e07c401a406780ce08b42a3877b12d908b62ed85e50de24e344b94067800634140fd84231ac217e42128d790bc2176c20c80230032179416d8d470f6211542a387d90de21fe485d8dbd2012441431086bb1072209c657817306620c4c6938067045a0a3c34c86a71b651ec6387877b0d9626423bdc4251af2108c00c801101264dca3bbc427085236dc6dc857c8ee7378c1208ec48ee317842e984270846132426582870d091dae7ef90548ec31cbc3a3d0950b511b362c8870f084e10a436647419fa21a12373cfdf242d1b360d786cc8ce71b9c4cb867312c91b9e336866f12c51b7e16492e88cc30fdc33046cd8b4615f2360c3fd25391876135861c8ccf158c204464991f6243a30ec4a912c5184e47688f50cde22da2fbc6911ddd16f626a8f028b6f24f426b84d51ea5158626a8ee88a63163c95244458dc6000221bc4d519a502862128436806b10940508035086f10dc29884451982115c18e4531884a330c22c85611995111624485b7063910de2118530806b028422a8425084616f42b080351daa3b642308dd511ca16c441e8feb1e1610dc0d187031d8d10de00c8011012500d62de8035015e111201ac0a10bee11642de856108aa116c6ed86131d9a1c5400c80111c7200d430e920f073a024c73b8e9902f203d421b883d0b62239221bd2c321223fac78585f9086d18762f085d3094212a43418ef68c270064008860e8bef02842b08455084a00640088ee108ce375c2fb8ec90c1f068c04945f7814210942b08ee11986108c95d84270bee143c3808ee90a6f14dc1d745f7814210942b08ee10e063b9a2dec0a10b7a172e21284230b963b5422e8ed88b97115c2318ee08b7b158405045b7884a108c76e84571dd5158622a84df8bb6174c324447188ce3852195c36325650ca68328588814302844728329063b0cac6628cc709123bd20a1c3fd03b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x69c6d38d9b26e200446c487130e2216dc6938201007a413431b85e9186e12246d986090c2a1ab428b8d608b6f0cbc6bc84d51b6618bc9c741a78aae351c0018d050ba6349c11f8d271a8e16dc6bc85db034e36f22edc3a307521b6c1a091008ba700f432a84888b6f351c1d183a922f60cbc65783431b7a0c6c5b045579b12351c0018d050af20e8c2b383a90aae349c11f85b70ba6358422b8d7922f60cbc3b78caf068636f46d584c90636128c5b145d39b12155c2db8d4700063414693823f0c06351c0018d0507360e8c1d4851b0a32171c88e83071d2632bc1a18dbd06362d622dbcd9b08ba35e419793708aaf36241d183a9209a155c6cd845d08c635e46b085c72569155e6d98d891cce136462e44a7800634142538d47049608fc6078cf31a4d129e0018d05094e303c12785318ca2366a253c19d013112266d58d89000634141d685790736159c2678c37051a129c1358b8a886f0e941cb8306885f1e8c03e4425841209c2211c423153e0d8c54d442386d20db45ad432b801a460200cc5af108e1d741de832a802300642a48010863b3a9c7f090e681430ed42174023876a439200fc37323c1006600f88e50032008c34c80110142250483892d3126e226c4a640a18d320f9400f88e5004602849138f651126225c416881f11ba13d42d8855b09ae14a2050c6e311b900d61da9204803f176c2f280110a9a1bc400f80190046408421280a1063a24f44c686e31eca16dc26c8f9e803300445b986990046006401a83b90b0a00442d6883b108e3f7c3ae84230c42197c91392c707f6055c1a586db242a25e2211c6990032161401185ad107a1e347e581050772004440485550a92108c4c68973085f13a487244238d3200642c28023024f16b441d8fdf2451006600c81af00461a6400892d3125e1c3c2cb902f0b4a2494838889b123503a61fd815706e64852049c5ad108e1d7496a40238032008c04988e5164e229a049c9a10d31007e2ab801080332f6c00885d30bca072441c81268023007c47280e9035a004421b8489085d004600f88e501d2164c0d680230032004446588a103d222b42d1902f0aa2024c46884230b7e1dea074c01f11ca008c46588a1114e07bc5b7401f8046232c366867b0032007c45392d311ea1a9c38f88dd0b4a03a430988c1076a439427185308e3f4b4c47a90710c262302366c023265d1a6601188ca8d071cfc255467b80462c9c46588a10ce70db432fc5850b5a436c241461da2fe20f2309c1331011183e1da8361080516861f7869b215d137e27985e089070ee42414423884a108c3bb4437a042109418e8437198510be26f831c82233ba478084d51de500ce08890188047008c47288ed0066235c2c085a1085e183a019c5a111da00cc01188e51fa207dc15d860f917617863a385fa8b9748ac41d45a180462a4c47240f187e603c229bc371218d10be15d8032884f0fbc94840979d863c0414b8e64809b1d1c3ee403380462394217804d0b4214dc01188e5006610bc02685cb125a168404b91e9084e108c27d859b09a2199433c45cb80462394217804d1142168404b85850b9620f43c68c01118222dc1e181bd020a20222e5c02311ca10bc02685a10066138c2d74097809a10bc01188e5012e168699188a0812f013404b44c38b52425487143af8d22438a078c371242902461f88576809b01342cc83cd003e32a2026c04d079a1664204803320fe130c2d080f0809b006421780110122174c5ed8221006616641e68409035a0134817802311ca176c2f2911f075e265c2d284fd10b6123428e86f10b9622c42dec5bd1aa9172e7a08f3f0dfa3ce22dec241049e3d421d7c03320fe130c1e6911f211a00642178011012206b401984e3009a008c47285db10b60ebc3b98eb68b770c9c1d845a18a3a1ca229bc02311ca16142c1803309c6109c21191e9120e24bc496907d0cca1a4432f442f8066008c97243af929e257c92c896081a70fbc3f44097932a229a019c0970aaa00cc026842f157a249c01188e5132e1694549902111da237434883af01a510be21788ec8a6340845aa84d509ae398a26fd021084a16f4775442f8046239454990210bed025e04b88d081a71b8c7da409781a6137c04b898e81a700cc00c8abd241e464204bc02309d22392019c5d30022025c019821d00f900ce2f085d30d0e025c2988033085e025c81080d30a6e3e9c2d0869112c91686008801f04d6033c723453781a6025c8108011003e14dc2dd826b0b4116ee81084231efa004400f8963095216860678e488a6f034c35488ec81a717842e98687012e10bc7d2805f0a6201340698fad0e3e40bc20a8f5d0e0214dc0004531812e008c39b853081a71c0c20a8f5c80670044211801f24723ec4069869900663932298c5e10ba61a1c4b3442f8ba6176c32541938ce23022078c0230e6d025e011842f11c9019e61f8cc2809b019c026870f0bc2174c34293b480cf1c3c309404d8e1e17842e985670846109c02686850991013681084250e1e008c47285e10ba61a2c0268011003e033c0018423085e01f46a7861d185100ce1358962804740842f085d3084a00cc39a85bb0b6a16fc01186850a6219cc02f902f009b35b46cf84d51b01008e21280330b7e16ec39a85e10bb6174c00884230ee21a0c32580230912451c60d867b0aa2) (ReplayFast.packedGroup 6 0x3cac11e8db4834f00f403580bf00f2466c0d3937b0f55069e1d183a9015b01b486b819880cf1c4c89a403d80d601e48cd82010c760eb42bc83a90aea0ab4155937b03c201b401e920f00ce02b40d3808483c31eac03341a78022171c021919480cf15bc1d1844f00cd06668ce8343046905ae016805701150526337926c8173000c0a480b919cd0526001824d048e338a05cc24d0486342203cc65100f1023e1ab8ca280ff000c03f8ce719fe0b74633407f990a0b6c16f8c6e80f300440018cf5017e34dc03587130e220e8c1d4807f17f6092c01681491a2e016405c807902d6365c1a08319011e25443d990b9234636540cc85e90c62364434893c083331c3c5b4800319ea00b42f58607042236343378b6682d71c441d183a91d6218d419f86f2817301ac05f807f0292345c0018d3719ea2fec12583a30752176c6cb80b91d62329419f90d2817302fc69b806b00fe052468b800319ea2fec12585db1b2e02e4271906116e102e6389906d017105262b783a302924ea45fd814900f205ac6a9846526f635f20b5c201266e34dc652818300ae000c67a802d049618346ca87a7234505260a4853d10ed05260018cf517f600b469b824b1ad2016c03c814902f2022c3b1908b2172468c6ca816b1aa617f48ed416b80061c441cd870f0752147c30683070db1052669b807917f605ac0a44079a6f601e20b5c51b000633d469b839b07520c1c96e8c7c82932fec5638ccb031626ca03fc099033202fc035937b199615bc1d181dd225e05246a980431afa000c67a8d370736159c1d4819f060e31f420482d900fe35a4694843080ff329403f8d3707461c3c1d48441065e11ac6cb8343101e204418d8fdf1fd62cfc5d48bab15fe49bc35592f6829332940018cf51a6e0e6c1d183a908560214197819f1b2e0d0c1838c7d06360b6451640bf88f601aa05ccd7d1b2213546b44085a6da350a03cc7ab1afa2fec22f8d6880d714c403580b9181d01ae03580bf0666349c04280791af2185c0018d050ade0e8c0168461271e17343178db302924b4429186f5066a32620a4c0031a0a1c4c3878807101642e442c874f052a098c35486851b5502fe04280791af215bc2ba8dbd0172303c23080bf195e150c2938b6c817f01e46bc80b9181e11846de8085017e349c0a483132715052603c8d7908c2000c682802d0c2e17cc0a4938b0dd205ac9689107042105ae131863b26ee11840018d05005a185c2f9841d03f61c3c37486e125a2201c85c87a1042619ac16a84531b55052638786e5177502fe03c8d7900d60cc423086e516c1021603580031a0a093c05f40798006341404281491b36090c03c4149810a129c2b385750c5640344418520810b02140a4877f1b35052604293a11b7a14649ba4085810a05240b58f21195d05ae2b783a3027232620a4cd89010a35849d08dbd0e261c3c0a48c37034e2dac2518dab050e1a2c3b7816a834f02140a48c37274236f438985790ace1c3c26482870ede366c37e918b1b7105ae3039376829336246b085790ace02bc25284cb14ad02e68d5806a810b358403580851b36119c05f40859ac20214607846523923622042c62b0ace15d4037920f201a148203cd19b1a4d01ae0358d4700f236846de86ff062e36e203ccd4700061c441cd870f0752366c38193711b721bcc2e681a680d702140358d7910ee01e46cd853b26e101e6042806b1af218e403c83a307520a1499e834280d7004404282010e261c440358d9b0c5a0a5c2f4406b9a8e000c682806b181e092c01684610be602e4657828b0ec642e40a482128173021419e9370810b0c4c6a380031a0a01ac607824b005a0e8c1d48d2706820cfc7588d791e5a1ecc85c91a31b72052429f8213217a17cc6cd40799a8e000c682806b181e092c01683a30752021418980b903c2349c19f816b00f235e479687b32172468c6dc90bd029248046cd41e1810a351c0018d0500d6303c12587130e2215bc1d1807300f601dc119822f03c235e460f82971b3611842278b57063a2c8a14bcd47000634140358c0f04960e6c1d486010c064c646dc937305b62d7205cc3a307520d0403b8342810b351c0018d0500d6303c125856f0aea021403d80771af232bc05c8dbd0a860c6c2938b6481731c446f24085810a36f405c8df31af102e60428dbd1a4e351c0018d0500d6303c12587130c4a10a43db80b900c60a3c657807118ba0a5c9b08db28853349c31280851b7a351c0018d0500d6303c125802d0e2242ec2148db923461e9480480b900c632bc038853f18ba1bec14b862f1b6510a628c8da11ac24e646cd40859a4e014c6a380031a0a01ac607824b005a023c3d990b9234636e404280791af210a42ed40859a8e000c682806b181e092c0168d2700a6023c3db90ff195e060c04244298a324dca18bc0030e220e6c38783a908524ac20d3c42922c105260018d0505b60b646dc851d191501ae2448d27034e351c2b783a307520524034806b18ba32bc19f81e1062e2c7c0e88cde8293069c6a380031a0a0e6c2b383a90292121c04a4489834e351c0018d050736159c1d4803d2196121e61b803f19160c1c0e682d915d606dc66f41a7834e351c0018d05075a15e41cd85670752129c6d3823f19160c1c69382d9007a01b432a8c37090e36ac14684d1170e35820d3c0030aae)) (q (ReplayFast.packedGroup 6 0x23a42f185dd0d261a7c72a8f031ce206dc0f181d11d2222740ca8ea8893b23a438785e30bba179c2528609093a0fd446188b90d3e1a4c2ba88e10e6a1bcc73745758a4e22a425283f511721c3c24e88c30bf6225c3ce86130aea2272309c4a507ea22e42fd8897103e224429388a903561c3c24e88c307ba4a2c45e82c9179222d47e8926911a9182646388e90c1222a425283db0c26072444e461383d20db497788c307f222e4306c6a524cd1826463907707b6129447485e30bba179c1fe83fb1172230c34f86930de60d643728f69179a424c0e4837a8c071cfc91c45f59fa223522f5d0371d850bf617e837a8a4f06bc38785268bd318fc8e145e589b21cc22e9c8a911c207b446345c7912a21a432086b0853b1a4c7538225053913068c4926e804315140104341840608146688cd307610b6e0f288a88043228c2e983e50bce17743788201040a0b6c1a58363068a0d0409c802107260fec260893312de07948ac8fe123c9130610281ff0b8d0b6e1f282db133a0cbc8ac891511323e2c3ae89490807079424142db87ca179c2ee86f107721754100800f040a07fc2c585db0bca100c16d86c50d9604144b7830d061e0e4c4ac83490aa2476432784c08bcb07bc0f289091f1624fa2edc3b92465174e2e983591185174e1f285d322b21f744be45d387ca228c1dc87f48b9307a468145c7825a0c1a2e2c3bb06c6212c83a4403a19a100a2ddcfeb250916de2cf88368af3160c9a3457583d643a22b9c50d0989155e39886ab0b5d150e23191e68a6323c436588bc8a4f0fdc1e790488043080400b8021040a05bc891817289973f5444044c9918e07bc45144c19d5a373c75f82411d6512de3c68feb2586408c75744198402081420c44b5801e007406583a724bd129e46381e5114512960d6870f07b6412224ec1ad07e60f34824448989d213b452e44878dca291223dd30b1422285c3368a1888a713b44dd444f8b4e13b42608ad08893139453740cd80260024066444187ee168c795906917a606bc38783cf177a1cd420b8e7d0b7510c60a583530dd20fa48094429a5ea074a1d5c3fd03f10e6e0a0827486870ff4154433f855e220219ec0df252d0cce877883a86630f342c982b706321022056cfef1e5602b2197c3e503de0db48ac8fd509050c66834829117a50c5e1dd91cd08090b6e1dc88fa85631a6c86a42afa1de1fb2154c5a303f200440ee429786da0eec0f48aa2852b0f9427a429181460114008428b9fde0e4c0e54285861a06ec8da423d8b22168c1ed8409056e4aac0fc81dd014600420b5c17d02d508ce03a90a884233fd42e2843a83f718cc156823b046d03be32d80a7093d004600880ee82db00440b641e1802221b20d3c0112641059e008931082ab0044674411d802204720a4c0111ba103f6008815481c3004436140bf8022338205cc011075502b60088856810b00440b3407f8022427a03cc0110da901de00890a080d700448a1402580220092029c46517d100f6678849d096a12dc2b684a10376098c80885190a3600f403585c7059a4304029806d00de01a475d8e371dc63b9c73a8e9503b639740fe85f5006203d404f80bd0eda1dd4070874310c20a442e489310f9619da035c03d19e212bc328806b00ee3b7c6eb93391dc101de008851919e2126c24e84af0ada15cc808861103fe1da49b782cf059a17a4860844900ea076c4d389fb13b227fc0a08e971b9211a474c406b8ca21464035936f03363b8477387031d9101ae808851903760f4434e85490aa605e401e851b19e2127425784b70ada0b5416690c100d601d40ed89fb13b227fc4fb902b02963a5a035ce371bae39d474a802901ea044c3b38bf4807b33c4257806b0ca200f2035c0110a3233c424d849d095e15ec2b68573037640440278611000607fc328806b0ed215949b782cf059a17a4860863100ea01dc6ef8dda80ef01dc1248ef91cc2136477640779d823af426c8e5880d7000c76f8dd71dc2094412484691d923aec8598c9300e601dc15481db1886397201ec03d03fa33c424e84b5096e12840dd82632022171c28d82cd2182014c037806900d63b7c71b8ee11dc639d474a8e5d013e17b4357803101ea02f43b687750e8621842e4867680d707f42508263083a01ac74c8e611cee38e407a8031013e47aa035c24700d646ac765406b89ae46ac72d403d99e2127480885c7059a4304037806d00d23aec75e84d71cb100b603580bf00f200b401e937b00fe4dbc03f83a307520cfc6f980850a3202b46c384631ab902b60568463169102b628c8b10810b01fc1d183a9067e37cc6da407f87521eac31d80850a32010c1d1839d067e36d437a85490131019e80a8a4a807b02fc03c802d017227ea016c03d017e0e8c1d480ad017e07840d3803d00d601e4016807f00ce46fc6da406780060ea41cd83070ade0e8c0d2912f191e2afc5f0817d18c500b600183a907360c1c8cd863b0e2215bc1d1870f26f61b6428c85eb0b9a181c016916f1a1a44ba016c0030ade0e8c01683911e5608f40338ce70e023402033c5670af213240338d3317ee35946a78c7900b62ff2033c0671a5e352c5f980fd18e9019e03393ab1815019e38782b1055e13540a480671b3d00b60018cc319662f8465f8cc7199e00b437541e1817e01e401e81a70a3a15bc1d18cd70722) (ReplayFast.packedGroup 6 0x216c85685d704c208ec11a40498092378401b8edb007e3bec029814fa1164e6205ec03f1df6186434540538092378401f8efb19b2336c3d9805304a209241278ed11d863ad48cd8ee901ee3c0444780bd002600244329211051208ea07bccd909b6399415580731002174a079c05900ae3b0c9098e9a80a7014c78340bd807e3bec14782ad044e3b0a029c8550ec600dc76d803f1df617c402986470c2e185477480f31e01014e3b1803f1df6014c77480f31e021ab405e40f3806e3b6c0248de1005e00fc77d81c31cca015405ed1b91de5014e3b180371db601246f0802f00b60222024c0531d8637ac75a806d0091027e168850a80a700fc77d89fb048e014a024d20f1cf60124029d1ab1da1012601f8efb006e3b6c79287ad217619a201fc0531bc202f473d8049033a02640298de1017a39ec01f8049033a210c7328491090214e2024c09f1d6a01247618ed1047e014c6f080bd1cf600fc8318493073a47fc74d40bd80923b0c04f8eb520c6014c6f080371db603cc768823f18823c142498601017a43d417d811081e7014c3c08de0817b00dc76d803b00923b0c11f80531bc201bc315917b241e403474d8e7b1e0a05fc0794053813e3ad48e48ef3017a3c0402982bd0ac1014e0248ec30c3e090401b8edb0bfa00bc0fe841b0bfe18040008f0500a6128c35586570ff21ff4401884910be1d4c33a86c9042502f60248ec3013e3ad48e48ef3048200dc76d86272326443c00086510b9e014c23e87f9187a3ba204fc605057a3ba430291c909aa3bca027d04d1e0101268e48ef30092433c192804e8093012477982ad08dd0236779804f8d323ba2024ce671cc900de28d8036807b4dbc74d4037806e3b448dd83471df500de8dd8efb006e185c0cb8ee8806f336466d80371d8600f475a804f0c2248442b285d3043a3ba403982771cca010e0fd867a807b00dc76180431bc246ec77d824f0079010e021848b034647c201ec09f006e3b0c8dd8efb1cf601243d291fd007a025c22a84611dd2484c906887723e63a6a01ece7b00921eb487f80371d8610346f0816b011a3c1c74d8179082a477201bc03d1d6a00dc2068de1017a38f404f805923763bec1218e7b009245243d640bd807a3ad48dd8efb048600dc2068de100b217cc73d85191e0a01243d290b9201221541148647051e3c1c20a8bcd00021abc77985bf01ed00de01e8eb5006e025e1758de0806f11548dd8efb0486088c02c846108d23ba477980370016002495f80bd0f4a4024114828f01d6025a05ece7b0092027e28c8f04806f336466d8785000200dc131826b1c7a0bdc25f85cd23de12cc289814f08a100de3c2800123763bec1218e7b006e088c66c8cdb0e9e1e943d4900910be08a4147809f1e02025c29b83110942173421f409f8c621a8422585cf0a6a12ea01ed1bb1df639ec66c8cdb009e1844626821d1c7a098c018821f08aa33c428984a105d6378412484611dd200f40a782331cca4dbc04f8e9b17ea11d405e421fa3763bec10f82490bdd087e0278611043a336410f86130816020400084351e0a46ec77d8e7b065a17be6f0840d891646aa196c5ef1e0e0cb404690ff10b2191c3578ef30b7e1032196c17902fa0dfc1968e9a832f186430a8ec3032e3c0234cc4d71cc91a2e8cd8ec288df1364780431188de0c4233dc4db1e0114e677484d71de503ce07a80f289ab13548878f00868f1464180c7031e09001629c8e7b000a3c145f285c306020bbc7689125022709446f04005807218542f8841b0d8e1b2c38188271da207f40028ec30226484c74d817d068e378229cc53906f23c1417c87031da119de8268f011da2093475a8041042a0004245848f1db63bcc25187031e0a14e48f1830105de39ec892803904c6463c84385368cd7160c365887520e9197e1ed932c8cb70dd437a44bb887e12be25d84af0a1a15f232ac00d001205ca18dc0f5063605fc0a8448d8b7e12342ac465389da16c2327c3e70fad17b60f887488acb000c2b245378bda4eb2238c46308e112961a886b8832300fc0c8423d894a08f225cc3f30a6d083e1ea820e873f166c9a940b9873e02e2077c4b901dd18de0018cf88c6b000c67e463380063412316c3531c5904067958100871f0f9c639438987120e3a312c3bd1099069e1e981a68c4307b486246138006324a304c3ef1ff5174e00190b2875b000c63440b9875a02e2064c3db089a1a040648ce50a7230e22bad2211075149e2c18a0489970f842ae84e10f7620841c38c5e8993260c2d644b5918e228c01081f311c1129e1fc88c2893b174c253802112710d0638792c085b704e4164909c832b178c2ee914a81cf127445180e7118e0ee447481951fb20f941dc82db07fa0fec45c88c306b2132c802419581ce231c24e88a30772065426481f305b62274470929d1f16236446183592465065647480e7118e127482288a281cf127445188e90a4e22a407388e103ce07dc1f8819506821a3c857434183fe1c3c1e790491962003c00e83410d2622e415d80cb116a30541358051115d065647485e30bba179c1fa83f3229622e446186f30ca5039e24e8735096a149c45483cf11461c3c2ee82030bce08142ba889d24f2230c37986e51b760ec41fa80e7032a22e22bac7350a4e22a41e7870f040608140f192ef19ba49ac4614195851e))) (q (q (ReplayFast.packedGroup 6 0x108420e86e30dee45620d3c1a7105614aa111c1131149087e2d185930b81066e39a83cf07ee41a420b819b0a96110210ac36d0905084e4818fcd123908161dd92b28407225c90e42018cda4bda0fec1fd0345067e210841d083e1f9c0cf41ff88421074371852903fb20b4449921c833f20ac0cf41fb879244aa0f0c1e11f12116c7cd41e188ce11847bb41c385960c2a0d3c41f08421f9a0d1c55b033f1b8c294419d8d6a223493741978b4602f40ee41958b061f1a0b6c3db10f905ae338867882cf0edc99a4137804a04dc06092f882ab0f5c0e5403f8fe6207c3f68fdf07ca160c2ab803e801f003c148414f801e0d0a0a4c00f055104760078318815b003c0564113801e0cc2008c00f00210446007816c81fb003c0f040f7801e069a079c00f02cd039e007811c81c3003c9c140bd801e052204dc00f01f9025e00780e0810b003c042407f801e01fa03cc00f00f101de0078076804b003c01240958d7e1c92046ca4d139e07944f3408b8ac60772044c3b5266901ee2c184e912a901ce1f78ffc80df15ac290406d8dd20012031c20905c9016e337805680b313b434a80df0996188202bc4ed0b063fb202ac7250b361a1a029cdbf04d638ba027c5bd1aaa3c441248f38809308247a040218dc6001200ece532439005e336858707ca0c5a007c01d0042231c2058411082a22bc100800f002e07fc02488a9009e41242b48571035a337446688a3181a079c04a916b11c1013e2ee85d50402349c31982430c96366a024c201001e06bc824856f1a4e18cc0ee82412362303a010c01d0696039c1f288e911e20eec1ff84010fe6207c02488a3096a00842c58fcf11c101265ed88bd11e201245e785870bea22d200ec8af01ce23c400e88c7077607fc162804f07ae0f4445184b5117a0d7c25b8cf6809f039c00e804f0586231c02987390bba17542f3820503fe18cc78e80bf06aa129a029c0e7003a013c16188c70bba17541b58053048601543258f6280ab039c00e82c3009e231c1b58053048617742ea864b1fe634dc82440538bba175410085e7040a34247a58ff3017d013e10081ff035e06b424e8cb1196a08fc65c401d91d2039c0278413081e007445e88af00a60aec45c85e30bba08040ff869f0d2601548248d3f1a3a08fc67d40558c6a350411f8d1e80a723a447885e30baa1a1445a866f0412017c31b9048803b103c20988e901ce23c42f185d50402003c1018017003a014c34288b50cde017c0aa86371a76346c11f88ae80a7103c20988e90bc617740078203002e007415d88b90d3e1a4c0298d3f1a820552029c8b9115e08140ff830711d2178c2ee86930d3e014c112823f048a230c6f781910831014e100800f0406005c00e8d1d1a3e0552027c8e90402013c1e48417032a0fcc1fa88c311721a4c7aa8225115d013e45788bd11d217742ea864b0c820d9c7b1404991e222f4298804386c640c201fc583062d00f60fb90ae80770edc1ac833e806f0eec2c18862805f166c394402b8dc636948ac402786760cdc1d8401381ea01743a14005806e3b6c01f8efb000a115422c846308ce3ba47798de10026466c13985ea802700fc77d80371db600142338de108c63bcc22c8ee9002609cc75a401380263b440028455006e3b6c01f8efb08b23ba405e84671bc201bc8cd8ec3241e39ec79287a52012018c01e4013807e3bec01b8edb000a119c04b4005806e3b6c01f8efb00263784017802b1de6010c76880050ec6422c3fd93a5150212840008e3d1e0e0a1c344871d0601001601f80370026012401584951de63b6c6f0802f000a3bec02a8e6500ea00ec02c8ec30c72009a021c0131bc200fc0248037005612540798edb1df600ec0a78762807700dc0098edb1bc200bc0028088805700dc76d80131bc200bc0028cd919b600ec774805b0086022c0bc8f070056013c768402b8026378401d8ee9000a010c01f8efb00561c0c73d851d1e09013e20a9183070246341614043807e3bec01b80131db63784017876321161fec2508da91e0d00ee23b80488073199c0ee402780ae426c29e8e9a8027001401b8edb007e3bec2f880130002014c77986af0946010c32385430a2e214c0138039007638f48048e7b1d6a09fc825819105f23a6c7689175033e37a47614043807e3bec30c8615009e3b0a009c0490026010c780804908fe3ba426b912d1cc9010e01b8edb042a3ad4002803f1df6185402180531de6145c71e918709b23992029c48f0091010e01f8efb00921ab4009c48f1de5001600280010086004c6f0404380da3b0c01f8efb19b2336c128824f1da2014c75a4013800a00040248043002501b601f806d1df5010e01f8efb00863b0c036c2490486378410a8eb4808700fc77d8cd919b6010c029904d1d6a093c6f04005809200fc77d80051d86092412182471bc23ad47688041034611fc247884301190016024803f1df6001475a824f1bc24134009c47f091e0442002c049008600dc76d803f1df617c466c8013111e3c0435486570ba6011c71e809b09521ff43ff90bb10be1df48fa867504c6001407b8ee8808700fc77d8ed10cee044a009c03f1df6336466d8013001201cc036807b1cca378477482511da248440b58277008505ae9088219043a0b9c2e685cf215a08dc130823a80a7182c14080810436002c00482f305ce) (ReplayFast.packedGroup 6 0x52451283fb14860d5c1aa40f7868626dc01f89e9067629a417389d10226293c2d18347144a0ff41d581df01c603da1a1c03f13d20cec53482e713a2044c52783a314d903de01f89e9067629a417389d10b2603dc51a8113149e0f94536860f0fde3fac11b923714c2031c0cb839c85cf29b41a18a4f078e0b9a1d1cf8b073b0434521434394da0cec5348343073a0aec512439d807e27a41fb8a6b0d22168c5e983c7051e3a9c3518d11193a224478180ab1fd64bdc61d866514c2163c2df84ce868729b4509833b14d229ac348905f09d6154452c433f86da4cca19dc33b149e29ac19f87f3103e194a19dca6b06760d0c01f89e909da167c888810525560f6c5ed927d023e28d44db83690b6220ec41f8fdf0f123a9c0c68a2506bf04e410943558d36410a1a3c3e5076e35aa1a1ca6d0b060cec5ed82a914690cfe203836b13fd0cee0fb8a6b1f9e1a44276884110d240e44ff433189ca1a6c995432d89da1a44995431987920b2c1b8931e862f13b492c431183ee168217bc78d1fd60bda180c3ed09da037c8aa403f807e0c7451242f780ea0f1c2c58ff5037e30ec07a803123d504561e482cb1046067a086c3bb0229023e8f2810d23a100fe01f808f07e228d452783b5080a05460a887ec811f023c01f830105ee0aec1e68a351426105497e906b13fd0c2e41d897485ef0f3451a82bb05ee284a180c03f146a29b453582bb14260bee38b89fe811f00fc51a89d1077e023c1738a4e811f0bec53489d1007e023c53687350576284c1e78a3505ef27fc150ccef2505023e15d8300807f0fc417b81ad07a600fc5348593251a26dc0478a6d0e1e4bbc52183f905961ee48b883b11426094c12e82cd149e19f41b683b70fda1fbc150904308523f7c3de80d70d1e04e439786db200208c411780f300f2039c332830f040e4822166c7352131023e94689b707e2037452790fb0776023c3f687ef14863f8c7ef8feb07f20b2c8f2872f02721b6c1a4822f18ca0b3415e8a61187629aa06ec13310d500fe17b803f14da0374111c5a70d0503762cf82bb203626dc11192ef14860b2c06e403f94d60c2c527803f21f50c2e15d8a13078a05d43b2887f1fd629847f1819f0b3a290c80d90e9136d0c1e7f18fdf0bca474217bc9d105ee284c1e182fb14d20c1c5368a6b06163f64527430b87aa0fd439a8223082d0c1e17b8301942649ec53542fb93a229ac17cc58524150bde15d8a4f07720b9e7ec8a6a84470ddc1b889b725de290a0a8cfdf242e29aa086c0750d96017495690351a32222407a810d0eb6054421d90330f05067e3cb889110a2479436d813901e101d611180750b0a067c210841f035246a20cfc075044607cc46482e707ee0b9c0cf82f7253a236a17bc19f0446108420f8075254e22443ee82e703e223fc950890a833f01d41118585033d0b9e03a822303ce22aa167c509059d0b960848369205907fe1fb85a503fe198215ec0c3018e0092145c6010bfe197a0d3c5a50a0a16640d681db1fde0a2c04283a323d9068e12a807280eb01d4452822305ca236c0d3889f03460af20d3c8db05ce160c0d388ab05d7169405642e78b06069c46d82e703ea2f6c49d896b254206544bd42e7a5a62322172c07511b60b9411188a505ce23cc11388ab044e0bac47584ed05e73f2490342eb915607ac44f42e791e60b9411188a511920b9c2748547119d0b9e17382290b62211c3ae92d7117d0b9e0fa889e85cb229403a85491f9a267a15ec8ab050f4a741c981c884c30eec19f42298a0a16642a386d723aa04cc63284c70a4103be077865e844f169433083f720ee49240ffc00f03b9068e0d1858311920f340d381c9113d069e210841f035607ac8d441a38b06068a03ac8a500ea07fc47981a70b06067a0d3c1a724fa089a109c3fd012e07620ffc07524fa01d40bc8229042501d603a81a7121a244c22986e30d2207fa0d1c421083e06ac0f691a880eb01d420e819f04c2068a03ac28700ea08a446442ad8b060aa63aa907485231b142264075879a453409c814100ea43b44554075822201d4034841b083a0aa40c082908553106c20e851b1c150a4628d8ed4850f1074210852b105a224c1d788ea84c71b8c1314261905a224c1d7892a846f01dc797422784522612056c3cd07ee02b2111c1a711c5022e1fb808b2221067e0cf838d044d07fe210841d083e13744178528834f15142a88237034e07fc4c5927d17b6242c4b8836904e6267c365895b08361074041864508d6098438641ff846e069c111927d17b607fc210841d0dc6089c29483f1105223e449a887106d249ca0ffc1ff04e71cd44c341ff83fe252a0d3c223034e151449181ff122d088e0d38223046d098e1b48708834f08dc13181a705220a1c13942918352162c0cf4287834e098c37185450aa2108420e873500ca1b1414392790dea00141c88529106620a43ef88710512251c4c084ab086225da144c63f0e090a1e3718421083a14a4419882d0f3e224c82a8947122609ae1f8826a84e7098c0d4841d129607f40cf426b83c615da0d3c263035215148348139034e162c2a9844111e5098e2a288da846f08dc46442618fd621e20d3c421083a069a127c6d7089908ee1eb879101821024062814e846f151411488da80db0c4c03642358fda4b5a114c3e5044d01b637a806c844f)) (q (ReplayFast.packedGroup 6 0x3e0d785a5254208941eb8fd101d60ff412b8fef03ba038c0078085018a04bc0e281550096159c14683b108e60272075c225034e169411383f703ba05843308aa50b4e03ac1aa832081d70fdc79583d701d63444005813726050d562d283f703ba058479581af025e01ac688907f2606159c8fb43218e6e4d2a0d3c321044a0f740fa89ab034e0f847e8835513690f760d380d7143e4a8451e83e71fa20f720d3c131034d0f7650f834314990c861438224853b17ec2788746844b08941fe929d0b4e0aec3da429989d216a2112d2a1053a4aa40ac80d7184e08940f989c513920dac37287dd0c9e224c3f687db11020e14190422582b2035c94e83dd254228f450f86e50fba0d6c1128893112a1f6c3e48298853b4a84552866101ae10840f889af134e26ac14e89ba884327144e089c9053a275220fc69115a902fe8008231017d1076117900086770ff411e420d818a0092105c20b041a0cea003d179000d05ae2c0816a88371cfc77a441985be1c32091c3fd04ae0f5c09180390426025c04d900b1fdd00e60a98117007108d67f18234881f1744798405b8d22016a091c3d7024510368b4884e86af0af4840433b86760d5a205c5830b5e420c91b43d98c820d9c386427d84ee09f41d8423b8dca2e6203ac5930475004e03a8012842301d4108400780ea001a1cec0750ea10d5e03a8826868b01d4412433b80ea1d3217ec0d7027240ea11bd10310fd05463a2816e829f0f4c0cb414d812e4092063c0c7046d016e1e2805a827f420441a811f018602f4109411586d219aa069ceb7082a3aba024c3710229010e41d85b0807f010c09f80490066293c1f28a6b007e3e2c5218359200622643ae840107720ed44e8928b146900fe09f8043009200cc52780d314d60f6401f89b703de2744924823d211e065c1fe8a430dea0bf451283570dca1a4c0a740d3827e010c0248033149e0f9450983b701a63e2c52186e506b24a22069c13f008600cc527803f136e07bc4e88fff047901260218a6900920cec5274049809229a415d8a6b13fe28943208693248a17ea024ca69008600fc0a68049149e07cc4e8928b146a0d8c0248a4f14260edc1f28151080101265098043027e012420a8a6b068a289406982550d260fbc03980d7253e290c1a98945146a19948ea4345827e27fc27686412386418452186db253e055c155c2ab0689034e509839d146a0ef40248a6b082a04fc51286931a7a034a1cec04914d6105409f89ff057e190427691c31486087e16591a4829f1a8c7b44049827e010c1fb83cf1426105c13492770cb6290c51a89ff19de1b94024414d936e05341b789fe829b010c534803f136e07d452781f113a2284c0a68a6b09da105483b814f146a27fc8b6864104123c54246807c829f29a401f89b703e210320a6c04320ee02bc9248105027e0fdc1ed8b9b2472105c84c89ff0d8a19941a5923d1469015e91d84248087015c39c814d14d2015c527803f008627440f7840a808729ac02b8a4f14da053453483bb008604fc1eb85930f22087c7e88409018a03042718a61029e43643498a24829b015c527839d0085015e09f805717a6010c15d8a2513fe0fdc207841508323e2c0a68a4324ea1ec220cc9ff14d619044db836f0aa2296432880990106380a207c04314d60aec512869314da015c1e5840b027e0fdc20b834b144a0fbc08989d117a6035c4ff840f146a0dc452192750dea1b941128f56881f40d4084887f22661f146a6405794d21cdc09f83f700860f2c01f82bb144a27fc5358a6d0d260fbc9288a611fa227440f889b704d249dc521905d1469010e5368057008508b627692348087293c509804314d208b4205c553136d08b61f283c5007e07bc1b689d108022f6c3f88a350eae1b2c386855114b219144ff4043949e284c01f81f50b0607cc4db89d107ca08b451a86cb0085015e5098a6d027e29ac337805702262744814888710d249c44ff4057942629b4535866f078a015c53442fb859608e202bc69100ad04fe09f89e9007e102c52781ed05f5102e205927d027d102e09f89e9007e27440f382fb8aa629a209fc9e9007e26dc0f481e303d6293c4e88a6905f629b439a840b027e290a205c73517e2284c03286c5177a1994435810505ae02bc1f982cd13fe28d493287bf08490bee4f489b714d60fc401f81e9149e078c4e8840f146a0bec50982bb1fa227fc5128a610c82102a207c9e9136e00fc0f1840d97b62742205c6930cda1d7c35843ab81be0ade34d81a2832f164c15b8409008a0fec0cb80a303f104fe0b8813f0dea493a007d249001e41da1d1c5df095908b68e3822d14c10e7601f81f5136e07cc85289d086ab035c1a1c69b09ca3bf219dc03f03ea26dc0f98fcd13a10b9e75384e50e8d034e349825501a601cc16480d7253e290a0a4c4e50932439c06f869b0f3503de2798d9c807f00fc4f4833b14d203dc0198a4f05ce274411e83fb07fa290c5128a6b029217ec1da8899146a1d749458fc7136d0b9e1a182e7136d0d0e01f89e9067629a407b8033149e0ee45358f8b14861a441ac904285cf00fc4f4833b14d203dc0198a4f077229ac1b6904682930f947eb85fa8067168c1fb83cf0e6a00cc22040f794da00fc4f4833b14d20b9c4e88113149e0eec2c98343136e03dc50983d70f22102406280c1029e) (q (ReplayFast.packedGroup 6 0xcc60b5800f135226ec25d89bc85cb05ac198816b0b0216bc41d8fdf240e26ea0b5c16b07ba07ac00789db0ce213c4030858121c216a44f7883d20ee205c251416b82d60bb20c1c69105c905ae0c1800f13da05ac4ed41838b4e121422a84d509b220ec7f190e91fbe001c2d38183240e291a0c1cfdf10a21b6c937868f1fc6474406b91e502720f348008231045e06b43878f2910b613ec76581831bb1136641e8feb10763f7c00792070815135641e878d10763f7c00792070689134e1f2913886cb0fe4895433387023b4c18dc42306ca1a32172c0d705c9001e18d8333000e07244da85a503e202b44e744cb89da013218dc31b0666001c11289ab085a003c2488a07044e438451544ada40e205425644bba43605d2251c0af09590c6e003831b09760ccc00789a909460f7225dc007063612ea263c5811f5d12ee19981eb001e0f7425bc9db094713c40c9449183e22712173c58105cd111e3a3872a885b13c451444298d363bba199c3331446001c19985a10b0a14544e78227063a279a099c5ad263620f47f58579250a1b1451981330c910c664e7931b255a16b418c8a32881729cc91b8a168637198406b831a87771a4455c439d955e48dc56c439b86d2243a1a2c9d50b12285a199c4e506650d0e3488a288667169c27d86a30b620ccc19fc5f714510cc627889ba82ff05fc30e431b87de0d0a17fc3eb217d01660f6805885db16044b642e589ca3fc2158c3bf05c907ee17f82ec831f07d419f416787e607ea036c52300d904f6007803e803307b400c412f87c610a2085c1eb073503560078a108053160c1dd40078052001c06a81f513690356014800f000e12ec51140b38b0a0ee42644089878e111c41e400788de001a014c4e5000f04bc1588029000e059c251808901660f8c24892d309962e12059cb3b167a102c2488b2a81132aec4cd8a88800f001c2638028800f001c01482b1025e2ad42c0808904522ac2018c5850b022bf2003c523025e0ac401480d5067e0f8c55a88fd14ee16047bf85af0c4220ec41e88471fc61e343ae81d31f964c7420180f500ba0c6c01880b3000d035601482b102ce04bc19f8a8880530ac40978b9d00522e7c205833080530ac45598167166e0fc40978b9d0b0216bc41d8fe303a604ec09e883f0f1220f426990d50c361e544b485230dba12dc5c98369102e06ac2c0849901b61a5c3f385030fca0e741a2810b085a063c01480d4896f0ac40978b9d096e08a457d44b78b0216bc41e878d0b120cc62488b8085630cc4097833f02ce04bc1588581063a2d1a158c12f05610cc625b8167025e0c741988a90899f2ed491b8b8889970edc0f0c36d0afd059e0f0812f0922059c265833f1569132e09784bb868e28420b3c12f03c2124425d858102ce0784263c12f067d059e0b38aa88977078409783318b020cc20f0ca4d0b0204bc2d5883b1fbe4a840f044b795662b14097858105630fbc15844b5876e2202097d309025e07d495085a5135626bc4da835907c21b941a18ea701ae224c44c81db0fb61d7409c9052825f12d4950812f03d62cdc5a38581086b0fbc34d880c825f2b14559812f151907860f08434896b28f4526849d8b020132249c49303ea293452a90e11419124e4de89a921c226d2237c4e5149911ae110804b008e16da007c4910576003a145d2a3135d00f651592851435003e0078491007a2a94145854f01da169c328848909fa397c776864518850a2e4f9831d13b100f601e849c82930fcc48f403d801e124c01e81490a8e02620a4c5a70e6e124420a8325001e05248b7828104fe475483b901103ee11ac2a3848908dd05262d387370922003c73391c10cc21804145844d03ee0522249c00f007a124420a85470ca202646c9403d940627cc24983ef0d263f4401e4493940627cc4fe85810925068634981a08293115425b84b5084e052453244b793da109c4ee44b59452482c4ee41638ac6468204fc163013d090625a8e0104823d0a25ac24b1be912ce0d887ae894f160c2c08ad28947160c2c08ba481f3000c1e5827701f11276007848e892713c42134491801e4d7c247c547091b169c24492de890b1cfc242448b8b5a0dac99844858b4e13ec22a8ef487770eec26444818b3603ca23fc36307ca132223ec4ed147111de27489e488eb13a44e644738b061614589446f9442109c52e446b88d611bc22c87d888df3b842338dd688d73b5476c84611ba9115627684e514c9112e98389b088930db4982440989e229321ebc3d7081111068018a3c852b0fc414a89e286930b2c1a4443f852a4d3c50f42ed80060bb221ac7310d361f745cb43e79ef211c44c98f6e83c30fbc48c415d83c2266200fc15d003d0836060820c86830b441a041618e7e2e6a04ec5a507fa3fbc0ee8161012d003e2d3800f013a2b9415d809d07ce079c00789d522362714349864109da0672148c291139d0e3e372838e884306544e443e7801e169c04e8ae50576003c4f689dd0bf62254434869313b20d563209242813b003c04e90a505764c2204ec00f013a08947e881c906aa13c41eec9ed03d626ea1aac00f1fa207242c0812f0bc227b2112c9dd03d626aa0e4c9b503d6279a0d3c9ad03d6277a04ed27d01390556916883a826f169c2788448825f0fb406f834281d70d9c3208484813b0f5c00781c92611) (ReplayFast.packedGroup 6 0x39c2139c27300ca1b3c5de86070e6a0ba434380d1084e1bc432c8e571caa1b8c20f41f98b221cd42e04035842e009200bc9b51362005c4dc89bb006a07e422083fd135507e6273803507c21a4c17e81f907f626ba0fcc1f901ae3bf217ec359207e22643ae88950f92224c3ed86e511020e1c1c2829f05fa0c8a220c44103f100d64d889a51376485c44c875d07c62c945ed89ad006a269a144d21d0dc6224c3ab82888883139c06b83e51ff110fe349849909ce037c40e438f912a1f2444987db071d108e9508032872f0dac91982d78a8a00fa12ec39704ba32a209bcc450d2604da00bc0171371092e165830e802f005c21189bb05ae0aec12542d785ae26ea125c73504950b5e4da870f0b220f3c39a8bbd05d2019430386870cb2197421f82d7049606b41fa841723de329c42d82b8887f109c71f4423937626c41f289a7073b48bc698434184ae0fe41a0424b8d463fa2108c42306ce1a3200bc9b9136a005c1088689137a10fc1258aaf073a0ca443f8a831fbe044c54a921d0a8a2b52125c9bd04221a2422082d723de26a491b88870f8202bc3368415108a09c47678ddd0496269a220c66d01a2109c71d443f98ee3bfc5574427934602dc4d44211936a26ec108842702262692213c9bd057626ac4d183c725fd084615d89bd042226ac97f83c117b626b2108c427134503d607a8210802f005c5688ad3232e2b1200bc9bb137a005c4d84437a00e21fa213d20720b608020b6c16d17d910962ad901688371ba4335438d815e0e26337817522d210920e4c6db0711070e1f586ed0386156c27a401b8036072420d81f514990b961729054839307241fb801b071a299422a86e30d2241542238893112a15742ad882d0eb214b4270813901ae076220dc38d0036299437184ed07073f2482a43458b2e0c6636b8cea83930e3400d81c900362e444f342e5a4fe225a159c4ed04ef1a4426141c3906205140e141a78792247a029c0531be105b60849128826f1e7444b92cc822b13ec662410b86e2469a044c277086d00f612e83648037006c0aa803f0b0207d4093401b811200f42c0801b0b4e1ed42d6883d0f1a041e5068589139500f601e80898b02055400d803f01122f6c51740898dc6169c1b4811514aa0584362870908de47e201ec155003600fc2c085a70f6a16b441d8fdf106220f43c686f9007a06bc4e58a3d17da0fec3718a2f204e10fa01ec581007e042c4f1401b807a02242cf870f0b02055401f83cd035a04dc00d907702da32a405281a707ee43b422a8c91004e041c2d482b910761a3c90c41a78b02055401f810b20ee167c1e68ca9014a02bc38781ad13da276c2788671098e225c3e1883113c2059c18c81a68037055401f8089026e167c38783cd035a0acc1fb911120ee05b4654845523de006c87680a5020e14740b980270cbe0ae417490aa856705542c0803f021616b441d8fdf103620f417289ec826f055401f84550576041e2c085a91076206c7ef883d05ce0acc514408982aa00fc0838581026e16a441d883d1fbe206c7f58088820f2f6c08341c38dda488a083c581026e16a415d883b1fbe041c51585fb14e5041e41e8feb10763f7c7538a29237a286a044c2b3081500f61c6803d09ca07c42c085a9107620f47ef881b083500f6272838d007a16042d6883b1fbe20f43c6881b05660d1201ec38d007a13c44ea85ed10763f7c15d8088807b16042d4883b1fbe00f40f889d50bf60aec248403d871a00f42c082bb0b5220ec7ef8831107a1e34083844112ae02242138a1b06e20e0c0de81050dae070a044cd8b145100f601e84f114e627540f88088807b0e342c085a9107620f47ef881b007a07c420dc2b313a900f61c685810b5220ec7ef8831007a0aec2c08107948e109c50e403d871a0f2c15d85810b5220ec7ef883d08823fac20d8107007911064ea84271389106e6c58a2a807b362c01e438d82aa00fa1c1c38322b10c661de8fd322b10b9627882b389321a4482a8ff709ba14941c687e6844f1b8c08a418f9062063a0f0c6f50041042e1f8810a831f362c59a4089811217b20c1c6e3269d05a61f6810a82ab05ac4da85a7000e05540fa8169030641dc3018c7f08aa106a0c1c15502d607d49698a6682ff07d40f0416982d6273c0b58155030619ca0aac00702d6293206ac3b90b0a0f8c2d684c902fe09d2003c0d5000e05ac0aa82eb03910556003816b0305001e00380d582d626d2003c155000e089c06a400782d6001c0aa89cf03ee0c64494931b14ce28cc387816882ab05ac4f383f102d6115453281550b6104ce08286d70c91023e81a887f1fc6023a06ac16b01aa1454099418383e2273a099c13314cd05ae0c1844f02d6060c2d2800707fa3fbc06b92a1093226bc4dd869107d620720c1c4e5031e13940b580070306027495085a5001e0acc95580ad09250ace0f885810661060e22a816b090a0acc113858114a616bc41d8fdf103611040c18df6856712140b58581000e0acc00785810b5e20f4420878d10d20d142c4867121fa2702159c70f001e285c50685af107620f47ef878d05ca05a48018a0a82d306bc6fb816902ce0acc2fc44a389f63ec2242c5a70e6e3222198c04d13910b964e18bed1411018e1b483bd00c505ae172816b13490b9619882e502d6003c4d48061137641dc33880af0959))))) (q (q (q (ReplayFast.packedGroup 6 0x5ae00d84ad08e605a42d68b4d15c22d2c41e8841078e1e347f58813037a06fc38d8719020a02bc33286c5236a2c842158439168a13cc041864308d903660aa80930062088c5ed816b01b20f8478684050fda1fbc7f18feb21ce0bec54a40d994fa2a34564890101b22b2a0b5cbdb02d6160c2c2833d08e62be41f69317268105ae0b485ad107a211c7f5875d16662d2c5968175169904de541813714f5055601f8225012600c40aa82c704aa079c1f684a102d6003c93e89d50476270a12ac00f096e27b20aac2250126055412a82c703ce103493e89ce881b471c0f3800f0756270a12ac25502a90b1e163815484ab024c007831d03d60eac4d441558a920552114c86702e905561128093006205520e5c4e9086905560aa89ed00c207dc0d04155801e05541e4859d0452072c05789ef13da276c12a840d02e910b61e3929704ea16b484280f4878b15240aa433d8b06161457441ab87c201cc0d542fb94ea2a1c8148a9685ef1a4c26040d98b0a0fb413a92970b5a017406c883d1fd640a417b42c7863a024a133c3ed067906ae3598ae8826713b44f64093943600ee0498031007604cc93e8198826700c409989dd0b0606ac09e85750b5906ae0188093026600ec50389dd06ee0f2417d83c50356160c2d6883d0f1a3fac41181bf0e360b1c1658267143a0fa43a542fba4fa271207ac05d01ea06f2112c13d058104ce0498031026628aa0ccc9dd03ce2712099c13313ba079c94589c4826728ac2a4820f024d024e50d8031012600ea062c7472439024e11289dd17b6024a060c1990bf1024e4d5809303ee16b2049c3f110763f8c7ef90e90e5e479436d813901e2287201dc0310076287c4ee8037145500ee0498a1e8063031401d8133143610b450f83f706ee0afc06082fb006228a450e8a2309e20132216ca1f07ee49dc2d3873707ee0ddc15f82fb089a1b145148a1d239e27ca13bc4ed145104ce0628a1b08de0314099815500362ad455b8ab90b0210b413b413393560f240998fd1092227140fb85ed096a20f416583711046093c51541338792281c5ed8491138a07dc2f683c3096a20f416583710f1a208c0de8133145512d69518a1c88df031401d8a1e86ab176495e40c5818a27d451c846f0d2622544348354895b3f4400d446f8bf628e21c7c9ad03e2271a09ac135234d07fe2799258824b13a458640c583fe00ec06281250b0a2a9401f8d8b112e207c2d483878aaa1222092c0c50b0a04940078386824b03142c28125070f00fc6c58897103e0a640acc5551495049650683ef0d363a9c44a87c902b2035c8b340c5824a0312143c81f10323f742d44125824a0fdc552803f06ee0bec6c589c1071e2722092c3f72036158c68a40c593964a2c8e38bbf07de0314007803f08de1b8c3b040c5824a308c2b1900f2516471c9308bbf08de03140ac803f0b5220ec41e8fdf1fd620c42678bb283ff0a1c5ed89d50bf6225c40f84ed070d001e0ff8006870f07dc2d441ff8b3a44440ff81ca868f3f4415f42859fd61e341e3843b1fea1c6c05781050cca0a12143c58507de1a6c7538897103e0a1c22985a8850f16140f890ae8203192408042518dda13c47bf423b8d2619c492641278dea08ec002407383e6100a01dc03b143601cc049c3ff044501ce01d8a2b25a607cc5ed89c4807700ec03980931f9a3a9c44b881f03ee271c0f985ac812726b41b6801b04a20d1c504813d070e113201dc073012607cc12889c7050e00fc01d90a5141100ee039825500761b8c51692ed0c11024e03992d3147501ce0498127251601cc25a83ff001e00fc0f981f70dc61a6c22384e5139e309c226836b070f1b141c34073824e4a2c25681f300e6270a256c3e10959049e1ff84bb098e2f6c0078127007d131e1ff82c089772f6c95444b5801e00fc945812783ee049a256c1f70806437423ac3b7138510fe2cd8681087d10962d692311075024e5ed8092818b45048ab4093812607cc06289c3001e00fc0f983ff255207dc34d86e3088e155423a40c583e60ffc954807384aa1a6c01d807325da2722049d2d303ee0f844eb81f30125030609292611846031406085630136076c95781a488071614049425183ea26b2126c6cb0e1221c443988291fd64662123c66f24b905de1ca8102801b003400481768487381476781851cfd08fe1218247049a08fc7a742479e6a091c78742439ec23c5c1218f4684930924122c245048e09446fc42459e9e091471242499ec238141248f46856f0d6415b42d187aa201215bc6e5056d046e168811b22b50ade8868402842b035c15b418d8f9a08520b6c109031a10940b6438f8d360e3a24cc37105964c6432591c10c5212e2249cf3d082a3c62242c62d0e5d12061b7846b8c8200aa212c4250f0d07267ef87c50fc20724396444186b646da21fc3d5212d007e36d801e859f1b4416744318cfe1202213c63f09d61ada20fc3db0b3e48fc23543878dc638b46c543858a7e0692157c2af0969070699f81c084730fec11c432387de10fa14dc693071e40fa139c3e525d508ae94384308253094c14d822a823304640948024802f26e400b8545136a26ec1398385137a00fc4d186e306450e1613989bd0b0e2f6c089803f134a26b400ec6cb07820072191c2010ed621fa139c9b500661cd44dd827305761a4407686a304ca) (ReplayFast.packedGroup 6 0x7dc00c40b1807226fa00cd2d7003202c43f6410f876a11fa014ca0d0052295201cc039016b152401f404d89d2288201cc04d251e02bc93e85a71f9a1cf401c847b016a29941d1840a816b3f3423d868924fa169c05a84f1094502d61168a4c809b00e422a85a709f6034429181f700de0acc5328a17016e1b8c72585551e76390452e4039809a49f401c82c080ff4d744e3404d816a004c2d3804d057e0dd48d2807f072a447a03fd00f0ad6055c08d929f0b2a084c09b812b087a01fc0878520809b01bc2c2804d0566291a05ac5a7024a1cfc05a412580de16140f980e58566294a037c1f705662752026c06f0aaa1614244804c80ff10f4972816280df01bc0098125138d01be009806f0d8a271c376862d106101be29183130dea004c2d3807f006205249ab83f7079e43b43768bcb00de0e7c8b1822101ca16542aa851b086503962d3855509fa1224743807d05be3eda037c595001604ac21e806f193901fe2ca85a707fa05240ee81d90ad60394071807f0aaa148421e80971a4a0e54392873f1a5210540d24149827205244e3414d827205261a982c905fd026e04d8d8a828f0d3c8a7412f876a04ba08bcea7013716ec4484039838e00e40a9814d013500e61fe821303ba045c01c856b02ed01ce1f28072826f0dd4155412f869a09ca096c9c70842275a092c19513ad041e1a9841a803f0b241a7909c8027004c5ed81f68027007c08384bb0025041e00f82c1003e169c39f81072516471c344845509f611ec7d84107803e004c94a810706e6087a083c013003e4a541fe929d0dea00fc2d3873f0dc6155424484fd1f7100ee2768a72803f2f6c009801f05aa03542d3803b05960dc41a2812e807700ec0f889c90996275201dc453058d007e00f87150259007e1bb85a700764a2c190803b003e4a2c4f7403b86ee0b5401d83f700624a7401f821f020e291c1c3804c820f1b8c083864109da4182083c4ed009a27da01dc01f13de004c00f89ed041e446c32089e10dca1f741ad8da4803f2f6c083801303da079c2d381cf10f60b5400f803b02aa362c44b881f0b521554092401f8b4e073c00981ed03ce21ec00f8897103e155409b401f8fba48744288b07003e2c3a083cbdb020d04be1fa8737034d041e00981cf00c2041c096c5a706ee0f2439b911e820f004c08381eb1376040c4d341158aaa0e42083c0132516079c0e7911b13aa040e320805989da1a440ce4013825a0b54009803100b2045419e810680b300dc32680590b0a4754332811505aa004c01880370aaa2b8c57384f30205016616a80130062045401b820f02aa01642d6412d8c9a00da08ac0370c9a07dc16a801304ce00ea083c2d5002605540c1803a820705242d840b58aaa1232059c2bd039902c61f1830680530c5c5294013806e00a4009870f07aa045416583730341004e5ed80b30052040c16a803702f207dc096812f0b5a20f43c6810707920ddc89282cb050a23bc50c89d7149205a40b583e9016202d413a9297028e004c3bc428585aa00dc09683c906ee449416581f70b5a20f47f5883b1fc605e414281750a9200fc6228a46850b07dc4e18a0b11660fa4216410783ee16b441e8feb0f1a0b5401b81791396295446281071e1610b436283e9050a0dcc51e412f806e07dc4f789bf13b6278c194837713ce442c7f582850d8a04ba0d0c231224904be785934715b902ce5ed8f0d03ee218c081848b13b100a60148549006d00a60d08029230612aa014c03703420ddc1b9834b020600fc1788bdb060200a423985ad10763f8c98640299e1a0f8c09780290166052c5854301867a16b4423875d1a62278a178c527007e16b441d88471fc61d742038b5f188a2c82118c2cb20f200f408c41a1820600dc0d082310a9204b48ea86d7034a0c34006906e8463169c16283c907ea35fa0d0c037041e0fe42d382c5079235fa08ac549044500f60d9803c82070ff401b81150596055c074837320f2457c118929d201e4a7c2b580e302320694081821300824714186418f86060bc208ac3fd006e4a741114107820e293201bc31905aa00dc0c785a70602068415d86f90f72113c08a41a1831e068409e431980360c060c783d105aa00dc12b85a706021cdc15d813d0df2068466e836486030aec21f42fba15e13d494b8b8f04e90b1e02689ae845f0fe41178348853308c41a44255804200fa11dc5cd0b9e10c20c7c18f05aa00dc247822307f2069c1624225a2324bca0c7c5a70e6e063c20a83450596088c2d387370dae151c27e84890ca23bc2111c1a1007d078629f84b8837f16142c08a7e837b4ae441e41ab89da280a0d0c52303c1063e341873a82d70f0c2c281bc82d310ec9a28a18829318f421340d58062035401b413785320e4206acbdb00c100de06a8037006204dc1f983710596269418a8168826f00c4049815501aa26940a48fe310761d245ed813682d320ec22985b0829331144d740d98792052206ac155006e024c0188b9100360f242d380d507e60dc406c824f1afd036606a837107e6006c1e485a71afe0dc416585950631035606c8bdb01a903660e18b4281ab070c0d0858515bd016641d8fdf031d00de0aa809300620364111805901aa2f6c0b483e1006e100c542416987c21acc54b40d595922a341808aca80b305ac25681ab02d203542c180591639)) (q (ReplayFast.packedGroup 6 0x30044de4087855a010c4eb807780ee021c05085850b5a20f43c68c010515028602181f72625021e00c800f00431bd4010810680ef017403b85850b5a20f43c68c010b5a20ec40d85970e1e26ec90589a5035e086c01f85050b4a37dc2be845300ff035c24b91ae80ef165c387804303ee16b441d89d5103601fc01f850500ee26fc0d785a51bee15f406b849709da46ba03bc043009a017403b89a300360aec4e189d5079e0e7c0fb859707e20bec92089c1238205a203fc04300dd01de02e807f00ee16142d6883d0f1a3004423875d1352134c4d8407f80ba4d4400d804301aa16b4423875d25ae26c203bc04303ee043c4e5405d809a006402e82bb020e1d2441d8fdf20e2041c1d78a5280bb013400c82bb020e01fc021c05d0142021c02181bf1411010e02e80a1010e28e4827804300ba0284043801b009a28bc0038123007e070c51640438142006c0218fd100ba021c51c904f1411010e02e80a1010e006c0268a2f13be0f345c892ef007e28b403b847d0085027e071902480bb028402e83ff010e169c39f83ff02f20cca03bcfdf1fc616748e891e524de214406b81390d1e1b6c812841d00ee027c059405d855a06f4050801b009a017400381230445017602e89ed026616c4348883b10823f7c43490e3007e151c07b89e480bb06fc05080870b4e087c01f854709fa12242d8883b1fc63f7c8e891e524de214402e813b0c361b7434880db0d2e239c5398a170416107c03e421f972202820dfc229014106f6156813f8b4e1cfc4c38a54824f1dac4384123879a04fa064c2bb0031028605080c9006e06fa064c0a1009a006415d8107009a006409182030a2a1b8c14a8424814302840de927d0e1e06b402685a70032041c09180c9024e20ec34182ed1465049e0268fe31fbe049c3dc921d13bd0286050927d043e00fc00389a508a60bcc4dd421fa4fa086e3718453070626ea050c21b020e00fc4d88547014226ca10dc2190461071e15d804c824f48a410d404d838e01340bc822d044101360e3804d043e001c01f801b079a047c2ce907f057a08b4093929b01ae091e13b834302ff0a1c44b90e2809b09d40e3822d043e00c401f8273076a0f940bf85470099071e12381c7045a09f613b81f70686130a0e3c22d0b4e1a8c13e83bb08a63bbc27d8fd1038d09f6351822d0b4e080c22a84fb067d09d610f803120e209ce1168a1e84cf0d3c16d4247845a041c4d5422d862208b41a3801a845b08b41884007954a001a116c22d04063a9c2298fc8846341c44d8422d8d46169c27d8455085108a67e8801a8443024c4e289291355087e10f89ed13ba17ec44b881f026616c210fc31d145209dc179421ba61a278a01ac3d106e600f40b182cb234e41e401a4219a14a0062101cfd1003107fe5048317147507f600c81d5802626b209ec019135102564de809502362552083c13d003103ae08380eb13ed07365398107148d06fe0df89ac81d74a1436580ea838f00644d541bf855a26f20dec037135905660ac89da834f157c26e41a186ce4c520c1c0590306079c53c418380b200c454541778b0203120a3c2c9028d05ae25d803682c70dcc118415d87921262003c3cd000d04de001827c8237113c00b40d5803606fa069c1b1068102562538016810f05e418c405985aa035200dc179003500e63888094803302d404380190e9220ec7ef803900b2034c90e8b3081a7172c3a4408fa2a2023a043c059007200640f389da8033016400c927d138501662aa808700b2079c05840739fd641d44e3405980b20064043927d0072004c03983bd0236034c57a8527048e2bda08dc391162a2c5c90540d380b2004c2d380d315b6086417a821b209600242e6854908a21cdc0ae40d38026006493e805900e619440b5407396062c145758b0109e6046a02cc019010e004c1e785970ca2490402c85850786079c03980d3026e482c5b8413783ce161409b85ad107e1d5c0b1863f07e210942a48b7e82c73acc16c841880e701642a4807280b349f40b1805882d749f4104836702d22c543228f150a922c6c371865b1e6d058e328927d0b4e15240b58af515da2bc4579816282d705a458a8b1b09d2058e062844303f9016658180591601056610489d8810f155401c89ed007227940ac808702d613cc321822913dd021e00c803900260f3c2cb8651248205dc04389df02c627620bbcb4102d22c8a0b5cb2903fe2c8a0acc01902b249f401c815322361c5c0aa83cf0026165c92081690aaa19420b4c64102c708249408f3882b3004c01c801924fa052202cc63f00b1034e104836701a505564f781e713ad054e4f681e713a905264ef81e7138d04de0f381bd0b5901ee1a986de80e716140f385ad10763f7c90e82f9176100a61de82090291008e2c18072803300e4011807b0032169c52989e300521cfc5cd86c50a9200fc1448158825741c405a40238a9201ec011803f0aea04ac3ce820282570f8c0ea85ad0b62135c0fe402380f600e4009802313bd01ee09b812b14aa004c517803900f505261a782e080f7155403d8390826f07b401c80190026277c7e689ef0b06155423b895482573f3400c412585920d3c18f411b8c8608a200cc039252a00644e5803913c602c62c2807387e2109405a401980e60062011c55508ee008a00cc9c300724a540588013138e) (q (ReplayFast.packedGroup 6 0x7cc10c8019001e0132003c007036a007c0108061003607c4011803f001e4a8400989af032a0e3a011c01f0042001c0f886e30b0a0b944dd401f8032007c15d80070032003c01f858501c9007e00f801900460f2c018800f007e006c38a85a70e6e09a407581cc80470064007803f0036007c018809b143d007e00c8007036a00842d38ae5006e001c0da802102a6001c010858509be045200dc007003600840f889bb08a61a4401081b5255201841fb81f10b0a130c01f800f25421694009805d135d006e0038019003e006c0108019001e00fc0f38585036a00c404981550292054c34984c309e2093c4f3401f8032007c00dc2bb14aa294c348801a803f001c00f80230032003c01f8585036a09f434d80590076130a02cc019001e00fc0da827d1d4e22443c680590b0a113434086c500d201bc02d8a4680df0064007803f036a09f475388930eae1a6c2c284c307b206aa034c3cb077e0b540ab929f06ea08e48a083a523c6454c1468069015e070202dd05d1405016600c800f007e16140da827d0d3611542614023836a00840cc802103ce06d40a986930032003c01f85850266130a00fca55143e006400f93511499007e0038a530b0a0a7200dc00714a60064007803f0b0a169c39f84c3074e1022003c02300de001c00d801f004201641c782bb00250166010806105aa016c4d1401f8042007c02c838f00c2016e38a812d254202ca00fc02114ee045c0c1401b800e01bc9548020800f01bc011807f00e601dc00f801b1fa2004c0038a3900b62822003c01b1fa2001c01f84a500fa016c0918a4680fb048c505401f80fa3f44009801f1556016c560401f80fa420405783cd106a01dc003803f010e048c08f821302720254553801f148d02560ba838910fe3a7454e4087879a20d47e88a990246047c5568267042501f603e82bb03a901f603b85a709f6114c00383cd233e0fd40d682d507820aec97e807d0b3239b4056825d1952329c8f7856f21da0ec46488327066e090415c8aa724c62a8203bc02107ba4c3c03b801b03d63f4484089db002602bc1c489de80ef008498783dd010e01dc7e89081071a04f2043c2bb03f901de38a809480e701fc03980770036027c043803f0b4a0274050c1df018d021e03b801b1fa2004c0438a2e80ff01bc011807f014202c400380310167089c01f40b1804202840f580590b062774058803f0a8e072c1c840b1804207ac11389de8143160c050885d1355028602c89ac80ff01cc018806f004626c403f8087844e008a03fc03f2542065451e407780de26c2039c06f26120082037c01900de0aec011821900ee00c416a8583138a3a9c039889080ef4d644df8019001e00fc2c180c480df08644e5405d83ba05341c740378576066201ac26310e221cc7ef87d105c61cba011c02313ae008c01a802103ee275401b806109da0cc4950804d80de00fa01bc019057627144ea85fb11261d5c3498019001e00fc0fb89c10dc6130c32084f105221c1201ac9cb00470084011813f079a29cc01a89bd003607ac7e89081106a030c4f7801301fa28ec01f84ed094a1a4452480bd21da035c0bf403594e6080c064851514ce0a745154023a5560f6c0118035000e00fc01b804d0026017403b807f010b28e42528a4680ff1b8c276869120aa111c449855b023e20b41af852c80ef01740268013006e49f41ed92ab135e26b408f814d042501760268037000e00fc93e80310d461bd402e84a5148e287434986e306d23f1420a8f6880bb1a8c4dd89a9135e1b8c4d586911b5e1892026c03724fa3f4400d811b136a12744d74037800e00fc93e80370086048c00d40439376114c97389a6806f49f401b8007007e0f6c83b811f00860af494d80d7048e0fbc34d8d8b112a225c3e4804d22ce285a026c4ed050d010e00d811b136a26ec4d48193135500de7e882bb003626d417389aa806b008401a803f001e004c20f927d07ba4c3c01b89df13b605a42a38650806f00841ee8103261d00d6010927d006a3f4400983dd20ee02bc371930f0c8200dc4ef89a513b60da40ac870b077a00ac439838b04d900de371802103d648744d681a1112500d600d811b136a05dc4d2402380424aac83b8219261226c400d8fd101862834011803f0b4a027404281db042a287a011c021043226c400d816b145e41dc061930914a64aac2528a3d017a0fec0ec80d709da1a440bf402180ba004c01b804d04ae003c01183fd00420f44628815706e603a46918f32804700d4969807f006a01740118036806b010c02e8013009a0aec2d38077006a10fc4f740358b0a017401b803500fe041c4f089e704a227b203fc05d0026013415d89e280ef010c02e80b1006d00d6026805d0026095c01b82bb07a2169c01a873d19ba337c1b24043808626fc02e8013006e013415d80430b4e041c69a8077087e1cf46968b0a80ef010c02e8037020e34d403b8b09148e160427886e31e9901de02e80370026010c02683f905960dcc01a8315163a0c2c58c40358e1e034c01a405d814201dc38a805d1472071c0ff407780ba28ec2cb870f00ee161402e8a39254628b42d6883b010e206c4ef81af056600fc2828df70b4a15f423e807e814301dc2c2805d145e0cb451c408780ba0be451c407780ba010c4e3405d80ee01740438585055216142d6883d0f1a) (ReplayFast.packedGroup 6 0x15c4ea83b9072e024a02bca3901264a344dd809300a201565c882d680a3024c51c8bdb13aa078c2a989ba80972f6c4ea4045a51a275201cc03914a60124523895d23ca024c52390b521d215344dd403987c60f1c01c84050fde1e343f68fe30b16239c020803f26823f9c07a81d280831514049403987c6415a017c3e105f9009e371824c802b06bc628857d054a198c63640098dc60172000c09500e60054017800106de01ba000c015001200040398041079e1c3c01c8026805f025400a82bb00fa01cc04980090002006c0178413008a188c38b836f003200e4037404580e601061ad809a805f005403980091f66009e1b38018802b0aec03e8073001200040138019041200542098f1c802b00540048001057601f403980270032082478b83f5082e01f4039820901264a042ff86510c96151c3148f1b007d009e0398093001200041e48027234e0c343628641005d009e00483c90002009c03782bb002a01140b180d4804f0aec0008009002a0f240228027008101161d4870f0e2634ec8c583088083002400083c9234e005406a4027879200241fa841700e600540288093001200041fa802719da059c069402780e601440c782a30e6e05e4039871d1bda45dc11f40158002002415d807d0cca028c01380930cde005400d403982c6469a017c707013500561e7872700e6024c8ea86d3003208249408367221e1a4478c400985761054208809300fa002433280a30cde1c9c00d40098576105403e8411000200bc00486c500e6024c1a5801904120ef438b801b002a01dc83b9249015e041402b401580e6006404983f5077a0824362801501360dd4037810900c61f3c3ea8fdf0f82491c137401580e60064049871700361c3c1de82090d8a0144189802906fa1f543e0930104de021c129859b00720ec416980150aaa14642a480430ca213f4854842e805f0aec20a84110012006403e807301261c5c00d85970e490026049837101a5000615d83f50006000420a841117ca024c039802700a200bc3f1860b20de0eb400482a5054e097c02a80c8805f01f403981bb040e1c8c00d802f0082012a017c07d00e61c5c00c40278cca00ba000c2bb0002170c3f18027005f01f404980a30cde006c1e7802e804f000400c80730576170c825837905ea1f8c0018249269a0a8c0138f671d1e0b747e0402780be104c0228027034a01ba000c00100972f6c03b40018002006c04982bb00fa01cc05c81bb040e010633792f7110e1f044348271260202bc04384cd09c643f2006c1af054a35bc04b400187ea0f2405c8093057601cc32081bb00060004051823b0b3600bc62684d105de13342b6857b0762138c34882a5033a3fbc03f400187ea0f24049841700e6190400080d30d224a84063803e800302e404980730c820aec03e830500ee00048eb821d0476021c06880b71c9d000605c805f012601cc32083c900060104025804500de0004165815d215a09147b04001834a02c40068385000102e61e482bb07ea1994837841701760aec305866520e602e48378009000601cc02892b7019102e61e484ff08f2071415d906f0c16199400181af01b6103c06280b902ce024c03b809b003610dc97b40db87ea0f2420b8665017702ec06ac09301a701cc05886910b8e4152064c3f5081e031405c82b902ce3f6a063d18921c503162e69144815b19bc3368b82814711ec5de808700fa19c4049408ba1ee31845ef817d1919001e1758006808b105406340118dea381a003c007022600fc0098bdb00de026c2528018800f02b40898011000e03147e890ed01ae01f40d18094802302b487683f703ba158c83f80a30116011404b82a50021031605690ed07ee07742b1907f0146022c022803f00260f3400b8ca71086031404b82570021031608984fb0d46001c049808709ce3bbc70f81811d3d02b601f8013079a059479483cd07ee00fc0098165035a031475c856f0ac641fc8888045017a02941d883270672009c0af820d06ae005c08980ad05d242ac15c80070dc60014718818b1ed102b60af816506ae044c0628eb90ac641fc1069111019202b428e865e81930f341fb803f035a031475c856f0ac641fc8888045017a02941d883390889031e12180c71bba061c6e140c78312062c73c40c582ca0442008c3f7079a06b40628eb903ba03fc00883b10ace4442062c3f7079a158c2b784b32221030e007836b00e502ee1ea82cb0e3a1cfc1b891fa81670fe43778298800f001c5d34017800e005a058c007090d02b60038b8c8143001c05d409f800e237a04dc007148902560038a268127001c5374087800e298a03fc00713d501f60038a1480ef001c4e94073800e2802037c00713710176348844309d60172034c5bf092901861f886910dc601763998893112a20b43ac81a70a51016e971889480b30794838404d802602d2021c00714b500ee0038a63144e27ac1918a6e806f001c5138ad713d500c600980238a9a00fa009cbdb0aa6001c0098a3680431b8c1f89252803f3c9c38c401b800e29c200cc007146d004e9aa800724fa2942007ca51000f004c010800703ea07b41ff92a9134a006401f83c50b4a003c4d5809d013e0282007c021000e07d400983ff003200fc0b589ad03da269495089af069a003c15789a88033004c010800703ea010a009c021000e)))) (q (q (ReplayFast.packedGroup 6 0x1e4c445878b1fbe014403b8033006227345a89029165e3fdc15d8b388067036c019878b1fc61e3402180910a8a031c5d6407780a2036c019878d175e031c5a940518086168c06980510b1a1702028c0430a8a010c2c680430f1600cc01f86e320d204e4414852d0a0201dc0028335067202e47ef8d8b02be00b406985a307ee3cac5e981af0f26222c018857d015600940288bcb093610f415d8685099a04746668921012602ba028c5a307ee3cac834815f17a602ac01281af00a2127c209917080a300c44e68b9517462e8402880ad25ed034e02185bf008600cc2a280d281b703544d9403381861e3c3ab87d30f12010c06a8031139a036c07180650d8a03a40198a3f177203941a982b122e62b32074c0430f1e1e2406180db01c6019436287570f163f7c06a842301ca03a490e8acc81d3030c021878f0f12036c07180d50eae0194362842301ca1e2c7ef8fe30122481c5e240e5951e098c5a740e38086035401889cd159e2f1c1cd8139028241a45a940db8f26222c0189035139903562a9804281a728c406c80768063010c01889b301a6009c021800707220152069c027000e2792064c1390095031e977819f147d009e0138a4a81871514021402794ba27ec1f28027073901d616180750589019e371803e804f010c061854d00860e440618f8b147e019c4e683590772009a061d01500cf010c1c885a3035e019c387924920ee144428e80ee818307bc08640678722019c51f92a107ca2f6c01f804d22b240740218899032e1d741d98400817f26cc0258a3080cf010c1ff80bf0aa6019a05fcbdb14621b941ef8a5f0d96121205ac553002d027e7ef921d05ad025e2c783f7023a146c15d8bcb09a1003600682a518a21952047c14106d2093201cc5a3035e1644387906900662ef439a85c1012e12c401c408983d207bc4df40778dea2ee4002407385960fcc060403780e6030c04480bf00ee02c415d803680ef01f403f801d22420002039c0c90a46030c05a8089017e01fc03b809f018e0064047801b01a601f41e78019054201ca069c0c3017e01fc04f80b5019201dc2918089018e0064047801b074e0aec01d40c98186022405f803f0dc600041478036818f030c05a80d881870224061800f00ee031624187ed1fbe485c00e40b58e7e000405f807f063a022605f8ae50002022400e80c50135022605f8ae5017602fc03f8089012a0eac03e4089817e01fc5728c9f00e60f2c00e864106ea0fcc20b8623012a1cdc2fd869305ee224c3328757016a0d9c00c815d01121a8c6c7408985960dd41f983cb0bf622543e4869307da059c09b825b04a609640448ced02520a7c08c807903a2056c3178ea2816b0f2c00e837507e6105c39b80730b2e1ca43628fbf0dc602d205fc0bf00ee002400783b901864a8401340bf801202fa049c3c90215002600e809300de2a9401f800107de00242aa80428127000403b80c70136024c00c8369003a0fbc950803f08d601ca049c01d035e00042fd88910f7a024c1b883c905961c3c8ea84ab0dae059c184825304f601f41e182d0818f007400080c5853601ca05fc00f00ee0ee4061809b07be02c494440bd828a1fda05dc28f000102e62e89362815f0d548e240a9830a060473940a39b8e05ec6e640978b7214ca049c73701b102167528e2b02fa3a2a036c3d10495018e18782cb06fd015e18d83331d020614704404180820f9c23883a080a30f4410b8134808b1544678404187ce010423284571c2d0106707845f1ee100e62d181f9033613e2014c6bb011d009e919803e803b00a4049801d13da009c53985450066294c01f8553137607bc4ea83db17b6065c04240298126154c4dd801d13da009c53985450066294c01f8029148e0fec11e832f13a900a6049854500da00fa013c02914a61c540498039008228e41b186cb0aa6151401f8027148e0dec3748f6d0d7a3daa013c0930a8a00fc00e89ed008228e40148a5306c6168c1fd81dd0272009a020c02914a6024c5ed85530a8a27544dd832f007d00e601487150e7100a601c8a390d9600a44dd8369003a27b400389d50212162c02091ad148d010601c8a390d9600a44dd8369003a27b400389d52542495c01f40398126010401c8a46808300744f683c907ee024c5e99069035e0b2c1b892a1007e0104362920323f60c2405e80a903f501063718029137600744f6800713aa49541b78a0280730b5c01489bb01260d741f5802b0aa243ca014c5530125007604980451376015c014801d14e500a6031803f008a26ec0498051007249e40328a470d8a010450b8a03045600a2020c051012601144dd9279148e018c01f8039077e010415d8a03145246140928293028d00762c58063007e007401c4063808a26ec2a68092808301144dd80930082015e01889d4808301144dd809300a200e4020803f0dc6001435d86f524f229ca028c045137600e40e78a5300a2444c0954051808a01344dd4045808200fc0a08039008a29cc025c369004d01261fc80be808b024c16b804514a607a401c823526810116020803f00720da404983f10e6a01143cc81e3130e2752022c105021249244ea4039812628e402b8a530072017453940398092291c0288a3901264bbc01c80451375012651c805100ae294c0318a730092012a031c09300bb1cd425540579406) (ReplayFast.packedGroup 6 0x1e74448878d006a28641f286e3004222cc14b89a9009a270c2c581e503a601f47b240358042282401a8a0b2452225c3ce805913b64d0410789a880b300047c5814f13520cbc4e1403586b201dc0108bdb141100860108031135100860108a19076a000401a8059017a282c1ed81970b92276a02cc7db112648a201ac363138601640f78a0b0dd205140b640278272050a010c6cb002628341b183e50069004e0008061004226a400989c3077e009c50c858b0d76007c4ed8f8b1415009e01089a9000249e401c8a0b00f6276a010c36900c200040138a19007200844ed402780c200041e08369004e495c05d406180021b143658065143101664e18059065e26a202cc0011f1601644ed405f93e202dc4e0405181be288a023c8930eae02c201bc58d0aa2146c286851922c900961e4800106e20b2c02380250a9601aa012c001008e152c023800101b21cd43288025012614f429d80f0804b000406c8651005a011c95080d5004a007439a82cb07e60dc41e482bb00a2017c030803700e60ec412d813704f233b403486c500fe0784799407f84a60074789913500fe3e147b884db1cd101fe03f8e511c86136c71a407f8952273c5338a2303523c2c0dc869300fe21fa030c32500c1017e00080d501b2009416583710792469c14080f900be0294664404785960dc41e480c300d6000406c809102ba0dc41e491a701aa009400e87350596011c01b8093050203e40288069014b31ec6a88c2b095206dc4e7409381260002048c00101b21cd416583710792030c328804700d60244049c68908f601a2048c0470ca200b400e82cb07e60dc41e4805100e60ec409b851d19d901ce6b38d51012e02445fc937f1af501ae678934880d316fc052404790ee0182012c2cb07e60dc41e480cd01a24b6492d8047004a01ac15d914701260c24053816702ba01cc12d851f0ace15bc016819100d20c9425c85410172038206ac0dd000101d603a800081a7299c1308a2280eb001c03a40bf8b7e0002057cbdb13e9029605780a51f2e02447d240a5814a02547c740af9f063dcc04d8f7a806f16fc01b406380c60e02054c0a91c123d7c04e80891eb61dfc7b140a99c123d640548f5e80ef01dc91940a19c3200547ba4077877211d2030c5f91d6212e201bc03700c23b640488ee080c3029404d8ed480b702546ff40379dbe3b5c04a8eec80534c9c776400980020024834801d007e02bc4d24009807e00042a88037050600240148559003a02ac5e985bf0d2244b47c84029803a01844d24009850600dc004817105060ffc00b84a10ab2016c112802901b23bac73580bf00ee39140508e828013001c004801d0d223e848968bd28053005c7e883a701aa0aec0698cdd19be00a44d89197137900a654a8ad915922a0c48882b700522b0c3dc8a3881ab1a8c076826513761a4473840d3802e3f4459240c981920772065c0cb1baa376c04a8dd68197032c76c80971dc1032e05180151da9031e4e7804d002e07a44f3409f813e1fb2061c551000102fe195933b02a102ee43789c28163021c38540af8aa2018601b80ab00c102b6028801c802b119c00a40ab89d60052054c4650029029623180148147118400a409d88be005204dc45d0029025e22d8014812b116400a409188ae0052044c4690029021e322801480e70dc403940838152028a020c04101e501fe1f781c880fb0f1c07a4077865603ea02dc01d0d22005c03e84f7002a138c03b805b200501f603e854b003a01dc00a84eb0bd101f603b803f0dda001c18981710dea26940a58ea11062052c4498897105a1e7429784d703ad01de00b8fd11352007403b89a70c8200743488007134a26bc26083f30cde0b344de4077935a007434880171fa2269c1e6820906ce4bf40b482b5092501be1b68a4c80ab02244f181e31395014631f8014808713bc00a40418b22000201bc443002900ce2d180008063154c000401b8892112a00cc0830029003e24a8041002900060008bdb006d00060198031003600dc00085871fa2021a000c0330062006c02180190d9600dc0988001001e352443f8fdf1d4e0f948ac8095013a00fa021c001006e003c026801900fe326c7e885c50b0e021a018c0370002003c00c804d00de0d841da801d006201fc64d86e7256500c600080370032010c04d816101621b1401840438002003c00c8037009a01bc1b092a1007e0f940b0803b8d8a00d637192528067000400783e500fa006401b804d00de0d84978801c800300dc0038001017600ea000c03700020a3c1a3403187d61212013c3690dc600d200ac027008600cc1c8803914be030c01f906902722f4c2d180d50dc600b405f858d079200c443f8fdf105220c46c5852d147e288428082bb002900c6061803f003a1b8c0938033072200e401889cd14be4bdc3328f0b0d8a41a409c80c3007e035405f86e3040240a452b8a0f012e19244fd8441147d00ce0218545008616340288bd320d2168c1fb803301aa00c44e6805500ee3fd40828091079200b4052800d179502961fb81af0a1e0402048ca310062273401980771fea035408489b280ef010c028803914bd015602180510072297c0198031139a10ec4a1801d14ae0aec10082371441014602180db00aa2792023c003008e09fc06581b3014a059a019c04300a200cc01c89e480a3)) (q (ReplayFast.packedGroup 6 0x28141f88022800b008401f80c3030200644ec81e903c627e44e0924b17b614744fa804500962812001c021007e001c01880c300ea00140c581810032000c024803900860fdc502804b005a27d405683c900560fbc00689f2800b008400580010062030c04c8005002201c49b7800f1c2e02fc02c40118066012400840058066002c000803101860264010863b003a07740ed83fb04661bd4002401183ba0fec1bf801b0021007631d80c3003a3ac4030800e803f016c6fe401da6de01aa00bcdcb1c5246cc70140138062030c04c80211b8243446e2400b8042019a003c02104aa000401880c30132008486887690195000e00c80508003030c00080bf0a3600c404c86510006005c00f8007015a3872003c651015a01a2001c0c3015a001c00080410a1a146c061802d005e10f401386510062008400980030015004e0d78cc918f601340c280088017001c00080410a1a146c061802d005e10f40138651017e00c400e80690052268a003c0010186194405f80310132001c00e8e1c800f030c05640038a1a00ec2be857321d5000600180210002146c01880c30ca2002404c80ad010a194404c828300bd000e01880210002002428d80c3013200f40128007095e19440d781b1011605bc05690f88003146c28685190062030c04c8021007600fc001803d000200dc00b8cf100160e041bf806317b601b41cc807300ba01540688053002500de0018025007a146c01884bf095e429c0d7804d19b9002e28d80310186026400b803700ad001e06184f8800300f42868519007612f4000872525960e64005929300b9000e01880c300060e0410880990151000e01880c30132000c1bf801b0151000e003843d00e2146c28c82cb009e0c3c04081bb00060b0c7e187b90af64322027c031018602641c9804f00bf017c0328077013a38aa02fcfab1f2a028c711404f8042030c43b876905060d22003c0710042146c28c8031018633c4037838106fe018c255806d07a600fc00b807301a20264003805f009e38ac711887700ef026c032405f80be36fa039c01913f228140038013138207bc194406f8062030c04c803700dd01c6061865080df084405440699d0a06147764027807606b41eb8f2f098a033a002c00500d2009a035c0a1012a028c7084027804e38640448f9280ab01549654069817e3e8c05f80a31c6500167cc80691c52025c7c38005030a146c744406982f20262032cf9b0112386a030c0bf002b01647cd8f77002a386a02cc059012a028c709405d804a15f202cce2b012e3e2202ac00b252501464e0832f13f1013602a8b24803b02ac00e402f805e06cc81e40018e42000201bc037000100e601c8000809341a4000404580ca0002021cbd3000101062da8000807b16cc000403b8b1a000201ac735000100be2c78000804f026c0518e20804b00042a8802c803f007c003402386de011c397401f80860072003c00713ce007c5198023149a03544e788d3004e299c2c5802514821f7444888970f1a1e7401792ef1bf601f48f2402f803e28cc0118a4d01aa273c00389e70002078c05a4025803e28cc01180251499009e00f8a330046293402e80008047001c4f3802f139e0ffc00f8a33004e299c15b8a41004601bc1078016804700bc4e7800713ce0ee40118001013e4aca013c02706d627f2017c01f146600049468017035a008c00389e706da4bbc520802714ce1c3c01787ed25660edc50887b9003a1834511402f803e28cc000928d002e0db40138a670e1e001c4f3802325de29041658b91007e0f4c0d68fe31fbe47948e8922724de04e406b86db0d1e0b3c017803d06ca08bc12f80b30092039c03c8d39008100be00389e700463f8c02891d0804f008c00389e7009a0002011c3ff003e28cc00389e7000202340f4928d002d007e00389e7003e293401181e5018d008e00f8a4d000e279c01a8000803f00042a2800713ce000400f801707e20da401f81410096299c01d8064803f001c4f3800124fa273c010803f0d76299c93c807b1481001e0038a41254200fc00f8a330062005c0008023149a41a409c80390096299a003c01f146600c400b83510592008c5268007139e042400080392266299a00fc023149a00040128a41079200c401c8a67000e273c2c583c717a641a403882d70b1a148c00f81730d8a141c0908f45008a1482011c0010b46008c5198061007e016400b8f8b14820d34164802f213a009c5114059804628cc03483fb00b22902034c06914ce018401f8001047a0cbc4e7406980c200fc0118a330002168c034801700b229041fd80c880d3018401f8023146600047c5812f148101860118a33254229041a6806100b201ac00b4061a5422904000802f14461b0419d8017139e07bc0304023800201a400b8023000201a400b8f8b14820d6494685db139d01ae36080d280d301a45ed89ce80d307bc1ff806f018901860c68016805f0004017801c80b3000425282d6809b027c1024035813e4b5a010c5450001004e0108a0d0026282401a89db243a225c3ce8031135209ac5ed89c2806b00740108a0d0002154c0008bd301ae41a41fb81af002628241e48523006a0b2c2a8802d0762003412990b1140d00d64d48a0b07d612044f84021806a28640108a09000201344ed805917b6282c4e180c10aa626a2026d229112e) (q (ReplayFast.packedGroup 2 0x360038003000a002c061800f001a011428e8035000200c4061809900e238cc00a8eb10105003e0018021007e002c003800f13b2078c04780af1381003e00580070006001403880210062030c04c808700460dbc1f883eb13c2003c0bd80130a3a389c70186cb06e2277a007c36f010e194400b400d93de) (ReplayFast.packedGroup 1 0x2c0188021018600fc0008009134e26c41b58047245100060058007000200c406180990042000c002800d009a2f6c1c082111c0e43447018769003d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33444 : (runProg 6 (evenMask 217) (s33444,get4 s33444 0) p33444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h39 h60 h63 h64 h72 h80 h84 h88 h103 h106 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s33444 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4794 u8 8) u72 72) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6014,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2550 113),Z6831,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z155,Z3874,Z155,Z155⟩,⟨(R u88 Z1134 88),Z4916,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1854,Z6216,Z1854,Z1854⟩,⟨Z2780,(R Z7247 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z447 65),Z4077,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1351,Z5117,Z1351,Z1351⟩,⟨Z2083,Z6396,Z2083,Z2083⟩,⟨(R u60 Z3061 60),(R Z7484 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z570,(R Z4499 u120 120),Z570,Z570⟩,⟨(R (R Z1465 u84 84) u124 124),Z5420,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2331 45),Z6612,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3422,(R Z7747 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,(R (R Z4816 u8 8) u72 72),Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6064,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),Z6861,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z3976 u8 8) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1173 u24 24),(R Z4943 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1924,Z6264,Z1924,Z1924⟩,⟨(R (R Z2836 u103 103) u120 120),Z7375,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u106 Z495 106),Z4156,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1382,(R Z5197 u84 84),Z1382,Z1382⟩,⟨(R u106 Z2187 106),Z6440,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3205,Z7523,Z3205,Z3205⟩⟩,⟨⟨(R u108 Z607 108),(R Z4716 u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1491 93),(R Z5547 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),Z6678,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3471,(R Z7793 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,(R (R Z4840 u8 8) u72 72),Z992,Z992⟩,⟨Z1765,Z6114,Z1765,Z1765⟩,⟨(R u60 Z2646 60),Z7001,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z281,(R (R Z4000 u8 8) u72 72),Z281,Z281⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R Z4987 u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1965,(R Z6314 u80 80),Z1965,Z1965⟩,⟨(R u113 Z2933 113),(R Z7419 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z519,Z4232,Z519,Z519⟩,⟨Z1408,Z5237,Z1408,Z1408⟩,⟨Z2235,Z6520,Z2235,Z2235⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7566 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z696,(R (R (R Z4752 u8 8) u72 72) u84 84),Z696,Z696⟩,⟨(R u29 Z1507 29),(R Z5757 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2485 u80 80),Z6758,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3531,(R Z7847 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3816,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1091,(R (R Z4870 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1828,(R Z6174 u80 80),Z1828,Z1828⟩,⟨(R u113 Z2720 113),(R Z7076 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4030 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1329,Z5062,Z1329,Z1329⟩,⟨(R (R u39 Z2001 39) u47 47),Z6350,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u60 Z3003 60),(R Z7455 u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z551,(R Z4308 u84 84),Z551,Z551⟩,⟨Z1425,(R Z5353 u84 84),Z1425,Z1425⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z6568 u64 64),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3351,Z7718,Z3351,Z3351⟩⟩,⟨⟨Z776,(R (R Z4772 u8 8) u72 72),Z776,Z776⟩,⟨(R u29 Z1555 29),(R Z5972 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),(R Z6791 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z894,(R (R Z4800 u8 8) u72 72),Z894,Z894⟩,⟨(R (R Z1632 u24 24) u64 64),Z6022,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2554 113),(R Z6838 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3878,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1138,Z4923,Z1138,Z1138⟩,⟨(R u108 Z1858 108),(R Z6230 u64 64),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2784 u120 120),Z7281,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z471,Z4098,Z471,Z471⟩,⟨Z1355,Z5129,Z1355,Z1355⟩,⟨(R u109 Z2121 109),Z6408,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7490,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z579,Z4556,Z579,Z579⟩,⟨(R u29 Z1473 29),Z5443,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2338 45),(R Z6628 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3434,(R Z7758 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z959,(R (R (R Z4822 u8 8) u72 72) u120 120),Z959,Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6072,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),Z6872,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3982 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1179 88),Z4952,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1943,Z6278,Z1943,Z1943⟩,⟨Z2841,(R Z7394 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z499,(R Z4174 u120 120),Z499,Z499⟩,⟨Z1390,(R Z5206 u84 84),Z1390,Z1390⟩,⟨(R (R Z2210 u44 44) u47 47),Z6494,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3209,Z7540,Z3209,Z3209⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4736 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1495 93),(R Z5594 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6684,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨Z3491,Z7806,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,(R (R Z4847 u8 8) u72 72),Z999,Z999⟩,⟨Z1811,Z6136,Z1811,Z1811⟩,⟨(R (R Z2675 u120 120) u124 124),Z7012,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z293,(R (R Z4007 u8 8) u72 72),Z293,Z293⟩,⟨(R u29 Z1255 29),(R Z5008 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,(R Z6326 u80 80),Z1971,Z1971⟩,⟨Z2953,(R Z7435 u80 80),Z2953,Z2953⟩⟩,⟨⟨Z528,Z4246,Z528,Z528⟩,⟨Z1412,Z5263,Z1412,Z1412⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6534,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3320,Z7586,Z3320,Z3320⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4756 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5807 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2500 49),(R Z6764 u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1112,(R (R Z4889 u8 8) u72 72),Z1112,Z1112⟩,⟨Z1837,Z6182,Z1837,Z1837⟩,⟨Z2737,Z7131,Z2737,Z2737⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4034 u8 8) u72 72) u120 120),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1336,Z5071,Z1336,Z1336⟩,⟨(R u39 Z2035 39),Z6362,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u60 Z3009 60),(R Z7459 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z557,Z4377,Z557,Z557⟩,⟨(R u60 Z1429 60),(R Z5361 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2317 109),Z6580,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3357,Z7728,Z3357,Z3357⟩⟩,⟨⟨Z783,(R (R Z4778 u8 8) u72 72),Z783,Z783⟩,⟨(R u29 Z1565 29),Z5986,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),Z6798,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z906,(R (R Z4804 u8 8) u72 72),Z906,Z906⟩,⟨(R u88 Z1643 88),Z6032,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2558 113),Z6846,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3882,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1160,Z4928,Z1160,Z1160⟩,⟨Z1863,Z6238,Z1863,Z1863⟩,⟨(R u63 (R u39 Z2795 39) 63),(R Z7289 u64 64),(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4105 u120 120),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1359,Z5143,Z1359,Z1359⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6418,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7500 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z593,Z4584,Z593,Z593⟩,⟨(R (R u29 Z1483 29) u61 61),Z5501,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2358 109),Z6660,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3456,Z7772,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R (R Z4828 u8 8) u72 72),Z980,Z980⟩,⟨(R Z1734 u42 42),Z6084,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2613 113),Z6879,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z255,(R (R (R Z3988 u8 8) u72 72) u84 84),Z255,Z255⟩,⟨(R u88 Z1184 88),Z4966,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1953,(R Z6294 u80 80),Z1953,Z1953⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7403 u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4191 u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1394,(R Z5218 u120 120),Z1394,Z1394⟩,⟨(R u108 Z2217 108),Z6502,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7544,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4740 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),(R Z5639 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z6696,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,⟨Z3498,(R Z7811 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z87,Z3774,Z87,Z87⟩,⟨Z1009,(R (R Z4854 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1815,Z6150,Z1815,Z1815⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z7023,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4012 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1292 93),(R Z5025 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,(R Z6334 u80 80),Z1975,Z1975⟩,⟨Z2979,(R Z7442 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z536,(R Z4266 u84 84),Z536,Z536⟩,⟨Z1416,(R Z5273 u120 120),Z1416,Z1416⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6546,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3327,(R Z7622 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z729,(R (R Z4762 u8 8) u72 72),Z729,Z729⟩,⟨(R u93 Z1531 93),Z5956,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R Z6780 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3858,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1118 u24 24),(R (R Z4896 u8 8) u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u108 Z1846 108),Z6196,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2750,(R Z7169 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4042 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1343,(R Z5082 u84 84),Z1343,Z1343⟩,⟨Z2044,Z6372,Z2044,Z2044⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7465 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z561,Z4447,Z561,Z561⟩,⟨Z1440,(R (R Z5378 u84 84) u120 120),Z1440,Z1440⟩,⟨(R u109 Z2321 109),Z6588,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,Z7735,Z3375,Z3375⟩⟩,⟨⟨Z790,(R (R (R Z4784 u8 8) u72 72) u84 84),Z790,Z790⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5994,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2525 49),(R Z6805 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3677,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z930 u84 84),(R (R Z4811 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1659,Z6046,Z1659,Z1659⟩,⟨(R u49 Z2579 49),Z6854,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3886,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1169 u24 24),(R Z4937 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6252,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u39 Z2803 39),(R Z7301 u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z488,Z4124,Z488,Z488⟩,⟨Z1369,Z5163,Z1369,Z1369⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6430,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7518,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z600 108),Z4616,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1487 93),Z5526,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6670 u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3463,Z7785,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z985 u84 84),(R (R (R Z4834 u8 8) u72 72) u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u106 Z1749 106),Z6102,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2617 113),(R Z6940 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z3994 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1200,(R Z4975 u120 120),Z1200,Z1200⟩,⟨Z1960,(R Z6306 u80 80),Z1960,Z1960⟩,⟨Z2893,(R Z7412 u80 80),Z2893,Z2893⟩⟩,⟨⟨Z512,Z4210,Z512,Z512⟩,⟨Z1402,Z5225,Z1402,Z1402⟩,⟨(R u108 Z2222 108),Z6514,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7556 u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z685,(R (R Z4746 u8 8) u72 72),Z685,Z685⟩,⟨(R u29 Z1503 29),Z5666,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u108 Z2472 108),(R Z6708 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3506,(R Z7817 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),(R (R Z4862 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z6160,Z1821,Z1821⟩,⟨(R u113 Z2708 113),(R Z7069 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z314,(R (R Z4026 u8 8) u72 72),Z314,Z314⟩,⟨Z1321,(R Z5052 u120 120),Z1321,Z1321⟩,⟨(R u39 Z1987 39),(R Z6342 u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2994 u124 124),(R Z7447 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z545,(R Z4290 u84 84),Z545,Z545⟩,⟨(R u60 Z1420 60),(R Z5340 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R u108 Z2293 108) u124 124),Z6556,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨Z3335,(R Z7696 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4768 u8 8) u72 72) u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1535 93),Z5964,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),(R Z6785 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1125 88),Z4908,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1850,Z6204,Z1850,Z1850⟩,⟨Z2768,(R Z7197 u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z415 1),Z4055,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1347,Z5100,Z1347,Z1347⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6384,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7475 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z565,Z4464,Z565,Z565⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5386 u84 84) u120 120),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2325 109),(R Z6600 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3412,Z7742,Z3412,Z3412⟩⟩,⟨⟨(R Z803 u8 8),(R (R (R Z4788 u8 8) u72 72) u84 84),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u93 Z1590 93),Z6006,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),Z6813,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z4795 u8 8) u72 72) u84 84) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1629 u64 64),Z6016,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2551 113),Z6833,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z161,Z3875,Z161,Z161⟩,⟨(R u88 Z1135 88),(R Z4917 u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u108 Z1855 108),Z6220,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2781 u120 120),(R Z7264 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z455,Z4079,Z455,Z455⟩,⟨Z1352,(R Z5123 u120 120),Z1352,Z1352⟩,⟨(R Z2107 u42 42),(R Z6398 u64 64),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u60 Z3067 60),(R (R Z7485 u64 64) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z573,Z4508,Z573,Z573⟩,⟨(R u29 Z1468 29),Z5422,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),Z6616,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3424,Z7754,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,(R (R Z4817 u8 8) u72 72),Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6066,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),(R Z6862 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3978 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1175 88),(R Z4946 u84 84),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1936,Z6270,Z1936,Z1936⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7384,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z496,Z4167,Z496,Z496⟩,⟨Z1383,(R Z5198 u84 84),Z1383,Z1383⟩,⟨Z2189,Z6444,Z2189,Z2189⟩,⟨Z3206,Z7525,Z3206,Z3206⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4733 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1492 93),Z5549,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),Z6680,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3472,(R Z7796 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,(R (R Z4843 u8 8) u72 72),Z993,Z993⟩,⟨(R u39 Z1770 39),Z6118,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2647,Z7003,Z2647,Z2647⟩⟩,⟨⟨Z282,(R (R Z4002 u8 8) u72 72),Z282,Z282⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R Z4998 u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,⟨Z1966,(R Z6316 u80 80),Z1966,Z1966⟩,⟨Z2942,(R Z7421 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z521,Z4236,Z521,Z521⟩,⟨Z1409,(R Z5254 u120 120),Z1409,Z1409⟩,⟨Z2241,Z6524,Z2241,Z2241⟩,⟨Z3317,Z7580,Z3317,Z3317⟩⟩,⟨⟨Z714,(R (R Z4753 u8 8) u72 72),Z714,Z714⟩,⟨(R u29 Z1508 29),Z5759,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),Z6759,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3533,(R Z7848 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,(R (R Z4871 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1830,(R Z6176 u80 80),Z1830,Z1830⟩,⟨(R u113 Z2726 113),(R Z7078 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z340,(R (R Z4031 u8 8) u72 72),Z340,Z340⟩,⟨Z1330,Z5063,Z1330,Z1330⟩,⟨Z2030,Z6352,Z2030,Z2030⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7456 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z554,Z4336,Z554,Z554⟩,⟨(R u60 Z1426 60),(R Z5354 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2313 109),Z6570,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R Z7722 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z778,(R (R Z4773 u8 8) u72 72),Z778,Z778⟩,⟨(R u29 Z1556 29),Z5974,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z900,(R (R Z4801 u8 8) u72 72),Z900,Z900⟩,⟨(R u88 Z1637 88),Z6024,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2555 113),Z6839,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z165,Z3879,Z165,Z165⟩,⟨Z1140,Z4924,Z1140,Z1140⟩,⟨(R u108 Z1859 108),(R Z6232 u64 64),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2785,(R Z7282 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z473,Z4099,Z473,Z473⟩,⟨Z1356,Z5136,Z1356,Z1356⟩,⟨(R u109 Z2122 109),Z6412,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7493,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z582,Z4567,Z582,Z582⟩,⟨(R u29 Z1474 29),Z5464,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2339 45),Z6654,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3451,Z7761,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,(R (R Z4824 u8 8) u72 72),Z960,Z960⟩,⟨Z1712,Z6078,Z1712,Z1712⟩,⟨(R u113 Z2604 113),(R Z6873 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3983 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1180 88),Z4953,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1946,Z6286,Z1946,Z1946⟩,⟨Z2843,(R Z7397 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u106 Z500 106),(R Z4175 u120 120),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1391,Z5208,Z1391,Z1391⟩,⟨(R (R Z2211 u44 44) u47 47),Z6496,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7541,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4737 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),Z5596,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2457 u44 44) u47 47),(R Z6688 u64 64),(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,⟨Z3493,(R Z7807 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1003,(R (R Z4849 u8 8) u72 72),Z1003,Z1003⟩,⟨(R Z1812 u103 103),Z6140,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7014,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4008 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1281 93),Z5010,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,(R Z6328 u80 80),Z1972,Z1972⟩,⟨(R u60 Z2959 60),(R Z7436 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z531,Z4247,Z531,Z531⟩,⟨Z1413,(R Z5264 u120 120),Z1413,Z1413⟩,⟨(R u108 Z2273 108),Z6536,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3323,(R Z7587 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4757 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1528 93),Z5809,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z6773,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1114,Z1114⟩,⟨(R Z1842 u44 44),Z6184,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2743,(R Z7144 u64 64),Z2743,Z2743⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4035 u8 8) u72 72) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1337,(R Z5075 u84 84),Z1337,Z1337⟩,⟨(R u39 Z2036 39),Z6366,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u63 Z3012 63),(R (R Z7460 u64 64) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z558,Z4427,Z558,Z558⟩,⟨(R u60 Z1431 60),(R Z5373 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2318 109),Z6582,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,(R Z7731 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z784,(R (R Z4779 u8 8) u72 72),Z784,Z784⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5988,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2522,Z6800,Z2522,Z2522⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z907,(R (R Z4807 u8 8) u72 72),Z907,Z907⟩,⟨(R u88 Z1647 88),Z6036,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2575,(R Z6847 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R Z189 u72 72),Z3883,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1164,Z4932,Z1164,Z1164⟩,⟨(R u108 Z1864 108),Z6242,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u63 Z2796 63),(R Z7291 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4107 u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1360,Z5146,Z1360,Z1360⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6420,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7514,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z594,Z4600,Z594,Z594⟩,⟨(R u93 Z1484 93),Z5510,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),Z6662,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3458,Z7774,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3724,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,(R (R Z4829 u8 8) u72 72),Z982,Z982⟩,⟨Z1735,Z6088,Z1735,Z1735⟩,⟨(R u113 Z2614 113),(R Z6883 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z256,(R (R Z3989 u8 8) u72 72),Z256,Z256⟩,⟨Z1186,Z4968,Z1186,Z1186⟩,⟨Z1954,(R Z6296 u80 80),Z1954,Z1954⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7405 u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u106 Z504 106),Z4202,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1395,Z5220,Z1395,Z1395⟩,⟨(R u108 Z2219 108),Z6504,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7545 u64 64),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4741 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,Z5654,Z1500,Z1500⟩,⟨(R u108 Z2466 108),(R Z6700 u64 64),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3500,Z7812,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3793,Z88,Z88⟩,⟨Z1042,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1042,Z1042⟩,⟨(R Z1817 u103 103),Z6152,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7029,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z298,(R (R Z4013 u8 8) u72 72),Z298,Z298⟩,⟨Z1304,Z5027,Z1304,Z1304⟩,⟨Z1976,(R Z6336 u80 80),Z1976,Z1976⟩,⟨(R u106 Z2989 106),(R (R Z7443 u64 64) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z539,(R Z4276 u84 84),Z539,Z539⟩,⟨(R u60 Z1417 60),Z5275,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6548,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3328,Z7625,Z3328,Z3328⟩⟩,⟨⟨(R Z747 u47 47),(R (R Z4763 u8 8) u72 72),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u93 Z1532 93),Z5958,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),(R Z6782 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1119 u24 24),(R (R (R Z4899 u8 8) u72 72) u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1847,Z6198,Z1847,Z1847⟩,⟨Z2754,(R Z7187 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z406,(R (R Z4043 u8 8) u72 72),Z406,Z406⟩,⟨Z1344,(R Z5083 u84 84),Z1344,Z1344⟩,⟨Z2047,Z6378,Z2047,Z2047⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7466 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z562,Z4448,Z562,Z562⟩,⟨Z1442,(R Z5380 u84 84),Z1442,Z1442⟩,⟨(R u109 Z2322 109),Z6592,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3376,Z7736,Z3376,Z3376⟩⟩,⟨⟨Z793,(R (R (R Z4785 u8 8) u72 72) u84 84),Z793,Z793⟩,⟨(R u93 Z1580 93),Z5996,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),Z6807,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z931 u84 84),(R (R Z4813 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6058,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2586 49),(R Z6855 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3938,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R Z1170 u24 24),(R Z4939 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z1905 109),Z6256,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z7305 u80 80),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R u106 Z489 106),Z4140,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1370,(R Z5179 u120 120),Z1370,Z1370⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6432,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7520,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z601 108),Z4676,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1488 93),(R Z5528 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),(R Z6672 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3464,(R Z7786 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z986 u84 84),(R (R Z4836 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1750,Z6106,Z1750,Z1750⟩,⟨Z2628,(R Z6941 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z3996 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u88 Z1229 88),Z4977,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1961,(R Z6308 u80 80),Z1961,Z1961⟩,⟨(R u49 Z2895 49),(R Z7414 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z513,Z4211,Z513,Z513⟩,⟨Z1403,Z5226,Z1403,Z1403⟩,⟨(R u108 Z2223 108),Z6516,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7559,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z688,(R (R (R Z4747 u8 8) u72 72) u120 120),Z688,Z688⟩,⟨(R u29 Z1504 29),Z5670,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u108 Z2473 108),(R Z6710 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3527,Z7835,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),(R (R Z4863 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z6164,Z1822,Z1822⟩,⟨(R u113 Z2713 113),(R Z7071 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z4027 u8 8) u72 72),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1322,(R Z5057 u84 84),Z1322,Z1322⟩,⟨(R u39 Z1996 39),(R Z6344 u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2999,(R Z7451 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z546,(R Z4291 u84 84),Z546,Z546⟩,⟨(R u60 Z1422 60),(R Z5341 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2298 45),Z6560,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3337,(R Z7704 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4769 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1536 93),Z5966,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2513 113),(R Z6787 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1128,Z4909,Z1128,Z1128⟩,⟨Z1851,Z6210,Z1851,Z1851⟩,⟨Z2769,(R Z7200 u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z434 65),Z4056,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z5104,Z1348,Z1348⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6386,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z3051 u127 127),(R Z7477 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z566,Z4471,Z566,Z566⟩,⟨(R Z1462 u124 124),(R Z5388 u84 84),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2326 109),Z6606,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3413,Z7743,Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4789 u8 8) u72 72) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z6008,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),(R Z6817 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4797 u8 8) u72 72) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1630 u24 24) u64 64),Z6018,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2552 113),Z6834,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z162 u8 8),Z3876,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1136 88),Z4919,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1856,Z6224,Z1856,Z1856⟩,⟨(R Z2782 u120 120),Z7266,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,⟨Z1353,Z5125,Z1353,Z1353⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6400 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7486 u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z576,Z4535,Z576,Z576⟩,⟨(R u29 Z1469 29),Z5429,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2333 45),Z6620,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3427,Z7755,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z941,(R (R Z4820 u8 8) u72 72),Z941,Z941⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6068,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),Z6869,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3979 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1177 88),(R Z4947 u84 84),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1937,Z6272,Z1937,Z1937⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7387 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z497,Z4168,Z497,Z497⟩,⟨Z1388,(R Z5199 u84 84),Z1388,Z1388⟩,⟨Z2203,(R Z6446 u64 64),Z2203,Z2203⟩,⟨Z3207,Z7531,Z3207,Z3207⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4734 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1493 93),Z5557,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),Z6681,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3488,Z7803,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z997,(R (R Z4844 u8 8) u72 72),Z997,Z997⟩,⟨(R u39 Z1783 39),Z6126,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u60 Z2648 60),(R Z7008 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z290,(R (R Z4005 u8 8) u72 72),Z290,Z290⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),Z5003,(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,⟨Z1968,(R Z6318 u80 80),Z1968,Z1968⟩,⟨Z2946,(R (R Z7422 u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z522,(R Z4238 u120 120),Z522,Z522⟩,⟨Z1410,Z5258,Z1410,Z1410⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6528,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3318,Z7582,Z3318,Z3318⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4754 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1509 29),(R Z5775 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2497 49),Z6762,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3536,(R Z7851 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1101,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1101,Z1101⟩,⟨Z1831,Z6178,Z1831,Z1831⟩,⟨Z2734,(R Z7080 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z343,(R (R Z4032 u8 8) u72 72),Z343,Z343⟩,⟨Z1333,Z5068,Z1333,Z1333⟩,⟨(R u39 Z2032 39),Z6358,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7457 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z555,(R Z4356 u120 120),Z555,Z555⟩,⟨Z1427,(R Z5357 u84 84),Z1427,Z1427⟩,⟨(R u109 Z2315 109),Z6572,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3353,Z7725,Z3353,Z3353⟩⟩,⟨⟨Z780,(R (R Z4774 u8 8) u72 72),Z780,Z780⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5978,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2518 113),Z6793,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z901,(R (R Z4802 u8 8) u72 72),Z901,Z901⟩,⟨Z1639,(R Z6026 u64 64),Z1639,Z1639⟩,⟨(R u113 Z2556 113),Z6840,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z166 u8 8),Z3880,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1146,Z4926,Z1146,Z1146⟩,⟨(R u108 Z1861 108),(R Z6234 u80 80),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2786 u120 120),Z7285,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z476,Z4103,Z476,Z476⟩,⟨Z1357,Z5138,Z1357,Z1357⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6414,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7495,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z588 u44 44),Z4568,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u29 Z1475 29),Z5476,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6656,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3452,Z7770,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z962,(R (R Z4826 u8 8) u72 72),Z962,Z962⟩,⟨Z1731,Z6080,Z1731,Z1731⟩,⟨(R u113 Z2605 113),Z6876,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z244,(R (R Z3984 u8 8) u72 72),Z244,Z244⟩,⟨(R u88 Z1181 88),Z4954,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1948,Z6288,Z1948,Z1948⟩,⟨Z2846,(R Z7398 u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u106 Z501 106),(R Z4176 u120 120),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1392,Z5211,Z1392,Z1392⟩,⟨(R (R Z2212 u44 44) u47 47),Z6498,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7542,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4738 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),Z5611,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z6692,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,⟨Z3495,Z7809,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3771,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1004,(R (R Z4850 u8 8) u72 72),Z1004,Z1004⟩,⟨(R Z1813 u103 103),Z6146,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7015 u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4010 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1286 93),Z5015,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1973,(R Z6330 u80 80),Z1973,Z1973⟩,⟨(R Z2971 u42 42),(R Z7438 u80 80),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z533,Z4248,Z533,Z533⟩,⟨Z1414,Z5266,Z1414,Z1414⟩,⟨(R u108 Z2275 108),Z6538,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3325,Z7610,Z3325,Z3325⟩⟩,⟨⟨Z722,(R (R Z4758 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1529 93),(R Z5864 u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2506 113),(R Z6778 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1116 u24 24),(R (R Z4892 u8 8) u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1844 u44 44),Z6190,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2748,Z7148,Z2748,Z2748⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z4036 u8 8) u72 72) u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1341,(R Z5078 u84 84),Z1341,Z1341⟩,⟨(R u39 Z2038 39),Z6368,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u63 Z3018 63),(R Z7462 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z559,Z4432,Z559,Z559⟩,⟨(R u60 Z1432 60),(R Z5376 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2319 109),Z6584,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3372,(R Z7732 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z787,(R (R (R Z4780 u8 8) u72 72) u120 120),Z787,Z787⟩,⟨(R u29 Z1567 29),Z5990,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),Z6801,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3658,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,(R (R Z4808 u8 8) u72 72),Z908,Z908⟩,⟨(R u88 Z1650 88),(R Z6042 u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2576 49),Z6848,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3884,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1165,(R Z4933 u120 120),Z1165,Z1165⟩,⟨Z1867,Z6244,Z1867,Z1867⟩,⟨(R u39 Z2797 39),(R Z7298 u80 80),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z485 u42 42),Z4114,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1362,(R Z5153 u120 120),Z1362,Z1362⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6426,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3158,Z7516,Z3158,Z3158⟩⟩,⟨⟨(R u108 Z595 108),Z4604,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1485 93),Z5511,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6664,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3460,(R Z7775 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z983 u84 84),(R (R Z4832 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1736 u42 42),Z6092,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2615 113),Z6895,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z264,(R (R Z3990 u8 8) u72 72),Z264,Z264⟩,⟨Z1187,Z4970,Z1187,Z1187⟩,⟨Z1956,(R Z6298 u80 80),Z1956,Z1956⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7409 u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u106 Z505 106),Z4203,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1396,Z5223,Z1396,Z1396⟩,⟨(R u108 Z2220 108),Z6510,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3306,Z7552,Z3306,Z3306⟩⟩,⟨⟨Z671,(R (R Z4742 u8 8) u72 72),Z671,Z671⟩,⟨(R u29 Z1501 29),Z5661,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u108 Z2467 108),Z6704,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3503,Z7813,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),(R (R Z4857 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,Z6154,Z1818,Z1818⟩,⟨Z2681,(R Z7033 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4014 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1307,(R Z5043 u120 120),Z1307,Z1307⟩,⟨(R u39 Z1983 39),(R Z6338 u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2990,(R Z7444 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z543,(R Z4277 u84 84),Z543,Z543⟩,⟨Z1418,(R Z5317 u84 84),Z1418,Z1418⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6550,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3331,(R Z7629 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z748 u47 47),(R (R (R Z4764 u8 8) u72 72) u120 120),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u93 Z1533 93),Z5960,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),(R Z6783 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1121 u24 24),Z4904,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1848,Z6200,Z1848,Z1848⟩,⟨Z2755,(R Z7193 u80 80),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4044 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,(R (R Z5084 u84 84) u120 120),Z1345,Z1345⟩,⟨(R Z2056 u8 8),Z6380,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7467 u64 64) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z563,(R Z4454 u120 120),Z563,Z563⟩,⟨Z1445,(R Z5384 u84 84),Z1445,Z1445⟩,⟨(R u109 Z2323 109),Z6596,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3378,Z7739,Z3378,Z3378⟩⟩,⟨⟨Z796,(R (R (R Z4786 u8 8) u72 72) u84 84),Z796,Z796⟩,⟨(R u93 Z1581 93),Z5998,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),Z6810,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z932 u84 84),(R (R Z4814 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6060,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),Z6857,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z194,(R (R Z3974 u8 8) u72 72),Z194,Z194⟩,⟨(R Z1171 u24 24),(R Z4940 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z1906 109),Z6258,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7312,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z491,Z4147,Z491,Z491⟩,⟨Z1380,(R Z5188 u120 120),Z1380,Z1380⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6434,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3195,(R Z7521 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z605,Z4686,Z605,Z605⟩,⟨(R u93 Z1489 93),Z5533,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),Z6674,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3465,Z7789,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z988,(R (R Z4838 u8 8) u72 72),Z988,Z988⟩,⟨(R u106 Z1756 106),(R Z6110 u80 80),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u60 Z2639 60),(R Z6944 u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z3998 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z4980,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1962,(R Z6310 u80 80),Z1962,Z1962⟩,⟨(R u113 Z2921 113),(R Z7415 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z517,Z4216,Z517,Z517⟩,⟨Z1406,Z5233,Z1406,Z1406⟩,⟨(R u108 Z2224 108),Z6517,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7563 u64 64),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z694,(R (R Z4749 u8 8) u72 72),Z694,Z694⟩,⟨(R u29 Z1505 29),(R Z5694 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2475,(R Z6712 u64 64),Z2475,Z2475⟩,⟨Z3528,Z7844,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3810,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z4864 u8 8) u72 72) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,(R Z6168 u64 64),Z1824,Z1824⟩,⟨(R u113 Z2714 113),(R Z7073 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4028 u8 8) u72 72),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1323,Z5058,Z1323,Z1323⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R Z6346 u64 64) u80 80),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7452 u64 64) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z548,(R (R Z4298 u84 84) u120 120),Z548,Z548⟩,⟨(R u60 Z1423 60),(R Z5342 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2299 45),Z6564,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3339,Z7707,Z3339,Z3339⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4770 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1553,Z5968,Z1553,Z1553⟩,⟨(R u113 Z2514 113),(R Z6788 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3578⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,⟨(R u88 Z1132 88),Z4910,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u108 Z1852 108),Z6212,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2770,Z7207,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),Z4065,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,Z5106,Z1349,Z1349⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6388,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u60 Z3054 60),(R Z7481 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z567,Z4490,Z567,Z567⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5403 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2328 109),Z6608,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3417,Z7744,Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4790 u8 8) u72 72) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),Z6010,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),Z6829,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,(R (R Z4799 u8 8) u72 72),Z883,Z883⟩,⟨(R (R Z1631 u24 24) u64 64),Z6020,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2553 113),Z6837,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3877,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 Z1137 88),Z4922,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1857,Z6228,Z1857,Z1857⟩,⟨(R Z2783 u120 120),Z7270,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z460,Z4088,Z460,Z460⟩,⟨Z1354,Z5127,Z1354,Z1354⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6406,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7488 u64 64) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z577,Z4553,Z577,Z577⟩,⟨(R u29 Z1470 29),Z5434,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),Z6624,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3432,Z7757,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3706,Z35,Z35⟩,⟨Z957,(R (R Z4821 u8 8) u72 72),Z957,Z957⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6070,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),Z6871,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3980 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1178 88),(R (R Z4948 u84 84) u120 120),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1940,Z6274,Z1940,Z1940⟩,⟨(R (R Z2839 u103 103) u127 127),Z7390,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4172,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1389,(R (R Z5204 u84 84) u120 120),Z1389,Z1389⟩,⟨Z2209,(R Z6448 u64 64),Z2209,Z2209⟩,⟨Z3208,Z7533,Z3208,Z3208⟩⟩,⟨⟨Z618,(R (R (R Z4735 u8 8) u72 72) u84 84),Z618,Z618⟩,⟨(R u93 Z1494 93),(R Z5577 u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z6682,Z2435,Z2435⟩,⟨Z3489,Z7804,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z998,(R (R (R Z4845 u8 8) u72 72) u120 120),Z998,Z998⟩,⟨Z1789,Z6132,Z1789,Z1789⟩,⟨Z2651,Z7010,Z2651,Z2651⟩⟩,⟨⟨Z291,(R (R Z4006 u8 8) u72 72),Z291,Z291⟩,⟨Z1254,Z5007,Z1254,Z1254⟩,⟨Z1969,(R Z6320 u80 80),Z1969,Z1969⟩,⟨(R u60 Z2947 60),(R Z7434 u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z524,(R Z4239 u120 120),Z524,Z524⟩,⟨Z1411,Z5259,Z1411,Z1411⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6532 u64 64),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3319,Z7583,Z3319,Z3319⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4755 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1510 29),Z5777,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2498 49),(R Z6763 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1105,(R (R Z4874 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1834,Z6180,Z1834,Z1834⟩,⟨Z2736,Z7087,Z2736,Z2736⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4033 u8 8) u72 72) u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1335,(R Z5069 u120 120),Z1335,Z1335⟩,⟨(R u39 Z2033 39),Z6360,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u60 Z3007 60),(R Z7458 u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z556,Z4364,Z556,Z556⟩,⟨(R u60 Z1428 60),(R (R Z5359 u84 84) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2316 109),Z6578,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3355,(R Z7726 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z781,(R (R Z4775 u8 8) u72 72),Z781,Z781⟩,⟨(R u29 Z1564 29),Z5980,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z6795,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3652,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z904,(R (R Z4803 u8 8) u72 72),Z904,Z904⟩,⟨(R u88 Z1641 88),(R Z6028 u64 64),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2557 113),Z6842,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3881,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1148,Z4927,Z1148,Z1148⟩,⟨(R u108 Z1862 108),(R Z6236 u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2787,(R Z7286 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z480,Z4104,Z480,Z480⟩,⟨Z1358,Z5142,Z1358,Z1358⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6416,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7496,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z591 u44 44),Z4572,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u29 Z1477 29),(R Z5499 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),Z6658,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3454,Z7771,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3721,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,(R (R Z4827 u8 8) u72 72),Z979,Z979⟩,⟨(R Z1733 u42 42),Z6082,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2612 113),(R Z6877 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z247,(R (R (R Z3986 u8 8) u72 72) u84 84),Z247,Z247⟩,⟨(R u88 Z1182 88),(R Z4962 u120 120),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1951,(R Z6292 u64 64),Z1951,Z1951⟩,⟨Z2852,(R Z7400 u80 80),Z2852,Z2852⟩⟩,⟨⟨Z502,Z4184,Z502,Z502⟩,⟨Z1393,Z5212,Z1393,Z1393⟩,⟨(R (R Z2214 u44 44) u47 47),Z6500,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7543,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4739 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),Z5615,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2459 u47 47) u64 64),Z6693,(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,⟨Z3496,Z7810,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,(R (R Z4853 u8 8) u72 72),Z1005,Z1005⟩,⟨(R Z1814 u103 103),Z6148,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7022,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4011 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1287 93),Z5019,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,(R Z6332 u80 80),Z1974,Z1974⟩,⟨(R u106 Z2978 106),(R Z7439 u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z534,(R Z4256 u84 84),Z534,Z534⟩,⟨Z1415,Z5271,Z1415,Z1415⟩,⟨(R u108 Z2277 108),Z6540,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3326,Z7618,Z3326,Z3326⟩⟩,⟨⟨Z724,(R (R Z4759 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1530 93),Z5954,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),(R Z6779 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1117 u24 24),(R (R (R Z4894 u8 8) u72 72) u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1845,Z6192,Z1845,Z1845⟩,⟨Z2749,Z7165,Z2749,Z2749⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4041 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1342,(R Z5079 u84 84),Z1342,Z1342⟩,⟨Z2042,Z6370,Z2042,Z2042⟩,⟨Z3045,(R Z7464 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z560,Z4446,Z560,Z560⟩,⟨(R u60 Z1433 60),(R Z5377 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2320 109),Z6586,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,Z7733,Z3373,Z3373⟩⟩,⟨⟨Z789,(R (R Z4782 u8 8) u72 72),Z789,Z789⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5992,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2524 49),Z6802,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R (R (R Z4809 u8 8) u72 72) u120 120),Z926,Z926⟩,⟨(R Z1655 u80 80),(R Z6044 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2578 49),Z6850,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3885,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1167,Z4935,Z1167,Z1167⟩,⟨Z1871,Z6250,Z1871,Z1871⟩,⟨(R u63 (R u39 Z2801 39) 63),(R Z7299 u80 80),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z486,Z4123,Z486,Z486⟩,⟨Z1368,Z5155,Z1368,Z1368⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6428,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7517,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4608 u120 120),Z599,Z599⟩,⟨(R u93 Z1486 93),Z5521,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6668,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3462,Z7782,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z984 u84 84),(R (R Z4833 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1737 u42 42),(R Z6100 u64 64),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2616 113),(R Z6937 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z267,(R (R Z3992 u8 8) u72 72),Z267,Z267⟩,⟨Z1193,Z4973,Z1193,Z1193⟩,⟨Z1957,(R Z6300 u80 80),Z1957,Z1957⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7410 u64 64) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z506,Z4204,Z506,Z506⟩,⟨Z1400,Z5224,Z1400,Z1400⟩,⟨(R u108 Z2221 108),Z6512,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7555,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z682,(R (R Z4745 u8 8) u72 72),Z682,Z682⟩,⟨(R u29 Z1502 29),Z5663,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2469,(R Z6706 u64 64),Z2469,Z2469⟩,⟨Z3505,Z7815,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3795,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),(R (R Z4859 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,Z6156,Z1819,Z1819⟩,⟨(R u49 Z2682 49),(R Z7036 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,(R (R Z4016 u8 8) u72 72),Z300,Z300⟩,⟨Z1315,(R Z5047 u120 120),Z1315,Z1315⟩,⟨(R u39 Z1984 39),(R Z6340 u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u106 Z2991 106),(R Z7445 u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z544,(R Z4280 u84 84),Z544,Z544⟩,⟨Z1419,(R Z5330 u84 84),Z1419,Z1419⟩,⟨(R u108 Z2286 108),Z6552,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3333,(R Z7632 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R Z750 u47 47),(R (R Z4766 u8 8) u72 72),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1534 93),Z5962,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),(R Z6784 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1122 88),Z4907,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u108 Z1849 108),Z6202,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2757,(R Z7196 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z414 1),Z4052,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1346,(R Z5086 u84 84),Z1346,Z1346⟩,⟨Z2067,Z6382,Z2067,Z2067⟩,⟨(R Z3049 u124 124),(R Z7474 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z564,(R Z4455 u120 120),Z564,Z564⟩,⟨Z1451,(R Z5385 u84 84),Z1451,Z1451⟩,⟨(R u109 Z2324 109),(R Z6598 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3382,(R Z7740 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R Z802 u8 8),(R (R (R Z4787 u8 8) u72 72) u84 84),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u93 Z1582 93),Z6000,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2528 49),Z6812,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3686,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z933 u84 84),(R (R Z4815 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6062,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),Z6859,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3975 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1172 u24 24),(R Z4941 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1920 u103 103),Z6260,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7373,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4152,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1381,(R Z5196 u84 84),Z1381,Z1381⟩,⟨(R u106 Z2182 106),Z6436,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3196,Z7522,Z3196,Z3196⟩⟩,⟨⟨(R u108 Z606 108),Z4687,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1490 93),Z5540,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),Z6676,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3467,Z7792,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z991,(R (R Z4839 u8 8) u72 72),Z991,Z991⟩,⟨Z1761,(R Z6112 u80 80),Z1761,Z1761⟩,⟨(R u60 Z2645 60),(R (R Z6945 u64 64) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z3999 u8 8) u72 72),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),Z4981,(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,⟨Z1963,(R Z6312 u80 80),Z1963,Z1963⟩,⟨(R u113 Z2928 113),(R Z7417 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z518,Z4230,Z518,Z518⟩,⟨Z1407,Z5235,Z1407,Z1407⟩,⟨(R u108 Z2225 108),Z6518,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7565 u64 64),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z695,(R (R Z4751 u8 8) u72 72),Z695,Z695⟩,⟨(R u29 Z1506 29),Z5723,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u108 Z2478 108),(R Z6730 u64 64),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3530,Z7846,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),(R (R Z4866 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z6170,Z1825,Z1825⟩,⟨(R u113 Z2719 113),(R Z7074 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4029 u8 8) u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1327,Z5061,Z1327,Z1327⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R Z6348 u64 64) u80 80),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u60 Z3002 60),(R Z7453 u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z550,(R (R Z4300 u84 84) u120 120),Z550,Z550⟩,⟨Z1424,(R Z5352 u84 84),Z1424,Z1424⟩,⟨(R u45 Z2306 45),(R Z6566 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3341,(R Z7711 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4771 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5970 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),(R Z6790 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3579⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨(R u88 Z1133 88),Z4912,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u108 Z1853 108),Z6214,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2777,Z7243,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z446 65),Z4075,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,Z5115,Z1350,Z1350⟩,⟨(R (R Z2082 u72 72) u120 120),Z6392,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u60 Z3056 60),(R (R Z7482 u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z568,Z4492,Z568,Z568⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5404 u84 84) u120 120),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2329,Z6610,Z2329,Z2329⟩,⟨Z3418,Z7746,Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4793 u8 8) u72 72) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z6012,Z1606,Z1606⟩,⟨(R u113 Z2549 113),Z6830,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33444 ok33444)
