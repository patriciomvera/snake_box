import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s35895 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 9076689887159191650340) (lf 57349)) (node (lf 1062944631225090188) (lf 7379472340983537303592) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 42336231399437) (lf 1144019866924728384) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 138005084799024) (lf 15906726059) (lf 15906726059))) (node (node (lf 110512261111941) (lf 3506557) (lf 8560226106682844512324) (lf 110512261111941)) (node (lf 1396180759832092722) (lf 9371729710346070769708) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 64327135043605) (lf 16643981390) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028021) (lf 129756868862060) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 434197) (lf 13087801408) (lf 434197) (lf 434197)) (node (lf 8389107765) (lf 9371756733043346669614) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 1130481581190922252) (lf 6241820749) (lf 6241820749)) (node (lf 136904835801273) (lf 828752500785184780) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88255274414894044026257412) (lf 7895981169550786134046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 918844288368394372) (lf 12080234548) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 138003206012948) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 882806691967041556) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3424599) (lf 108863999754288) (lf 1597587)) (node (lf 1071961176664260750) (lf 810740297540993064) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306960662733) (lf 918844280381472840) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127590605) (lf 138004682702958) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5167751181) (lf 107212987547678) (lf 1062968273274765392) (lf 5167751181)) (node (lf 16577388695) (lf 7896071249239915102252) (lf 16577388695) (lf 16577388695)) (node (lf 135804250415303) (lf 123159664394326) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975031351) (lf 1099008061853302892) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47830836371475) (lf 112163272949836) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228309023) (lf 112161863598126) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 1130517865075179532) (lf 8523604055) (lf 8523604055)) (node (lf 16980549869) (lf 8560181039900245147660) (lf 16980549869) (lf 16980549869))) (node (node (lf 15503581353) (lf 98966650126366) (lf 15503581353) (lf 15503581353)) (node (lf 8486466154191170060422) (lf 7896071254737473241142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 891797948437413910) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 7305649325995941199894) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 1062963868517138480) (lf 10000375941)) (node (lf 12282388627) (lf 109962437656616) (lf 12282388627) (lf 12282388627)) (node (lf 43435743043599) (lf 136352864600136) (lf 43435743043599) (lf 43435743043599)) (node (lf 13503516619794991923246) (lf 1098986071620747332) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9961593105863866925062) (lf 11274616867) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1116998273120764072) (lf 9150503889449974857772) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 136904298930377) (lf 1130480481410842632) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204310323415) (lf 936823494652854280) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 153933104447496) (lf 688195) (lf 153933104447496) (lf 153933104447496)) (node (lf 1581121) (lf 9371909855430677545006) (lf 1581121) (lf 1581121)) (node (lf 193520556802128) (lf 85221681004558) (lf 193520556802128) (lf 193520556802128)) (node (lf 17114833121) (lf 7674584203072756809742) (lf 17114833121) (lf 17114833121))) (node (node (lf 12416524453) (lf 105563719991326) (lf 12416524453) (lf 12416524453)) (node (lf 128106595147973) (lf 1116992771199713334) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 1130511269615927332) (lf 16577847527) (lf 16577847527)) (node (lf 3178801) (lf 1071975468637208598) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3482023) (lf 1062963873617641552) (lf 1122439)) (node (lf 134702859493557) (lf 1144006672785244200) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027432137) (lf 117661435084876) (lf 14027432137) (lf 14027432137)) (node (lf 16309182643) (lf 1107994370387132486) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155209) (lf 1144021519279570988) (lf 1155209) (lf 1155209)) (node (lf 1564827) (lf 9298122878036193493036) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 936833943771676680) (lf 1810587) (lf 1810587)) (node (lf 136905775554745) (lf 8707754990291166740488) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1288081174635470870) (lf 16912449571) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1614019) (lf 864790090139303988) (lf 1614019) (lf 1614019)) (node (lf 843811) (lf 1098963530759962638) (lf 843811) (lf 843811)) (node (lf 3187075) (lf 972891878251429902) (lf 3187075) (lf 3187075))) (node (node (lf 11745452171) (lf 10603888670) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 7896107289032050409536) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915945) (lf 12349300784) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408193) (lf 118759605174308) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286727) (lf 3359055) (lf 8781587017975575740452) (lf 286727)) (node (lf 1433647) (lf 7895981175048344272936) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 1144019866924777536) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 138001864130628) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739467) (lf 3408255) (lf 1044953873959944260) (lf 1006739467)) (node (lf 12416639155) (lf 8264952087519248678956) (lf 12416639155) (lf 12416639155)) (node (lf 12544308438262509764628) (lf 14362001492) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9298276040563618513076) (lf 138005085618292) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 98966046916740) (lf 918844288233209928) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953559221) (lf 7896026214343152943150) (lf 12953559221) (lf 12953559221)) (node (lf 761933) (lf 1130485979237498892) (lf 761933) (lf 761933)) (node (lf 1040507) (lf 972867688861040652) (lf 1040507) (lf 1040507))) (node (node (lf 125906229469349) (lf 6715398556030482104350) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 117659824472116) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1130533258775068692) (lf 7047258149) (lf 7047258149)) (node (lf 3195149) (lf 1044936278552674324) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 129754720993328) (lf 1409359877)) (node (lf 35737416605737) (lf 819747496393097256) (lf 35737416605737) (lf 35737416605737)) (node (lf 130305886822541) (lf 1144024264971239496) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598604) (lf 891820488761327684) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112711552835723) (lf 1135014319085289502) (lf 8707908152260916215888) (lf 112711552835723)) (node (lf 136901614297269) (lf 9371810775139363586092) (lf 136901614297269) (lf 136901614297269)) (node (lf 118211661586583) (lf 136354475212896) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204444672243) (lf 1099009161364930670) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118209782145171) (lf 1135019269370642508) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341855) (lf 11677581358) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 1130531059214909452) (lf 8523603999) (lf 8523603999)) (node (lf 9335178535360133824700) (lf 1062968268711362572) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12282355847) (lf 7527091324072197799966) (lf 12282355847) (lf 12282355847)) (node (lf 57729259987013) (lf 900819986267308086) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 138003206029334) (lf 15369543845) (lf 15369543845)) (node (lf 3408159) (lf 101165136478230) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 134154915053616) (lf 13221666949)) (node (lf 1482805) (lf 7896125290236420390952) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465358) (lf 9372062992111659581512) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696983726) (lf 936857584546742342) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671480967) (lf 878297596391964716) (lf 10671480967) (lf 10671480967)) (node (lf 516147) (lf 963864884029276204) (lf 516147) (lf 516147)) (node (lf 1117015867454570696) (lf 1130484879457419272) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9372063017957968363734) (lf 936849886690279432) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 18790645768) (lf 139646433132611) (lf 18790645768) (lf 18790645768)) (node (lf 1441187619047702576) (lf 138550143057966) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305041) (lf 1130511268139532302) (lf 15101305041) (lf 15101305041)) (node (lf 17114603713) (lf 8781388847497343172622) (lf 17114603713) (lf 17114603713))) (node (node (lf 15637881001) (lf 918821190637289502) (lf 15637881001) (lf 15637881001)) (node (lf 114912455614601) (lf 12214501430) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023655) (lf 1130517866685792292) (lf 2023655) (lf 2023655)) (node (lf 3326257) (lf 882795691481890852) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13355835527) (lf 3162487) (lf 134154915610740) (lf 13355835527)) (node (lf 103915996881045) (lf 9298167911833444024360) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 9150593979034708475980) (lf 1728595) (lf 1728595)) (node (lf 68727329415253) (lf 1044949473161969744) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114358739894408) (lf 918841538447507508) (lf 114358739894408) (lf 114358739894408)) (node (lf 2056371) (lf 9298167914032467279916) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 138003205914632) (lf 1826971) (lf 1826971)) (node (lf 136905775456473) (lf 1062968268442927112) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1581215) (lf 1144052856904466556) (lf 1581215) (lf 1581215)) (node (lf 1613893) (lf 9371810779537410097204) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 738675560972320788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 7305586274501646270484) (lf 3260675) (lf 3260675))) (node (node (lf 24741897609229) (lf 8265105202209998159902) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262138234951729288) (lf 7896125303430559924288) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108474212521) (lf 108862053597232) (lf 128108474212521) (lf 128108474212521)) (node (lf 3547567) (lf 7305793448880598712356) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1062968270321975332) (lf 1138821)) (node (lf 11142328850567662002218) (lf 9297933724652820332584) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 100344827939109294114947084) (lf 123158187999296) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429645) (lf 138002669437008) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11476787339) (lf 3539327) (lf 972891882009526342) (lf 11476787339)) (node (lf 135802505339063) (lf 7527091331768779194412) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426780905495) (lf 15033172052) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135043461982748852) (lf 1130533264412213352) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 98966046916740) (lf 109964249694280) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980091053) (lf 9371765740242601426990) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 137998104920076) (lf 16980353229) (lf 16980353229)) (node (lf 2089211) (lf 118756651433996) (lf 2089211) (lf 2089211))) (node (node (lf 125906229436549) (lf 9297942726354516951070) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768226848834) (lf 9298167918430513791028) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564549) (lf 1107970730417373204) (lf 7852564549) (lf 7852564549)) (node (lf 3211535) (lf 8707745989688981749780) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 936856480001851440) (lf 2483134469)) (node (lf 1369129474381430824) (lf 9371765736944066543656) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8707854109071898132620) (lf 1135017065582329928) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 118760410406980) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552835717) (lf 783718697226534947) (lf 1108013066178445416) (lf 112711552835717)) (node (lf 106115288703145) (lf 7896107278036934131756) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798002144061571270) (lf 9372063005305799114848) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204444672215) (lf 972858892499451912) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782145159) (lf 123158389325902) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114341567) (lf 963865983540953134) (lf 17114341567) (lf 17114341567)) (node (lf 14967038111) (lf 1130534357749841932) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544902529118) (lf 828743704826249230) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 126455515512966) (lf 100066161770526) (lf 126455515512966) (lf 126455515512966)) (node (lf 57729259986953) (lf 918834384776822838) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 1071941933532561430) (lf 7986815079) (lf 7986815079)) (node (lf 3178789) (lf 118759605059606) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3244397) (lf 118760410644548) (lf 1006706695)) (node (lf 11363716799950764785684) (lf 9298077839840896450600) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 53331750412365) (lf 1117004865827618892) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144045712696983726) (lf 1044943975603830854) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96217938911367) (lf 918828887084204067) (lf 96217938911367) (lf 96217938911367)) (node (lf 11585104751533025017898) (lf 1144008871808450604) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1007709) (lf 85221278351368) (lf 1007709) (lf 1007709)) (node (lf 9372063017957162926262) (lf 7305793433487435923464) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 6241296397) (lf 1117010368419266646) (lf 6241296397) (lf 6241296397)) (node (lf 12953559225) (lf 7084369478396991160372) (lf 12953559225) (lf 12953559225)) (node (lf 1843417) (lf 1130517865209397262) (lf 1843417) (lf 1843417)) (node (lf 16711950529) (lf 936826793187737614) (lf 16711950529) (lf 16711950529))) (node (node (lf 128104447385737) (lf 9150503881753393463326) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013061) (lf 117659958689846) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500509225) (lf 1130531060825522212) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359031) (lf 1044925280483147812) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3424633) (lf 1108013064030961768) (lf 1122313)) (node (lf 9002857885867424759972) (lf 139649252048936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102158438002440724053245970) (lf 117653516222542) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329169461) (lf 1071971070926241872) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 1135006070465912884) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150015983770) (lf 139649520484396) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 1130533257969762312) (lf 2056395) (lf 2056395)) (node (lf 16712114393) (lf 9076861008551869251592) (lf 16712114393) (lf 16712114393))) (node (node (lf 303139) (lf 756691604051656734) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 9298059832039456702516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 138001058529300) (lf 1876163) (lf 1876163)) (node (lf 3416479) (lf 828752501322055700) (lf 3416479) (lf 3416479))) (node (node (lf 59926672416781) (lf 9150593953745941037086) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302231115) (lf 9298077853035035983936) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 14496784432) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293509) (lf 8781532974780047196196) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 8781695104366632828964) (lf 1204359)) (node (lf 16040452267) (lf 8264925063722461151272) (lf 16040452267) (lf 16040452267)) (node (lf 130305886871693) (lf 138551351017536) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429720636300764741676) (lf 138004280049768) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3020005387) (lf 878296495940796446) (lf 1071975471858434118) (lf 3020005387)) (node (lf 12282388631) (lf 9297978762848117375020) (lf 12282388631) (lf 12282388631)) (node (lf 119311441748119) (lf 16643981396) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827109511223) (lf 1130537662458789992) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 2080563207) (lf 13423370312) (lf 2080563207) (lf 2080563207)) (node (lf 4362592303) (lf 9150449847353957941294) (lf 4362592303) (lf 4362592303)) (node (lf 6510338127) (lf 1130511268005314572) (lf 6510338127) (lf 6510338127)) (node (lf 68727329366077) (lf 7305793435686459179020) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1026919682362613892) (lf 810734799580200990) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127008023060679) (lf 139650057355316) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 101165472858134) (lf 16443580645) (lf 16443580645)) (node (lf 3424537) (lf 9076861015148939018260) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 118760543928368) (lf 9463472261)) (node (lf 92487031301390908245950482) (lf 7527172394363048755240) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523106831) (lf 123158724870216) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826438291503) (lf 1062957274601717828) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 25840603750407) (lf 918841537642201128) (lf 9076897092324469669996) (lf 25840603750407)) (node (lf 864792845495992488) (lf 918828887621337132) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9076798002144061472918) (lf 85221547401228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775308983) (lf 7674584199774221926408) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963870385950048390) (lf 139651063988302) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819226783) (lf 1135002771931168814) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 698139315632504846) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114783983) (lf 738668407435853838) (lf 17114783983) (lf 17114783983))) (node (node (lf 26940786647049) (lf 7379562407478526738462) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874249) (lf 112162400469046) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 137999715532836) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 8707745990788493377558) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764852231) (lf 3244399) (lf 118760544862278) (lf 4764852231)) (node (lf 99517816152213) (lf 11274928168) (lf 99517816152213) (lf 99517816152213)) (node (lf 1513254010252525640) (lf 1008918473160163404) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16577896691) (lf 1071965573368102982) (lf 16577896691) (lf 16577896691))) (node (node (lf 14026924173) (lf 963877534184423468) (lf 14026924173) (lf 14026924173)) (node (lf 1548443) (lf 1135001672419541036) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 882790748243132424) (lf 1827037) (lf 1827037)) (node (lf 206716307161204) (lf 8707745983091911983112) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 156136825651212) (lf 15033983072) (lf 156136825651212) (lf 156136825651212)) (node (lf 565315) (lf 8264961099116549947444) (lf 565315) (lf 565315)) (node (lf 827459) (lf 1062934733740933134) (lf 827459) (lf 827459)) (node (lf 139654889996480) (lf 972885281181564942) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 3154485291) (lf 10603839518) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 138550679928886) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751456828358694338600) (lf 1130534359360454692) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391803) (lf 1107975676205858852) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11342520455) (lf 3375485) (lf 972886384317087812) (lf 11342520455)) (node (lf 9002857885867424645268) (lf 783720898799976492) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1089988771729391762) (lf 139646433132622) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028083) (lf 1107999867945271376) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7748434236364146507923) (lf 900827140743299136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532541) (lf 7896017207143898185774) (lf 532541) (lf 532541)) (node (lf 6510321749) (lf 1130537656016338952) (lf 6510321749) (lf 6510321749)) (node (lf 136905641107641) (lf 7231790286609372577804) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 29140078370853) (lf 9297915704756752678942) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342661) (lf 8265060178308352278580) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 1130512368053829652) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 972867689397911572) (lf 3547567) (lf 3547567))) (node (node (lf 130304812884133) (lf 9372062969021915398174) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 1008911876090347584) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 138004547862576) (lf 7449976939) (lf 7449976939)) (node (lf 3227975) (lf 8560181053094384680996) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 972891879727824932) (lf 90117)) (node (lf 1062952877763674252) (lf 7527046293573482151976) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551710733) (lf 1008911876090396736) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943819) (lf 135250333057072) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490266249) (lf 3539325) (lf 8707800059272789360708) (lf 13490266249)) (node (lf 11437512784544503578646) (lf 7527082324569524437036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544200348022960848916) (lf 16912449614) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136905641205941) (lf 138004548747372) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 696341) (lf 1135012667535679552) (lf 696341) (lf 696341)) (node (lf 499757) (lf 7527091332868290822190) (lf 499757) (lf 499757)) (node (lf 8389369941) (lf 698139315498287116) (lf 8389369941) (lf 8389369941)) (node (lf 9187586568371679461560) (lf 7231862344203410636812) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 99517413531813) (lf 8264916051025648255006) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 1144013269854961716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 1044920335634071572) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 891813891221798932) (lf 3293449) (lf 3293449)))) (node (node (node (lf 873778601320824964) (lf 3490135) (lf 114361557975088) (lf 873778601320824964)) (node (lf 26941189365801) (lf 98967321215016) (lf 26941189365801) (lf 26941189365801)) (node (lf 130306155323533) (lf 112163608428616) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 138005085356148) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887797121270128132100) (lf 107212987596830) (lf 1071975472529522768) (lf 9887797121270128132100)) (node (lf 9076653869361651925142) (lf 105564659515436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 136353804124246) (lf 119311441649815) (lf 119311441649815)) (node (lf 113039213253971786519593014) (lf 1130537662727225452) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 47832447049751) (lf 1008918479804039244) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 9371864819434403758126) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 118757658820620) (lf 6376054815) (lf 6376054815)) (node (lf 16980549853) (lf 972891878117212172) (lf 16980549853) (lf 16980549853))) (node (node (lf 12282306695) (lf 9371756724247253647390) (lf 12282306695) (lf 12282306695)) (node (lf 1035945575395639430) (lf 8265006136212335362102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 1130512368188047382) (lf 15906676901) (lf 15906676901)) (node (lf 3490077) (lf 7674584207470803320854) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074117765) (lf 3178857) (lf 1071971067906097200) (lf 11074117765)) (node (lf 16308953267) (lf 9150485872852442087464) (lf 16308953267) (lf 16308953267)) (node (lf 52232104501263) (lf 138551887888456) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203773485231) (lf 1130537660042870852) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961593105864873598982) (lf 13087604776) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 516157) (lf 9298077842039919706156) (lf 516157) (lf 516157)) (node (lf 123159866687688) (lf 698136016694919176) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310323383) (lf 118756382998536) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 153933104447496) (lf 1597524) (lf 153933104447496) (lf 153933104447496)) (node (lf 1441187619047702576) (lf 123156980039726) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101321425) (lf 101165472792590) (lf 15101321425) (lf 15101321425)) (node (lf 17114833089) (lf 972867688995258382) (lf 17114833089) (lf 17114833089))) (node (node (lf 11342749833) (lf 9150449838557864919070) (lf 11342749833) (lf 11342749833)) (node (lf 110514274869385) (lf 1135007169977630774) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 891802896575283236) (lf 16040911047) (lf 16040911047)) (node (lf 3211569) (lf 1098997066401480726) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355786375) (lf 3178869) (lf 127557845844072) (lf 13355786375)) (node (lf 101716973625493) (lf 8265105207707556298792) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206733) (lf 9150548943038434689100) (lf 15101206733) (lf 15101206733)) (node (lf 9224480056519836713138) (lf 1130538759688732742) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14026907785) (lf 13087653934) (lf 14026907785) (lf 14026907785)) (node (lf 2056383) (lf 9371909854331165917228) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 1130517864806744072) (lf 1827027) (lf 1827027)) (node (lf 16712130793) (lf 972891877848776712) (lf 16712130793) (lf 16712130793))) (node (node (lf 1288081174635470862) (lf 16913031292) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1630403) (lf 7896071253637961613364) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 1130537656418992142) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 1044953870336065550) (lf 3195139) (lf 3195139))) (node (node (lf 15772016811) (lf 1116979577060229150) (lf 15772016811) (lf 15772016811)) (node (lf 8560262142083443769540) (lf 8265042170506912530496) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608430249) (lf 16845832240) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440961) (lf 1044936279626416164) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548871) (lf 3457359) (lf 9002947946860493013028) (lf 548871)) (node (lf 61026184060943) (lf 8264916056523206393896) (lf 61026184060943) (lf 61026184060943)) (node (lf 59929625468997) (lf 8265105220901695832128) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941613) (lf 108864000450630) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 3441023) (lf 1062968272469459012) (lf 5033271307)) (node (lf 135802102669491) (lf 98967589650476) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 1117010363385823316) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863540) (lf 135254427000950) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10000416900) (lf 109956397858851) (lf 10000416900) (lf 10000416900)) (node (lf 12953559213) (lf 8264961095818015064110) (lf 12953559213) (lf 12953559213)) (node (lf 1024093) (lf 738675560435449868) (lf 1024093) (lf 1024093)) (node (lf 1007731) (lf 8560027917512914272268) (lf 1007731) (lf 1007731))) (node (node (lf 99517413499013) (lf 783713202218582046) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 9371909858729212428340) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852630117) (lf 1071941933398343700) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 1062950677062189076) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 134152767569968) (lf 2483101701)) (node (lf 11215908654132681343016) (lf 819747496795750440) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8707854109071898132676) (lf 963880277192114248) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598572) (lf 1130512371275055172) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11610988677) (lf 1144001175226966046) (lf 9076861048134287851600) (lf 11610988677)) (node (lf 106115288719529) (lf 7527172396562072010796) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804653068487) (lf 138553498501216) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775538391) (lf 1108016360619688046) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100615985488007) (lf 1144026468625399884) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575607) (lf 1116988373153202222) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 1062934733606715404) (lf 15101321431) (lf 15101321431)) (node (lf 2089087) (lf 9076861010750892507148) (lf 2089087) (lf 2089087))) (node (node (lf 15503646895) (lf 819741999237611550) (lf 15503646895) (lf 15503646895)) (node (lf 40136939708425) (lf 8265042165009354391606) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 1044920335768289302) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440927) (lf 118757322522646) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 135254426697776) (lf 13221798021)) (node (lf 64324987412517) (lf 8265060171711282511912) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644899552838074382) (lf 112155823816780) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 131407344877742) (lf 1130517868967493702) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11745222791) (lf 878300894926897196) (lf 11745222791) (lf 11745222791)) (node (lf 516139) (lf 1008900880974069804) (lf 516139) (lf 516139)) (node (lf 136354476007624) (lf 698140414741495816) (lf 136354476007624) (lf 136354476007624)) (node (lf 9372063017957968363702) (lf 118759604944904) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1302683) (lf 1008923977362178134) (lf 1302683) (lf 1302683)) (node (lf 175926223028272) (lf 139649654702126) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843421) (lf 891797947900542990) (lf 1843421) (lf 1843421)) (node (lf 16980582625) (lf 9002749776382260445198) (lf 16980582625) (lf 16980582625))) (node (node (lf 15637749897) (lf 918821191039942686) (lf 15637749897) (lf 15637749897)) (node (lf 128107668906183) (lf 1135007169977679926) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892551) (lf 118758262923300) (lf 1892551) (lf 1892551)) (node (lf 3277107) (lf 891802890870849572) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1237127) (lf 3252619) (lf 135254427238518) (lf 1237127)) (node (lf 134702859460773) (lf 9371954888128416448552) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167571) (lf 136353133035596) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867093) (lf 1130531063778312272) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 1008913530995081268) (lf 1543675923) (lf 1543675923)) (node (lf 1400987) (lf 9371954890327439704108) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 1044920334828765192) (lf 1728715) (lf 1728715)) (node (lf 136905775456441) (lf 1071975467697684488) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1843359) (lf 6346436652957855711262) (lf 1843359) (lf 1843359)) (node (lf 46734412161093) (lf 7527172400960118521908) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 1130493676355878932) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 7674521155976508391444) (lf 3293443) (lf 3293443))) (node (node (lf 59926403964941) (lf 117658348077086) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769480) (lf 8265060184905422045248) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835670185) (lf 138001997414448) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178821) (lf 7674728330355460833316) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 1071975469576732708) (lf 1204357)) (node (lf 11142328842871013457934) (lf 9371720700947792756776) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 114912724082885) (lf 9150593972437638709312) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 14497022107) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624500363) (lf 107213658325027) (lf 8560226107782356140102) (lf 13624500363)) (node (lf 12416639127) (lf 819749695416352812) (lf 12416639127) (lf 12416639127)) (node (lf 12617996332616565440534) (lf 1117015860944044116) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023543) (lf 1071984265065775208) (lf 2023543) (lf 2023543))) (node (node (lf 12080816260) (lf 963880277192015907) (lf 12080816260) (lf 12080816260)) (node (lf 1135012671898681516) (lf 864786791604420654) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 138553499295948) (lf 101165472776204) (lf 138553499295948) (lf 138553499295948)) (node (lf 2056435) (lf 882806691430170636) (lf 2056435) (lf 2056435))) (node (node (lf 810742502202318980) (lf 9371729702649489375262) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 98530627489893313900199942) (lf 9371954894725486215220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564517) (lf 738675561106538518) (lf 7852564517) (lf 7852564517)) (node (lf 3244303) (lf 972886381095862292) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 118760409694256) (lf 4630618117)) (node (lf 1369129474381414440) (lf 7379562412976084877352) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8707854107422429315212) (lf 1144024264971288648) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413527748780) (lf 138003206406212) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 918828891447050372) (lf 819747494782369827) (lf 1108015265201700972) (lf 918828891447050372)) (node (lf 136902151184565) (lf 109962706092076) (lf 136902151184565) (lf 136902151184565)) (node (lf 8191327264458147414166) (lf 138555109113976) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204444672183) (lf 972859992011096072) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 819742003734659206) (lf 1597518) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292335) (lf 1008901980485746734) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 1098963530625744908) (lf 17114587295) (lf 17114587295)) (node (lf 14093884496544902398014) (lf 6051207674188580175886) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 126456052383878) (lf 9150404802561591132190) (lf 126456052383878) (lf 126456052383878)) (node (lf 57729796874309) (lf 918834385179476022) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 1130534358420930582) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 1044936278686892054) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3309933) (lf 1044942878038360132) (lf 1543577607)) (node (lf 11363716799950764670996) (lf 9371864816135868874792) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 53331750412361) (lf 1135019264605536332) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 1130531063107223622) (lf 1990771) (lf 1990771))) (node (node (lf 783713206178758790) (lf 918841537910636588) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564861) (lf 963864884029325356) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 137997836484616) (lf 778323) (lf 778323)) (node (lf 9372058511608756486326) (lf 7674728314962298044424) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 156134677839884) (lf 1135024762163740739) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953559225) (lf 7379517383576880857140) (lf 12953559225) (lf 12953559225)) (node (lf 1843409) (lf 118757658837006) (lf 1843409) (lf 1843409)) (node (lf 139654890193120) (lf 118756785651726) (lf 139654890193120) (lf 139654890193120))) (node (node (lf 128105521160329) (lf 9298077834343338311710) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035269) (lf 9371909859828724056118) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196222757368004680) (lf 1062939682415673380) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424567) (lf 1062939679261065252) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2751537159) (lf 3449251) (lf 1099008063799459948) (lf 2751537159)) (node (lf 9002857885867424759956) (lf 6641611587432091074604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 688206) (lf 16309215443) (lf 16309215443)) (node (lf 112434676557187077582389332) (lf 1130534362313244752) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161191059) (lf 1144013269854748707) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 9372080991117006307372) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 1071941932593037320) (lf 1663131) (lf 1663131)) (node (lf 16712114361) (lf 6051171644292049518604) (lf 16712114361) (lf 16712114361))) (node (node (lf 352291) (lf 756691604454309918) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 918833285265195060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 882790749048438804) (lf 1925351) (lf 1925351)) (node (lf 3449251) (lf 7231862348601457147924) (lf 3449251) (lf 3449251))) (node (node (lf 59926403915789) (lf 136350046027806) (lf 59926403915789) (lf 59926403915789)) (node (lf 99740291179273090748661770) (lf 9371864829330008408128) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150634525732254580904) (lf 16846094384) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342661) (lf 9076680879959936892964) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 9076843009546522525732) (lf 1597575)) (node (lf 12819226767) (lf 95668786282536) (lf 12819226767) (lf 12819226767)) (node (lf 121510062301381) (lf 139650862661696) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639757) (lf 129754721378412) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5167489035) (lf 900827138461597726) (lf 1098997069622706246) (lf 5167489035)) (node (lf 16577388723) (lf 9371765739143089799212) (lf 16577388723) (lf 16577388723)) (node (lf 122610110881991) (lf 16912449620) (lf 122610110881991) (lf 122610110881991)) (node (lf 66528440279127) (lf 1108013062084804712) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 3691241495) (lf 1135017070347386952) (lf 3691241495) (lf 3691241495)) (node (lf 4362592287) (lf 109962840309806) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 891797947766325260) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675347548) (lf 7674728317161321299980) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1026919682631049348) (lf 810734799982854174) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118210990497927) (lf 9372080995515052818484) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 138001058545686) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 738672805482364950) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 1044943972181000240) (lf 10000343173)) (node (lf 12282405043) (lf 900812289685913640) (lf 12282405043) (lf 12282405043)) (node (lf 52232238784527) (lf 9150593976835685220424) (lf 52232238784527) (lf 52232238784527)) (node (lf 69826438094895) (lf 1130533261996294212) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43432789794823) (lf 92364211552291) (lf 43432789794823) (lf 43432789794823)) (node (lf 1116998273120780468) (lf 7896125292435443646508) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9076798001593970114710) (lf 90170356359204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421719) (lf 101164196954120) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870386419851398) (lf 117660831105108) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17114325167) (lf 1144009971320127534) (lf 17114325167) (lf 17114325167)) (node (lf 193520556818524) (lf 698140415144149006) (lf 193520556818524) (lf 193520556818524)) (node (lf 17114718431) (lf 828752500919402510) (lf 17114718431) (lf 17114718431))) (node (node (lf 57727649128485) (lf 7527136360068471586846) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532530700077006856) (lf 9298077847537477845046) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577798375) (lf 101166076878884) (lf 16577798375) (lf 16577798375)) (node (lf 3391789) (lf 972886381230080022) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 1044943977549987910) (lf 4764917767)) (node (lf 134702322573477) (lf 1008898681950863400) (lf 134702322573477) (lf 134702322573477)) (node (lf 1513262256791076936) (lf 13690896460) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16443662547) (lf 1130534361642156102) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171593) (lf 1008913530458210348) (lf 1171593) (lf 1171593)) (node (lf 2056381) (lf 1144008871808499756) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 1130511267736879112) (lf 1810643) (lf 1810643)) (node (lf 206716307161192) (lf 7674737322161552801800) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1302559) (lf 1117015865977405536) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 100067638165556) (lf 581699) (lf 581699)) (node (lf 827427) (lf 1130533258372415502) (lf 827427) (lf 827427)) (node (lf 139654621561024) (lf 8560172033800502018062) (lf 139654621561024) (lf 139654621561024))) (node (node (lf 11745468587) (lf 1116979577060179998) (lf 11745468587) (lf 11745468587)) (node (lf 128107668971721) (lf 139650191573046) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282196222757367775272) (lf 1098968479434702884) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3506491) (lf 882806693040783396) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13490004103) (lf 3391869) (lf 8560181070686570725444) (lf 13490004103)) (node (lf 1499191) (lf 95669054717996) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 14362001486) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641320629) (lf 1130538760359821392) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1220629) (lf 918841539252813888) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 8264952088618760306734) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 1107970729612066824) (lf 6510321741) (lf 6510321741)) (node (lf 16712016089) (lf 6051207673089068548108) (lf 16712016089) (lf 16712016089))) (node (node (lf 88253503491431971867082756) (lf 9371702681051725103134) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907571875973) (lf 112162266251316) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 936833944576983060) (lf 1925315) (lf 1925315)) (node (lf 3383707) (lf 101165002260500) (lf 3383707) (lf 3383707))) (node (node (lf 130303739076749) (lf 9372080983420424912926) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 12885540928) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315742795) (lf 130852286480432) (lf 7315742795) (lf 7315742795)) (node (lf 3260743) (lf 8707755005684329529380) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 8560226089090658467876) (lf 286725)) (node (lf 8707709974640019669132) (lf 774711500119310376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 12885590080) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 138005219033136) (lf 16040943787) (lf 16040943787))) (node (node (lf 900812293645844612) (lf 3359103) (lf 8781587035567761784900) (lf 900812293645844612)) (node (lf 1396180759362289686) (lf 810742496161595436) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 12544308438262509879316) (lf 17046683726) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664461493) (lf 130856380489838) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704687637) (lf 1135014321366990912) (lf 5704687637) (lf 5704687637)) (node (lf 8389107757) (lf 819750794927980590) (lf 8389107757) (lf 8389107757)) (node (lf 761941) (lf 1130484879725854732) (lf 761941) (lf 761941)) (node (lf 2056315) (lf 7305649320498383061004) (lf 2056315) (lf 2056315))) (node (node (lf 95119098552453) (lf 94568603549726) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026930679425286276) (lf 1008905279020630068) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852597349) (lf 1130531059751780372) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 936849887495585812) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3359067) (lf 14497022000) (lf 1089541)) (node (lf 35737416622125) (lf 7379517376979811090472) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629957) (lf 963880277192065096) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 135252279517302) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11610988683) (lf 13087522846) (lf 1098997070293794896) (lf 11610988683)) (node (lf 106115288719541) (lf 9150449846254446313516) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415255) (lf 138552827412566) (lf 135804250415255) (lf 135804250415255)) (node (lf 113038991888536552793096246) (lf 1108015261108060268) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 100615985488019) (lf 13691805772) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243487) (lf 95663149400110) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 138003205947404) (lf 8523604047) (lf 8523604047)) (node (lf 16980484317) (lf 8707800028486463782924) (lf 16980484317) (lf 16980484317))) (node (node (lf 15503646889) (lf 7084369466302363254814) (lf 15503646889) (lf 15503646889)) (node (lf 1646665) (lf 105565330604086) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 936833944711200790) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 972867689532129302) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 127557845188656) (lf 13221601413)) (node (lf 16308920467) (lf 9371846801737359360040) (lf 16308920467) (lf 16308920467)) (node (lf 61028197523471) (lf 139651399532616) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773452463) (lf 1107993270875504708) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671480971) (lf 1116999921246863400) (lf 10671480971) (lf 10671480971)) (node (lf 499763) (lf 9371864818334892130348) (lf 499763) (lf 499763)) (node (lf 136354476007638) (lf 1130481580922486792) (lf 136354476007638) (lf 136354476007638)) (node (lf 140204310192311) (lf 1044909887320358920) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 18790662164) (lf 136352529055828) (lf 18790662164) (lf 18790662164)) (node (lf 1441187619047702576) (lf 9150593962542034059310) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843423) (lf 138001058480142) (lf 1843423) (lf 1843423)) (node (lf 17114800353) (lf 8560027918612425900046) (lf 17114800353) (lf 17114800353))) (node (node (lf 15637749925) (lf 8265042151815214858270) (lf 15637749925) (lf 15637749925)) (node (lf 119311039013063) (lf 1144014369366589494) (lf 119311039013063) (lf 119311039013063)) (node (lf 1958119) (lf 1130512369127571492) (lf 1958119) (lf 1958119)) (node (lf 3244337) (lf 9076861016248450646038) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134610055) (lf 3195253) (lf 129756869099628) (lf 10134610055)) (node (lf 134702591025317) (lf 117659019165736) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206729) (lf 9298122895628379537484) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 118761215713360) (lf 2007157) (lf 2007157))) (node (node (lf 1712269) (lf 1144009971319816227) (lf 1712269) (lf 1712269)) (node (lf 1466539) (lf 123156845821996) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 118757658787848) (lf 1827019) (lf 1827019)) (node (lf 16712130777) (lf 8560226073697495678984) (lf 16712130777) (lf 16712130777))) (node (node (lf 10551960982613777367054) (lf 17047249022) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1663171) (lf 8265006135112823734324) (lf 1663171) (lf 1663171)) (node (lf 876579) (lf 1107970730014720014) (lf 876579) (lf 876579)) (node (lf 3219847) (lf 1071975468100337678) (lf 3219847) (lf 3219847))) (node (node (lf 1053937981860438154) (lf 1134993975838146590) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7969930299079227113608) (lf 109964048269376) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899593) (lf 107762541953072) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506497) (lf 1062950678135930916) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 9076734923155465437220) (lf 77978150488493595035746308)) (node (lf 61026049810447) (lf 94569274638376) (lf 61026049810447) (lf 61026049810447)) (node (lf 51132458639373) (lf 117660629778496) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792478797) (lf 138001998348358) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9597722763) (lf 3473791) (lf 1098997069488488516) (lf 9597722763)) (node (lf 12819308727) (lf 9297969755648862617644) (lf 12819308727) (lf 12819308727)) (node (lf 65426781003847) (lf 1135024762163740756) (lf 65426781003847) (lf 65426781003847)) (node (lf 1117027414004498612) (lf 138005219836022) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12080816274) (lf 109956397858883) (lf 12080816274) (lf 12080816274)) (node (lf 12685058221) (lf 100067235512366) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 1130493675819008012) (lf 15101305037) (lf 15101305037)) (node (lf 1007723) (lf 9076536751577721241612) (lf 1007723) (lf 1007723))) (node (node (lf 125906229502117) (lf 7895990176750040891422) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 123157382692916) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693637) (lf 1098963531162615828) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 972885281584218132) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 135252279214128) (lf 4630585349)) (node (lf 1369121227842879528) (lf 8264961092519480180776) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8117504253868195217548) (lf 1008916274136907848) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 936856485035114564) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13758472325) (lf 774711499381112872) (lf 1071984269159415912) (lf 13758472325)) (node (lf 136902151184567) (lf 900814488709169196) (lf 136902151184567) (lf 136902151184567)) (node (lf 122609976533143) (lf 139653010145376) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775538359) (lf 1130538762373087342) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118208171532423) (lf 13086916686) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575599) (lf 1135002771931119662) (lf 12953575599) (lf 12953575599)) (node (lf 17114603743) (lf 1130533258238197772) (lf 17114603743) (lf 17114603743)) (node (lf 69826975227999) (lf 5534689832924518449166) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 100067236446342) (lf 7896026205547059920926) (lf 100067236446342) (lf 100067236446342)) (node (lf 57729796874311) (lf 109963377180726) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 1130531059885998102) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 891813891356016662) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 1108015258624950320) (lf 7231862348606289805445)) (node (lf 64324987297813) (lf 112161460944936) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 963882476215320652) (lf 1712209) (lf 1712209)) (node (lf 139654017663150) (lf 118760544624710) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 11745353871) (lf 878307491996762156) (lf 11745353871) (lf 11745353871)) (node (lf 1007679) (lf 11543363628) (lf 1007679) (lf 1007679)) (node (lf 778333) (lf 738675560167014408) (lf 778333) (lf 778333)) (node (lf 9372063017957968232630) (lf 1044936277747367944) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1269907) (lf 14362001443) (lf 1269907) (lf 1269907)) (node (lf 175926223011888) (lf 9372062977818008420398) (lf 175926223011888) (lf 175926223011888)) (node (lf 15101272273) (lf 1130512367651176462) (lf 15101272273) (lf 15101272273)) (node (lf 16980582593) (lf 9076536752677232869390) (lf 16980582593) (lf 16980582593))) (node (node (lf 101716168319113) (lf 7896125284738862252062) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125705) (lf 1144014369366638646) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908841) (lf 138003206144036) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 936838887815643172) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355901063) (lf 3277175) (lf 1062977067757174888) (lf 13355901063)) (node (lf 134702322458773) (lf 136350717116456) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704933395) (lf 138552156323916) (lf 5704933395) (lf 5704933395)) (node (lf 68727597867061) (lf 1062963871671484496) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422740499) (lf 12080021539) (lf 3422740499) (lf 3422740499)) (node (lf 2056363) (lf 136350985551916) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 1130531058946473992) (lf 2056403) (lf 2056403)) (node (lf 136905775325369) (lf 1098997065461956616) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1843393) (lf 7379454321087469649950) (lf 1843393) (lf 1843393)) (node (lf 97926681115943860034904130) (lf 8265042163909842763828) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 85222083657748) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 8559964871516177481748) (lf 3318163) (lf 3318163))) (node (node (lf 26941055082509) (lf 9371909846634584522782) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443753096) (lf 112163071557696) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117020816129425608) (lf 114359611818032) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195205) (lf 972885282657959972) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3162451) (lf 1098997067341004836) (lf 1597573)) (node (lf 11142328850567662002190) (lf 7379481348182792060968) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 130305886871749) (lf 9371954901322555981888) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788191944845590604) (lf 16846094520) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7453250302387237781643) (lf 13086916643) (lf 8707800060372300988486) (lf 7453250302387237781643)) (node (lf 16577405111) (lf 819749695819005996) (lf 16577405111) (lf 16577405111)) (node (lf 12618104422856248672278) (lf 1135030259721961556) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69827109511271) (lf 1130534363923857512) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1237015) (lf 1008916280780783688) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 8265006131814288850990) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 138001058463756) (lf 1826911) (lf 1826911)) (node (lf 2056427) (lf 936849886958714892) (lf 2056427) (lf 2056427))) (node (node (lf 1026919682631073957) (lf 7084360459103108497438) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 98531217785703672605851654) (lf 136351522422836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 85222217875478) (lf 6778560549) (lf 6778560549)) (node (lf 3375385) (lf 972891878654083092) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 1044942872669356080) (lf 4630683653)) (node (lf 1466419) (lf 105564391079976) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 117661166649416) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 1044942876092203076) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 900812289282998307) (lf 9076861061328427384936) (lf 1171471)) (node (lf 136901614280873) (lf 9371846803936382615596) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076798002144061571222) (lf 139654889193596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775440087) (lf 738665108900970504) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 963857191810515078) (lf 136352529055822) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819292319) (lf 11677630510) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 1130537656284774412) (lf 1843297) (lf 1843297)) (node (lf 14093884496544365527102) (lf 828744804337893390) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 126456052433030) (lf 9297978755151535980574) (lf 126456052433030) (lf 126456052433030)) (node (lf 44535120437257) (lf 7896125297933001785398) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 1130537656955863062) (lf 7449927751) (lf 7449927751)) (node (lf 3227941) (lf 1062950677196406806) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3342701) (lf 1062957276547874884) (lf 4764803079)) (node (lf 101716973740197) (lf 963862685006020648) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 1144026463994495052) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913395) (lf 1062958374113345606) (lf 7986913395) (lf 7986913395))) (node (node (lf 9597722761) (lf 107213927071788) (lf 9597722761) (lf 9597722761)) (node (lf 1548467) (lf 1008900880974118956) (lf 1548467) (lf 1548467)) (node (lf 1007711) (lf 101165472743432) (lf 1007711) (lf 1007711)) (node (lf 2039929) (lf 972885280778911752) (lf 2039929) (lf 2039929))) (node (node (lf 156136825323532) (lf 15033172003) (lf 156136825323532) (lf 156136825323532)) (node (lf 1581245) (lf 819754093462863924) (lf 1581245) (lf 1581245)) (node (lf 843877) (lf 1044920335231418382) (lf 843877) (lf 843877)) (node (lf 139654890193088) (lf 118759604994062) (lf 139654890193088) (lf 139654890193088))) (node (node (lf 1044936279962452104) (lf 86867056377886) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107668906181) (lf 123157516910646) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196222757368004648) (lf 1130533259848810532) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506487) (lf 1071946878650023972) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4899282953) (lf 3187075) (lf 1108015263054217324) (lf 4899282953)) (node (lf 9002839869819446395028) (lf 6715398563727063498796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 136347495596110) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187077582389300) (lf 1098992668690514000) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013723795) (lf 13087719478) (lf 12013723795) (lf 12013723795)) (node (lf 4362575925) (lf 810743595673223214) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 1130534357481406472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905641238745) (lf 666609713886167052) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 417827) (lf 8264898036627138740254) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 918833285667848244) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 1130511268542185492) (lf 1990887) (lf 1990887)) (node (lf 3482023) (lf 7305649324896429572116) (lf 3482023) (lf 3482023))) (node (node (lf 90673421238059478307651620) (lf 138549069316126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772262603) (lf 105558754050112) (lf 15772262603) (lf 15772262603)) (node (lf 1117020816129196200) (lf 127553751547952) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3162439) (lf 7674737337554715590692) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 9076861023945032040484) (lf 1204363)) (node (lf 16040583343) (lf 9371729708147047514152) (lf 16040583343) (lf 16040583343)) (node (lf 130306155323589) (lf 9372062987713613070400) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 138004548485228) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3020005381) (lf 918841536971112478) (lf 9076861042636729712710) (lf 3020005381)) (node (lf 12819292311) (lf 7527136367765052981292) (lf 12819292311) (lf 12819292311)) (node (lf 135804653084887) (lf 17046683732) (lf 135804653084887) (lf 135804653084887)) (node (lf 66528440148023) (lf 1071986464089030764) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5838725143) (lf 112163272900684) (lf 5838725143) (lf 5838725143)) (node (lf 8523358271) (lf 918829986730311726) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 1130512367516958732) (lf 6510338079) (lf 6510338079)) (node (lf 14020088513050675216444) (lf 972885281047347212) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12282355881) (lf 7896017198347805163550) (lf 12282355881) (lf 12282355881)) (node (lf 963880284776317062) (lf 7379562420672666271798) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241445) (lf 882790749182656534) (lf 15638241445) (lf 15638241445)) (node (lf 3391773) (lf 828752501456273430) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 118761215098928) (lf 11074084997)) (node (lf 12148170899) (lf 900812290088566824) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806735) (lf 9298167929425630068808) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503584176538450182222) (lf 1071964473856475204) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 43433863667727) (lf 107213658636328) (lf 43433863667727) (lf 43433863667727)) (node (lf 1116994424628740264) (lf 8265060173910305767468) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 123709622509769) (lf 108862054031430) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310421687) (lf 882780298319101960) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7896026205551422750854) (lf 123158389325908) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325151) (lf 117659421818926) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 738675560569667598) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9408965512754617893054) (lf 7231862345302922264590) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727112224777) (lf 7896071241543333707806) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 100061195911222) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 138001058660388) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 972891878788300822) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3309935) (lf 118761215950928) (lf 9597689991)) (node (lf 103916265447589) (lf 11274977320) (lf 103916265447589) (lf 103916265447589)) (node (lf 1513262256791060552) (lf 1135019264605585484) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577880275) (lf 1098987171132375110) (lf 16577880275) (lf 16577880275))) (node (node (lf 14026924169) (lf 13087637548) (lf 14026924169) (lf 14026924169)) (node (lf 1564851) (lf 117659287601196) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 891797947497889800) (lf 1810635) (lf 1810635)) (node (lf 16712130805) (lf 972886380290555912) (lf 16712130805) (lf 16712130805))) (node (node (lf 1288063580368977934) (lf 16643981347) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 614467) (lf 9371765743541136310324) (lf 614467) (lf 614467)) (node (lf 876647) (lf 1071941932995690510) (lf 876647) (lf 876647)) (node (lf 138555109933248) (lf 972886380693209102) (lf 138555109933248) (lf 138555109933248))) (node (node (lf 11611234443) (lf 1134993975838097438) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013001) (lf 9372080996614564446262) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282196222757233557544) (lf 1107975678689460260) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3350935) (lf 891813892295540772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11342520453) (lf 3416479) (lf 8707755023276515573828) (lf 11342520453)) (node (lf 65424633258007) (lf 9150368781461153497132) (lf 65424633258007) (lf 65424633258007)) (node (lf 46734814781461) (lf 1144031961552699470) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576181) (lf 127557845606504) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 172051) (lf 107215269298240) (lf 172051) (lf 172051)) (node (lf 4094074925) (lf 98967723868206) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 1130538755527983112) (lf 8389402717) (lf 8389402717)) (node (lf 16712016057) (lf 972859992279531532) (lf 16712016057) (lf 16712016057))) (node (node (lf 88255274378863047984037892) (lf 6641602572536254922782) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311429) (lf 98961684283444) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990851) (lf 1130517865612050452) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 118757188304916) (lf 3178761) (lf 3178761))) (node (node (lf 846771849111306380) (lf 6420241649148895789096) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 1116998268757852224) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 138004682096688) (lf 16040960235) (lf 16040960235)) (node (lf 3293511) (lf 8781541981979301953572) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 8707800041680603316260) (lf 90119)) (node (lf 1062952877763625100) (lf 774711500521963560) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388872717) (lf 1116998268757901376) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 107764488822852) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 3383707) (lf 9002947964452679057476) (lf 1138699)) (node (lf 1396180759832092694) (lf 810742496564248620) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 12544308434414017740820) (lf 1144052852273938510) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1135043461982863588) (lf 138004682965102) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5704687637) (lf 918844280247222307) (lf 5704687637) (lf 5704687637)) (node (lf 1024061) (lf 819750795330633774) (lf 1024061) (lf 1024061)) (node (lf 8389369933) (lf 698140415009931276) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 7674584201973245181964) (lf 1024123) (lf 1024123))) (node (node (lf 99517145063557) (lf 9371720695450234617886) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026932878448541828) (lf 12080283700) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258181) (lf 1062934734143586324) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 118759605043220) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3391835) (lf 127555697705008) (lf 872488965)) (node (lf 35737416622121) (lf 7527091329569755938856) (lf 35737416622121) (lf 35737416622121)) (node (lf 121509793800333) (lf 13422411848) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 138005219573878) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758472331) (lf 1134993975838007326) (lf 1108004269548552272) (lf 13758472331)) (node (lf 101717107974313) (lf 9298023798844391161900) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116164807) (lf 139652339056726) (lf 135804116164807) (lf 135804116164807)) (node (lf 113039213249465437307715638) (lf 1130538762238869612) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 118208171532435) (lf 1117004870861127756) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341871) (lf 963865983540903982) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 1044920335097200652) (lf 6375989279) (lf 6375989279)) (node (lf 139104664527037) (lf 1044953870201847820) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15503532167) (lf 7379517371482252951582) (lf 15503532167) (lf 15503532167)) (node (lf 44535120453701) (lf 9371810780636921724982) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 1130517865746268182) (lf 16443547813) (lf 16443547813)) (node (lf 3359007) (lf 8560027923010472411158) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 129756868476976) (lf 11074183301)) (node (lf 1089971177462849682) (lf 918826688598081576) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 100949364644900102929465414) (lf 9298276015816687157320) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139654017663206) (lf 1130538759554515012) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 11745222795) (lf 1135014319756378152) (lf 11745222795) (lf 11745222795)) (node (lf 1007677) (lf 94563637772332) (lf 1007677) (lf 1007677)) (node (lf 136354006221000) (lf 698139315229851656) (lf 136354006221000) (lf 136354006221000)) (node (lf 135805189939383) (lf 891813890416492552) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 18790662152) (lf 138551552344148) (lf 18790662152) (lf 18790662152)) (node (lf 175926223028284) (lf 136351119769646) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101305049) (lf 882790748645785614) (lf 15101305049) (lf 15101305049)) (node (lf 17114800321) (lf 8707601871202370748430) (lf 17114800321) (lf 17114800321))) (node (node (lf 12416524425) (lf 109961766567966) (lf 12416524425) (lf 12416524425)) (node (lf 128107132035271) (lf 1008906378532257846) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 936838892849070116) (lf 16577781959) (lf 16577781959)) (node (lf 3309873) (lf 101166076002340) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1171591) (lf 3309941) (lf 130856380727406) (lf 1171591)) (node (lf 134702591025301) (lf 123156577386536) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159329734856) (lf 123158993305676) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727597867123) (lf 138003206504528) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1712265) (lf 900827139937992756) (lf 1712265) (lf 1712265)) (node (lf 1466523) (lf 9150593961442522431532) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 118756383612936) (lf 2056415) (lf 2056415)) (node (lf 16712130745) (lf 1044953869933412360) (lf 16712130745) (lf 16712130745))) (node (node (lf 8191210140077751713934) (lf 1144052852273938499) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 105565196386356) (lf 1728707) (lf 1728707)) (node (lf 942115) (lf 698140415546802196) (lf 942115) (lf 942115)) (node (lf 3227907) (lf 9076861011850404134926) (lf 3227907) (lf 3227907))) (node (node (lf 1417261) (lf 1144001175227105310) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 918839882737614912) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899561) (lf 138001863180336) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522881) (lf 1098979475154960420) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 1044953871812460580) (lf 1106053)) (node (lf 11142112670088899674126) (lf 9150359772062875484200) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 59928551661581) (lf 9371909865326282195008) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478765) (lf 114361558589520) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624254603) (lf 3506559) (lf 9076861041537218084932) (lf 13624254603)) (node (lf 105015777091735) (lf 7379517379178834346028) (lf 105015777091735) (lf 105015777091735)) (node (lf 65427317907527) (lf 1144031961552699476) (lf 65427317907527) (lf 65427317907527)) (node (lf 1135041812513980596) (lf 1062977065811017832) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 98966046916740) (lf 109964249645128) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980091061) (lf 9297978763947629002798) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 85221546786828) (lf 16980386013) (lf 16980386013)) (node (lf 2072827) (lf 936825693676109836) (lf 2072827) (lf 2072827))) (node (node (lf 125905692565637) (lf 95668115193886) (lf 125905692565637) (lf 125905692565637)) (node (lf 47834057990151) (lf 9150593965840568942644) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693605) (lf 1130537656821645332) (lf 7315693605) (lf 7315693605)) (node (lf 3162383) (lf 8560172037099036901396) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 891820483057057840) (lf 1409392645)) (node (lf 1369129474381430828) (lf 100066832859176) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8707800064226900869260) (lf 13422461000) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930401964) (lf 1130517868833275972) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 13758734477) (lf 878296496611885096) (lf 1099005866923688040) (lf 13758734477)) (node (lf 136901614297257) (lf 900814489111822380) (lf 136901614297257) (lf 136901614297257)) (node (lf 135804116066455) (lf 9298276029010826690656) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204444672231) (lf 828743704423596040) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 118209782210711) (lf 117660831105102) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575583) (lf 1144009971320078382) (lf 12953575583) (lf 12953575583)) (node (lf 17114587351) (lf 1071941932861472780) (lf 17114587351) (lf 17114587351)) (node (lf 69826975227967) (lf 6051198666989325418510) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 126456052433064) (lf 8264961087021922041886) (lf 126456052433064) (lf 126456052433064)) (node (lf 44535120453641) (lf 9371846809433940754486) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944167) (lf 1062934734277804054) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 936849887629803542) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3195245) (lf 936856486981271620) (lf 1105927)) (node (lf 11363464594523139899412) (lf 9150503887250951602216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 44535523156041) (lf 13690847308) (lf 44535523156041) (lf 44535523156041)) (node (lf 139654017630382) (lf 138003206422598) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 96217938911371) (lf 900827139401121836) (lf 96217938911371) (lf 96217938911371)) (node (lf 417835) (lf 1116987273641574444) (lf 417835) (lf 417835)) (node (lf 761939) (lf 1130493675550572552) (lf 761939) (lf 761939)) (node (lf 9150697582724241866934) (lf 1062950676256882696) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269899) (lf 14362894422) (lf 1269899) (lf 1269899)) (node (lf 12953575609) (lf 9372080992216517935150) (lf 12953575609) (lf 12953575609)) (node (lf 15101272273) (lf 936833944174329870) (lf 15101272273) (lf 15101272273)) (node (lf 16980385985) (lf 101164599607310) (lf 16980385985) (lf 16980385985))) (node (node (lf 128105521160357) (lf 112160789856286) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147913) (lf 8265105215404137693238) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500754985) (lf 1044925283906158628) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424565) (lf 118758262046756) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1630343) (lf 3309943) (lf 1099005864776204392) (lf 1630343)) (node (lf 6936804533563976614036) (lf 138549740404776) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7718232147) (lf 139651667968076) (lf 7718232147) (lf 7718232147)) (node (lf 66528305913909) (lf 1130533262801600592) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10134659219) (lf 13087703092) (lf 10134659219) (lf 10134659219)) (node (lf 2056347) (lf 138550008840236) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 1062934733338279944) (lf 1728667) (lf 1728667)) (node (lf 16712114409) (lf 1108004264716713992) (lf 16712114409) (lf 16712114409))) (node (node (lf 15033958558) (lf 7527028273677414498334) (lf 15033958558) (lf 15033958558)) (node (lf 97926090784102505085681668) (lf 109963242962996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 101165472841748) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 738671705970737172) (lf 3350935) (lf 3350935))) (node (node (lf 59926672416805) (lf 123155906297886) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 9150503900445091135552) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425576) (lf 138002668585008) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3227973) (lf 8560172045895129923620) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 1108004266595762212) (lf 1138823)) (node (lf 11745452175) (lf 7527055300772736909352) (lf 11745452175) (lf 11745452175)) (node (lf 112713566560397) (lf 136352327729216) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788191944845590572) (lf 127555698122856) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1155085) (lf 1597475) (lf 1044953874094161990) (lf 1155085)) (node (lf 135802102669463) (lf 100067101294636) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 1144037459110920276) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827109511255) (lf 1099005862830047336) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 2080563219) (lf 13422362659) (lf 2080563219) (lf 2080563219)) (node (lf 4362592311) (lf 105564793733166) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 882790748511567884) (lf 6510338135) (lf 6510338135)) (node (lf 2072701) (lf 1062950676525318156) (lf 2072701) (lf 2072701))) (node (node (lf 1026915284316102788) (lf 7527082316872943042590) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 98531217821732469624815622) (lf 138550545711156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 137998776008726) (lf 15906709733) (lf 15906709733)) (node (lf 3408153) (lf 8560226080294565445652) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 936857579513495600) (lf 4630814725)) (node (lf 3691421747) (lf 9371810772940340330536) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806791) (lf 9371909869724328706120) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826438324303) (lf 1130531062973005892) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 25840603750411) (lf 900827139132686376) (lf 9076870070726705397868) (lf 25840603750411)) (node (lf 136902151184553) (lf 918828887218683948) (lf 136902151184553) (lf 136902151184553)) (node (lf 9076770979996205891734) (lf 85221278965768) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775440055) (lf 828752500516749320) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 963870386419851410) (lf 138551552344142) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325175) (lf 1116988373153251374) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348688) (lf 1107970729880502284) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 115457101795695841518534718) (lf 972859992413749262) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1384489) (lf 9371765731446508404766) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 8265060179407863906358) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 90170355744804) (lf 7986798663) (lf 7986798663)) (node (lf 3309861) (lf 972885281718435862) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543626759) (lf 3162479) (lf 936857586492899398) (lf 1543626759)) (node (lf 134702591025331) (lf 1008898681950814248) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396644407632502292552) (lf 963882476215369804) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7852679251) (lf 1130533262130511942) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171597) (lf 107213927120940) (lf 1171597) (lf 1171597)) (node (lf 1548459) (lf 11543412780) (lf 1548459) (lf 1548459)) (node (lf 12765696389844770111562) (lf 138001058430984) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 66528440393833) (lf 8560172030501967134728) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 156136825651220) (lf 15033172035) (lf 156136825651220) (lf 156136825651220)) (node (lf 1581241) (lf 7896026217641687826484) (lf 1581241) (lf 1581241)) (node (lf 876645) (lf 1130531059349127182) (lf 876645) (lf 876645)) (node (lf 1144052860462039232) (lf 7674728318260832927758) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 1400875) (lf 963857187447881758) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 9371954895824997842998) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282128667113555558440) (lf 1071946881670430756) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3359035) (lf 1098968476816900132) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205152082650513412) (lf 3219847) (lf 7674737355146901635140) (lf 9740205152082650513412)) (node (lf 9002857884217955877012) (lf 7527055302971760164908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 138546787287118) (lf 16309182611) (lf 16309182611)) (node (lf 112434528969722038816768052) (lf 1130537660848177232) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161207443) (lf 1135007169977540662) (lf 14161207443) (lf 14161207443)) (node (lf 4362575917) (lf 810743596075876398) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 1098963530357309448) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 828743704692031500) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1351717) (lf 92369580261406) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 7896125296833490157620) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 891797948303196180) (lf 1892547) (lf 1892547)) (node (lf 3514795) (lf 7674584206371291693076) (lf 3514795) (lf 3514795))) (node (node (lf 130303739125925) (lf 139648580960286) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 963875879145553984) (lf 13758980235) (lf 13758980235)) (node (lf 1117020815994978472) (lf 129752774836272) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3211591) (lf 972886382169604132) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597579) (lf 3359063) (lf 107764488110128) (lf 1597579)) (node (lf 16040452239) (lf 7527082322370501181480) (lf 16040452239) (lf 16040452239)) (node (lf 114912724033677) (lf 9372081002112122585152) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 130854233006190) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5167489029) (lf 86866653634590) (lf 1044953874765250640) (lf 5167489029)) (node (lf 16577454263) (lf 864785692092792876) (lf 16577454263) (lf 16577454263)) (node (lf 122610110881943) (lf 1144052852273938516) (lf 122610110881943) (lf 122610110881943)) (node (lf 69826975260759) (lf 1130534364192292972) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5838921751) (lf 112155823800355) (lf 5838921751) (lf 5838921751)) (node (lf 4228309039) (lf 8265060175009817395246) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 936833944040112140) (lf 6376054863) (lf 6376054863)) (node (lf 14020088513050138345532) (lf 972886380558991372) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11745435783) (lf 8264952079822667284510) (lf 11745435783) (lf 11745435783)) (node (lf 1035937878814244998) (lf 7527136373262611120182) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443613413) (lf 1130511268676403222) (lf 16443613413) (lf 16443613413)) (node (lf 3440925) (lf 7231862349700968775702) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221568645) (lf 3195235) (lf 1044949469739221040) (lf 13221568645)) (node (lf 16308936883) (lf 7896107275837910876200) (lf 16308936883) (lf 16308936883)) (node (lf 61028197556295) (lf 9371954905720602493000) (lf 61028197556295) (lf 61028197556295)) (node (lf 13503584176538450182190) (lf 1130534361507938372) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9961448981879698046982) (lf 1008913530189774888) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1116998273120780456) (lf 112161729380396) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 136903762043081) (lf 698134917183275016) (lf 136903762043081) (lf 136903762043081)) (node (lf 135805995245751) (lf 891787497708060680) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1543675913) (lf 688163) (lf 1543675913) (lf 1543675913)) (node (lf 9371810785588483047582) (lf 9298122879135705120814) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 193520556818512) (lf 1130493675953225742) (lf 193520556818512) (lf 193520556818512)) (node (lf 17114833145) (lf 7305649321597894688782) (lf 17114833145) (lf 17114833145))) (node (node (lf 57727649128457) (lf 8265006123018195828766) (lf 57727649128457) (lf 57727649128457)) (node (lf 119310502125765) (lf 12214452278) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908967) (lf 882795697320525860) (lf 1908967) (lf 1908967)) (node (lf 3457327) (lf 1044953870872936470) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134560903) (lf 3342703) (lf 1044949475108126800) (lf 10134560903)) (node (lf 103916265447573) (lf 1116985074618368040) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556937) (lf 1144026463994544204) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880243) (lf 1130537660177088582) (lf 16577880243) (lf 16577880243))) (node (node (lf 1712271) (lf 1135014320024813612) (lf 1712271) (lf 1712271)) (node (lf 1564843) (lf 9150548925446248644652) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 1130512367248523272) (lf 2056413) (lf 2056413)) (node (lf 136905775554777) (lf 8560181037701221892104) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1288081172555022350) (lf 16644595832) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 680003) (lf 7527136372163099492404) (lf 680003) (lf 680003)) (node (lf 942183) (lf 1130534357884059662) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 8560181040999756775438) (lf 3162371) (lf 3162371))) (node (node (lf 15772000427) (lf 1144001175227056158) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 900825483825446976) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 1130538757407031332) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375425) (lf 936849888569327652) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13490004101) (lf 3441021) (lf 972891881875308612) (lf 13490004101)) (node (lf 1396149973036711958) (lf 9297942734051098345516) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 64327672045637) (lf 15033172046) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028069) (lf 138004280311912) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5704425491) (lf 12885450816) (lf 5704425491) (lf 5704425491)) (node (lf 499765) (lf 9150395804158429397038) (lf 499765) (lf 499765)) (node (lf 794717) (lf 698136016963354636) (lf 794717) (lf 794717)) (node (lf 16711884985) (lf 738667307924226060) (lf 16711884985) (lf 16711884985))) (node (node (lf 88255274414891845003001860) (lf 7527046288075924013086) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878649893058) (lf 963869282075787316) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1089999768121016514) (lf 118757658886164) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3211529) (lf 1062930883168043028) (lf 3211529) (lf 3211529))) (node (node (lf 1062952877763674276) (lf 6715389554328785485864) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551710789) (lf 1135012667535769664) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 134150821412912) (lf 15906726091) (lf 15906726091)) (node (lf 3342663) (lf 9002902910864219226148) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p35895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fc7bb921d1fd647f62cd91fca43b37246e3837107fa103c78380410226042c86a801d0165486e2fe862ca4333f7c0e49217852a06ca90ac359005a0dca909c5fd0c951b3e80286cf24233f7c38090028d9f40142df86cf241f165c9078fdea3fb0d848fe520f839217ba906c4a52285482e39086868d9f40143679203200548263ce87a8a40f078c178520587820e7a8ced19d0fd9480e2de836307960e7a367d007200a3fd43679002a3fb01248fe52018b7e4542367c05523fe01dc3c287dd0ffe0d6c367900d23b63e8c2df885fa2a23f7a367c05523fe01dc3c287dd10be1ffc37486cf052a3f7a367c5bf036a082436792010b6a402439c90eea4030d6c1cb848b0d9a1cac39c90090c7f17e431f51ff804a00b47f583610b3647f61ea83848d9f0d6c36791af091640242da8396a3f7082406951f9808245ca8fbc4910caa1a928fac00f0032042a8f9c551098947c636a84a523df154426451ed86e647ae88387f6a3d3099c087449f89ca10aa24cc49f093213d28f3c5d9231b45f442144e38c5615e434344b986c60f0c8c644b7896e138c25c51e580de44828f1c6590b4a15fa8f0c5a5231d193e1b0864ea3bf0e941df85d90b0e3faa8eec02b004e3c1a8edc5b709220e5a8ecc82d0f05475e02f8084a3ab166437a85f2a3a7166437b85f2a3a3015c044800ca39f1a1c11f86328f2721ac3c951cd89460e828e5c013001e04ca8e4c00f02691b8632c86e10d9d09e6034839e84eb09e416a8274a38f431c0b0510580de441209dc3d30b3617b209bc13b003204da348c5b10b0a19542e9884310ea21a4351468b8086064a319c6910ade1a2a317c6330ada18ba8e2c5b30bb1470e2d4819aa3830cd419c81b4a37f03bc09a51bd8fba212a8ddc5a121e105f60b8803103e605f28dcc659235d46de077810e8eaf1c4438787568da3196434646cd8d9a15d436851b58b9206d28d9c32d222d46c61b0850d070d222e141888b0fa721cc3e951af8b821ce436551ad8d961b2415084b290cb21dc43251ab83ba008a8cbc055232d0e561ad8394a35308ec17851a785b20bac0fe51a58092042a8d1c5c50afd46860e385c500c206c28cfc0770f671ecc8cec8770efd466e42387c590d61f12409c82d102546668be880ca32f0d6c1ca919580ee1fd443a877ca3271b5c73d519187720eb466f481b90e6206a8c7c36107ae463601f8384a31715fc389865d09e946261ea85eca30f16e42f7487b82e243fc0c0477186320d1238dc50b0e3621ec3b89185906214ea38dc50b0e35460e18c834690e30be41a347738ee621c28c0c35906e145fe1ad8390a2fb21d43fa517b89c213cc216517982e205f232dc7130cb545de1ac858707660dc28bac78b0f69196e32d84f4a2e703bc0855169a2d214ea8b8c321023605828b7c325017a058a8a5c319229545b618286130e3d45ae29e91698692459e41b88390fc9459627c8536a2c7125441087aa821b04340098112a2c300f42d38265039a06628afc04907011d9600687650ec50e8e03683a2a2bb14f439a915b910a20ba8acc8330f3321cc3cc43a386c612bc2e383a2a2af0cec39e51558b360dfa8a9c59d038a17c28a8c293039206ca8a7c58902f91ee61b187b8a29b090c178514b85f60d228a4c049021d451e25183a2a28b0c3c188819aa28703bc09c473d8e221cf2899c363226545061b0804b004544fe1e0912e90cf076c0fe485790ea215a3b6c76d10cd44f66af8d5d09e944ee2d4804b070544e641687f0a26f21dc3d9513584920aea899c4a3078a0e72898c3c7225f16f489547b989460f141d0476f8ede1ee204ac14f012944b61b1839ca2570d8c1cf512186c64482894c185004544660d985bf0b960fa2565c51d0a4e2b2a3d3d1190f4d449e31a82208e371c1c38d51258bfa191a891c711036a17142e4873ca243172c1cf511f8b9206ca88ec0f50265446e0778132a233221c417511783b6088288ac3630745444e1b185cb074544462e581b4a21f143422f842ca21b1fbc3c5c86b0f15442e633874118d92026443880890a321ac42851098a1a10b2883c8770fd944162e581b28017002c000858d0c320dc4881c85110d61fba40fc887103d202e3ce88308eeb1dd440547bb90fa1eea880d0cf1061208e41c882290431dcc41050ff8fe220b43db50fd8a2210ca87dc30b21cd43e62f583eca1ef1f3c439879ea1eb1fb443b8844a1e719b4180871ca1e317f431545f78f9e21cc43f45f58bea15ac2fb50ef8aea15e432350ed8ad615b432350eb869a2202874c0970c16439a871c2ff21c5439e0ed8202a1cb1c3c18886270e511f9e38387e6a1c71c1c285866d0e39438641e8346a1bf1f843cec87d0f39437641e8344a1b7060c18681fc8f9b21f43e650d986ca0d9c27a50d784aa434a86ac23b21a7076c18682f0a1a3142c0ab483da19e1f823bdc77b103e12523f3c50b0e39193e2d283848c9b19342b9864e8ef31de43f347618ec220f42b447bf90c21efa3dec8870f79433e43e887aa19b1f7c865c8870f4d43260b190c7911e1ebe41c87ae910b221c44250c5812e080a861c30d03fd276e1a487a3910a221c3ef47778a3214744ed434d8eee1e8a1a5c34d05860d2a860c4ff05f2055a85fc51d0636058285ec3f5085515066358451190114fe2a084cd0a7d42ee30482eb09e9) (ReplayFast.packedGroup 6 0x3f7c90683848acb49c42638ff5070a3f7c801856507523fac8f0900b0dae483480645658aca3f323b1d1eb072915967d1925d1eee400c7ef80eb24e21b542638ff50b660d6c1c28dc91b8e49bc90681c70fee1ff48068877105a1b5c3b1885d20160d5c8f082c11fd6098401a92692012036c0708f411e0e4744222820b0aca190292ed2711fbe1b541c281c7241a497480650078b42401a86ac33321a949c62638ff5070a018493883a507523fac01f8085038e3f7a3edc8390fb549a60e380612342171410c821d24d149c62638ff50b663f7c93787fd105a212480184c7245e174a937c385241a40340e38061098e3fd42d9835b072e476c2458fa3052606cc0d685c524c24022906c061038e485a8f4c7390d990a5e1c2803b098e017c07791e920161b5c8068297241949b601d9172a4d70fdc21852698366499e14482f0a45f0e1426385810b0e48ba932c0db0709290e2e08a42a4c700fc1eb91d6a4c3082409b815b019a3d0491484450ff21e4c061525f8a5e455a92dc2a1223d49568c685d6a4a70fb48955249841204dc0ad80c2a46b0a5437682bea40b0a5412fc5c9035d044e12f8112a3df1bfc8f751df80de44aa40cc87d1031451e86f83428dc3172414a86e09d73196c27a80f708f10e161c28fcc86e70d641b94a438e721b223c1c06b054246d21c2d003070a1bfc7ef43858f060d8c8018eb9098e290c1d283b71fd6451c2518fa3027e3ddc02483850ad647d48955147a006290c1d291ee94871e0c8018eb914863ddc8a384a32469451e75c9003228e1e0c5218f771fbe495401484c7037e04fc7d191ef240a403403b91df0f09481603685c7240a0a5c1a882bd02721b8407a8276a3bf1f74425924894871e0c80191471d72131c0df8fdf24b61284251900d1f4616c4029925d1486494c8ef525d898e1b5c805826706ae0b0292dd1dd0f05492626381bf2491494e92983bf1fd549661df912aa4ab014c7d191f3852644128e0c06922291fd62c385af0bad1e0e8018eb9098e06fc7fa83b123e63f7c37686f9201a402c9268849105a1e0c8e0805506b61bb480684c7076206fc37c900b249a210c43a87f523b63e8c424882d0f0603bc9298feb0092043c1549254a49b161436b91c4a3e73fd475c8055098e0ec42d9835b228e06fc7ef91f309160e5c3fe882d0f8e49347d1806b05260afc0d68341041208c2926c4c71fea16cc1ad8eb9076201548f9848b072e1ff441688491fbe451c0df85cd027e3ddc92683e7009247d40898267201616148e286d7201a485e2e49216a4af17f439c8646a28f131c2e681d50dfe451a92ac4c70b620d6c1d88055072e476c2458fa300d604e407791c1a4aa3dda8a3d1c11f4601ac92b83630b96451a92bc4c70b9a07548e08fa31d723fd41ad85b30762015491683e724ae122c1cb87f510ea1df492a8f77009245ca92bc293026e05ac262525580aa131c1d881bf005201da8f8d1f1201947062638eb9037e014c8e0806f0b9644ac1d283bf1fd6161c8ee84a1201a16c42eb9253805a131c0df92519092493e416878300ed47760379112a3833ae409f8f7700a6045426385cd03aa3fd41ad85b3076249341f3804923e6122c25e83970fea21d43be91c10226042c15880f302de14c425d51c18092131c0df8dc70b92127403b91dd23ea044c158816f01ae47040b3524d898e3fd41d885b306b606fc8f7848b072e1ff44168849249a00940168feb06c20e142c085d6a49b131c7fa85b306b60ec424583970fea21d43be924b837e01da924c4c7077e3fac2c39247874a49162d885d6a4871c8431451bd8f0a46f42eb5241a37a1e12253c4ab094d48fe3c1822d105a1f1a8e6c06d239948462de839f86c60e941cf515d8a364572802c5f90c81213e43b884e898f401490884c6a47b072c042523b8b22120433b44c7898e400a3c7c8750f1d21664358858a47307c42c6840f23fd131e26383a5245948de0698209045948d609f8fa2a46700ec042522d8aa2132a3ebc8870fae0b42263c4c700c248b2918c357057d48be8c78feaa45b131c75c806b1f46003c00c813f02163dda915c597243548a62da8445072947b62bc864a898f131c75c900523da489e1b185bd079e0e7a8f6d005242247b2912c6b9096d47b67fa84c71d7240147ef91ed24023e8a8f6d1ed07c2400a8f6c05b03a60d6c0428025007e00ec7f58f770b7e06cc2f991d3052a1604805900d090247b48ed522386c20e12910c395243f03043c987f8a43316ec2f7520f89d61394258500786c201148035205852e0afa8ffc5f90c3147362de8363079647328a8c5770045401e21483828d9f109c20b84f4894f129c27a44c7a00a1b3c90884c7036e160442fc5bf0bdd131e90884c68ab31aa42bf44c7898e15642de920e853f1c843aa429b85360a7c17845598b7e3fd490c9003201a01542ac91ff00ee1e143ee87ff23b6217c7d144c7a00e16347f58361098e16f490244c79fea401c2c68feb0ab21554801805523fe0f5403b87850fba1ffc1cb848b098d1b3e80286cf242245442df87f0907f21dc41f856890df16dc1ad91db09221ff4353882d10dd1fc62cb81b70bdd1db63b687f0a43b218c434c87510d1454680192031fea401c0db8fdf00aa0d6c2df9151036606c47d18295051a40348ed87f710ee1fb4801835b23fe)) (q (ReplayFast.packedGroup 6 0x3cea2b2c1c71e75088e030912d04ae088c2b284392019159612b80c30bba0184896822303960214012803f007216fc0d88209122600ec51d8877184a3bec8ea85650e0217cc264859702da0804556822917bd159602b820904ae3f6c78091551ee23f9c0448481018215941b74efb8b7e072c7f68fe1241a474c7bc9017202a12442408c2a984b015c7e48eff1ede3f3c044840723aa03046128fd690ef015c7f48f051eea3f74044887723a603047ff8c258f2212042c8910706e9244e7d08f9f1df610e402c8089080e1d8e8c480c08447018489685dd0186095c7ce8057184a0214012803f007200ec11184390ec647bc7f6900f0b660e543fb910720123c223b1cfe31e021d8c7ed48b59fa23f243b18efe8447015c7fc8fe91e0a3dd41ac9009080e022407587eb0fde1e3c3af878b122622d4051811d017e088c7e54c2584ae030c2ee8f9d00ae018489681b7038e3f7421c807d01c23f847f185b31e8e0e5436a8c24a01300cc8044f9d80c244b47ce8085007e00e47d34f9d838e3e72879c59106e540368068ff6a00711642eb83fd2359309626487f90a6a44425d4cc25023e2ea22eec5dd201a01848968257200600fc87980848ecf1d9c060487787fa101c7f4803f0b360e0a2eec2570bba00fc030912d010a072c43b51d18df617d28d6c581070545be24890168ecf1e4c3b35153806616cc80491eb072d1d8e01990090b661d8a7d3cefb1f4e3e847cf85b3087201640198763201121ce3ec87ee8bbb21cc031886d1fda0ecc80745db8bba15542ed513b9086174a7fec43d08723ff27f9c06322593c362998166921b0fdc04a490b9b86371427a40c384ae017c89d8013004a00fc01c890b121a04d40ad916f22a6030c6e38f3a818710e402c8dc90b7e06c410480c30f221e4c88387f9072a15542db8ff31e1a46662039180a3131e443c991070ff245b68c085550729454e89d801300be04d4485886d02d6130c7fb490d80be242c436913b007e095c8068872921744ec009805f04ae45b409c890b05263cec21c8fdc9217095c89d803f0072454c012890b1e8a3bcc79e840720121fbc3ec84589217017c89d8013027245b412b803f0072454c01d8025121624341498fdd1e023f6c7b88fe300b2022480480fd0ebe1faa8a9c05f22a545be03e913aa2db017c896515fa1ea0dc28aacfdb080e3c028a9d12d2007400c7fc83b31fd144ee02f923d00be021402f912d04ae06dc89d80e1038e3cec7f18fdd00b216cc21c8f47072a1b543fc87d91fc2116c29a84c8a29f0dc42c38035108a441c1b9513b80be44b4879c257038e43ca899c5b3072944463ec845a8743170c1d050f39fc60eb47ee50e58dae175285dc5b3072a466422d500d8aa2402e37d84c8a013101c8bb5003875a0e9c7f74f478b66176c421884722fa1f641ca845900b20ff4779840708123cf47a38ff58b420e0a7a4c5e70deb1ba437a86630afd3ae68778a42910f16e4892487d887210dc7a448779fee0eb480748758b8a06c2439cff7074e3fb2437c6fb102121b62de83a090d713fc29d4861a1b23ae242dc5c923591fb603587ec90830174895483980b621ba348c6d70d2120de38a90ba873b0d841ce482d86c2478a414c35b23b5209e36b9062904b05c48a748158e0e45b2408c59b231106060b8818082f705c40bd417f82e205fa1b6c35906d90dbe1ac836e86eb0d641ba439786b60e5a39bc7090e6d1cce38487328e631c2439847e98e0e43ca38ec7070e390e4e1ad83928e3f1c1c38f47358e121cd23d2c7e90f491f7641c88368f931f743e447858fba1e123b5c82d0ed51ff641687fc8f1b20b43c6480790c2201a400c86110011f3e43987ce8ed321f43b442d190fa0b42402c87d10091f2e44387ca8fa3221c3e8423990b608e2401c85b10d91f6643588108f1321dc3c4447190ea11c21f9c87507e51d7e43a875e8ad321042b444d79052135a3e5c82509ad1da641384d688e3205423843f390060fca168c7d905a108e63e58238801b1da400647678ece00323afc75f00191dae3b5800c89c71c842cf84e29fd715e43154fdf80b248a213cc36304f105f62c7817c9f9b149c8b74fa386c2457a7bbc06d22653d061b091548f7301b43dc4f078b7e454a07cc14d01f1198e389866287f70d941fd438186c20e021c3c361070d182638a860887430d8c1d0447986ce11e20b3c14b02cd1ca638787288fcf0c1c3f3438386c20e0a1bfc36106fd3726035925a9b8f01ac900485d80de4442415c36122751f6e28890e4873b107c1c14257873a3fd412b80590fb51fb609b80cd03590e462d9835b23ce0e422b2c78f0fd50e761c2839d079a400a1cec363070a159402f839d0946400a3edd2651e811c8e0628022840f155c320420184020b5c1034565870a01848018565098e095a2b2c385200601847d1805b1fea131e2e583cd225512661e1912a86e3161c2eb435389ae0b443ed882a869f00fc1e18084857b018c89542978b8644aa12bc385098e3fd4938856504ae0e941d490031fd6478480586d723e1095e801885d201a15949388fdf052e3ddc1c284c70dae402c8f08feb006a48bc02f86d51fea0d6c6e48dc724de071c14987f7057e0af40d681b310ee0d3c1a982570aea15dc2b585730b8a1fb4178900906e2078493083fd0d0e0fec391849890bb) (q (ReplayFast.packedGroup 6 0x3bc47a6919b005a465c21b850181be42aa26bc373230214042358411100e135a7d2cfa71de247a40298fa51f8947a69138f4d23e242ac0348fa71de249248f4802d227e423a924cfa71de20ed493e51e99e9a47c4855806923363e9c77880770efe441c92491e91e5549269248047009240748cc908ea4933a9c752912f0782423c8cc901d1e8707147a151e981ae3d36826919b216e3e9c7788f6700a2082c83a92791e9a45f43c785bf039247a4060808701123cac939909d00de44140d8828d0442076c93f804101660ff407290ab249201dc22c87d90f0149fe83a8fa724fe3bc28f4c43d088a42ac84e806f22613d3683a92791f4e3bc4826805123361df43c380771e9a3cac04491e924ff3e6409f8dc71f8947a67a68f2b074a3e9c77891e9211e0ed485590b30e0249ee2a784caa3d349e42cd804924ee0e0c80e83fd03da028a7a6cf4d213a47a47cc927b24fb423c8fe90b2a4f73e9c77883b501ca42aa93ccfa71de200940158029203a3e6493bc1cf0b3a49d61318198a4e73d347ef52718b321bbc2f6526f80da44ba932c595230147c62de91f0a33316548cc52618b6a009c8f0460987ea182292ec23b0545496e1b992558fe61e1403b4f4d9f4e3bc47a683ab008a423a924cfa71de20e941da908f008a48be2cd9222a45316f41e091d2a44f47a47cc51e1886e465a8cdd19b23c242d47d38ef1209a06e483a901d1b8e011c90fd1891f89480638083db0be947c61e38278a3df16f438083cb0be547a67d38ef1027e3f148e690b2a3cf1c042f751e39f4e3bc409f907504c63e628f0cfa71de206fc82651a18b9606c28cdcfa71de2466c80e81b920993d367d38ef1074a0ebc1d58f4ca33741d40db8fa71de241340df90b50b3a371c0cc8fc504c6462609f8f989f4f03847d344c98daa15342644fa7a3123e9a7f0c3ad0bad3e9e7f090b31f4e3f6e01f83d720053e9e7958fa71f8a423c1ac8033080e3f6c06d8f670112015c0308fa71f8a3cac8269233010a3e6401e80eb203a05c40f6875f0f0e028a7edd0b3074a0f3484e805b1fb610dc21c8061216e3bcc7b34fa79e5641d4859805f2312498c8478fa7074a0f341ee83e1213a42ac85a840720121fbc3ec8459086e10e414990b71e063d9a7d3cf2b21664624931908f209a475c01e901d04023e9c0f68fe1089a101c2178a02a313071c83a516fa4aa0e528b6d18121ea175a8afc03103da45e28aac5a70331406e116919b0bb540662b5912aa02f00f40425013861a439a807c0af085d400e0308084a00316740cb4fff84ba49a27f8d137108a175a7f7c43921753fa63f9876f02fd3f8607390aa9f4f06ec85a8fa59b8e41d27a6d0ab211e166c1ce4f458b7217b27a1c5bf0b3a3cfe0d981b1033243540cb4f3d8b52066279dc2df04053cce2d481969e17018c91344dd82fe407221ac03d032510be21784dd08693ae639c8eb89e0b16cc1d683950ff245f43ec884320053c0e10f85c503691c8e0778723237d3bce10f8874922745bc7d248b5a2be402243ec33505451d8e23b865f01f1044e124810c8187044c0618f428877056c0b740c384ae030c089900f1e7e10ec799805b074a0f841eb8f451e7a3cec9068f4d0922454c80b443b8226244c8078f3f04ae030c7a18061074a0f841eb8f451e7a10ec43e85c503660a4c79d443b81c23bcc2038fe88227044c0e5806101c216fc0d8820901860f641f083a504ae10ec21c80591fda3c24044840700661d8a089c0c3074a095c21d843900b23c1490680e10226406c78585b701120e543fc8793018208248d0901904163f42089c257087610e402c80c3074a16cc1ca917d10861fe442c87d90f261fdc7828061038e03841c491891fc20f5c7d3845b0a6a22d408985d30daa1312089c5b301c210e42ab855b0b0e44446e08dbf1e063fc4934803b02253f8612b843900b20e942d983950ff21e4c0708fcf1e12022443b80c1202608248d04f0584ae030c1d2843b1fc20f5c7828fef00b210e47fe80e11e153ff601984071fb53fee29d8fdd8ed220c27edc459101e2034883917d22d93c1602c84390b660e543fc87d908b203848aa487780b23f7c105921e8e4f08ec137471b8b9206c221dc06101860e9412b91e1079a21dc7ed8dc31b8a161c7ee920d01c2400478285b10112402401984070fde441c3c587d9108a028c7e58fa108b211742e985d71ff610ec7fe86d7045249a47ff871b06a21c9c60c51e1a01e3fda7eed00f1fb9476e0f1857e9ffb444c7fe51ad908a174a8c4c293249206b2888c20b0c8144362b98628a01f01848894fdba01e3f6c7fc500f879a0f3c807501781c23bca80ac1170ec940361fe83869fd311647f3c87320113f6e1f08ff69f431634044803303e2028c88691809f3f14d40b74f9da1da461a7b9c5b91e97165c2f74f03a20e01641ad8f731e0603ac0448f4b0ec93de6202917690ef3de41e688769ef33fdc1e18fec9eeb0cdc1784f4ba01200bc7b94f478de60b02797c79d21813bee2c185d2984b16841c34bdf8b864452489c083018521de1eb8fe88bbb1b9c8f445658a1a10aa111c5fd1059030e12b80c30bba018489682231e663cfc02d8565010a009401f803900763cf47798f2f080e21dc7a285bf1df6475479d8f4b241a16442408f4d06ea47ac414487780b6454c2488f4d242e) (ReplayFast.packedGroup 6 0x4ade867871ca56b1a5c39952b38a4e02f40b252b183fa168c0cc52af860e142c305871ea55b060c95492ab8e4207fa954c18304e14a9e3328272a54b0fc422452a380ce008a950c881253f1f7429b529d815e080a94dc2670c65432619490c90e654a6631d87348c0f04040ab45f78bee0942049c2030126181c1fd529784ee4a5617281fea527140c335871ca52319ac3f3528f865a0882946c6a10e6549e619192778d321cca939c0cd0441201e87685b90be105063cb81408f43201c3d048239046223a92cc5a7032949261fd84f48f2f1e743cb522780923fd290fc047032547b608a86930545478e050898494f729ec31d8af0a38b16740ca519b959a0284627519594b202f450d518980da44b285ac59522bd42762ce904d807a065a80ec5992389043e8f19227021d0d4e23583529f8b46541cb4fa7a33e457a795c02d00ed3bc60338f02821f043c80e927323c50e7e015919f250d043e7d38ef1021e427402a91892169043e087839f01ae3caa24dc05300ed0e7e85a849b0b86043c034839f1f4e3bc4015817723c6466c826928703aa1edc78191d9052601dc0298fc4a3c7126c779810ea3bf16242eb51c58b721bbc2f75189a3363dda879c069052d42e6131810ca167120487950ab8902453a1cec5a907a20e72779c0671de5423e2ba91eca0eb010c0cb4f998b5249227a3c4a32229043e7d38ef1021e42d483a8dc71f8a462408790b520ea41347d38ef11ece40740dc8f469ecf011c93b4f47821e42d483a81c924f23e9c7788f6700a23d1c3db91d900ee0e942fa870121653d1e24d810f216a41d47a390b90b2649e4089c11302fd3d1e2cc81c90dee461a26ec1c5033113262d4804b1e7d043e264849b0b8a13747d38ef1021e487a2abc06b052606ca087c4c90936171408784dd80d606cc1499074821f13747d38ef11ece01448268fc5021e043485c85851f4e3bc40df82491f321dfc89b8f4702fe155a7a3cfa71e8e3bc27cccfa71de201dc7a3c02b0aaf478c80e44dd893617147d385571de1043e087826720e9043e7b3904d09923a9c80e8f4709ba043a7a3cfa71de206fc02080491e56423c94383b70f6e476493f4ea7808e169c136819889bb132424d85c51d4e3a9400c80f1036206cc10e821905460bc413383511e8d132624d85c50992427403784dd22560f1485944dd9f4e3bc4855908f005a126c2e284c9213a01bc1cf85871ece014482681bf00ee1dfc89b85cd222a44ac1f684a31f8a3e9c778813f1f3241d408681c104921372855c49b0b8a132492c909c89933e9c77890b3251a423c8ef85b31f4e3bc41d8904d037e3d9c8cb843921560f4426485810b12492480e44c99f4e3bc41d885b31ece014482681bf00ee1df48be83970916465c21c90ab07a2476442484c923894a3685985b31f4e3bc41d8904d037e3d9c028802d0b0e01dc8cb877d23b210e48be884921560e5c8e2848b25171b542a684c4a4b301bc92c52898b4a0e1a8efc02b23bd4a1e2c4915ea50b16a40258386a3bf49cc80e50b78f8a08b27bbc5b3076200ac2c491108aaf0e941d891df213914062bc856d0d19126e85b919b0a0242d42ab8f2b09363ddc80e904d250716242d78ff122bd49fe013805100ed3dde7bb91d91092126c85b8501216a16bc8cd83710bae423c2c08585009642e493f9074a4fb07048f94f779eee3f1424d85571e5642dc28090b50b5e466c7d38ef124fa013c02880551ece427406f90ab116a423c859928189460efc896527d89363e9c77885571e56009c8cd80769eef126c7d38ef10aae3cac013919b00a601dc83a8f77203a140485a877f220e155c795927d21564024847804b1f4e3bc485b919b0936014c8b785852172160493f527da4fa42ca93fc2650382066293ed1d910923ddc80e849b216e140485a85af2336175c1b88581211e0f44924c04b244545be01385af222346f403b4f778a0242d42c48fa71de2014c24d85571e56009c8cd80770efe44dc8af904c89373ddc24d8fc49eef140485a8fa71de20ee485583b1213a3ddc859449b874a140485a8fa71de20ee485583b1213a42cc1db908f1d4e3a9409f8f990a9e3e8c26184130836125e24d849709e9155e28090b51f4e3bc42ab83a507720edc855908f008a107c1c0500d87fa46022abd16f23363e9c77880d71ece014403b80d71ece403484e90b70a0242d42d7919b0efa476442b8849209a0dc42eb908f0aae16048889249087a42aa939c1c120e9496692c90b2a2df42dc806909d1f4e3bc4016908f005640742d49249215645bc21e80d71ecd49261de839ca2df140485a80251f4e3bc4015901d005a423c0148f9922de42e42c2900d213a42dc2d7919b0bae211c3ec845907fa20ac1df90b2a3d3098c084516f8b5209b41c380af0335403685b8501216a16bc8cd8fa71de201548f48395232e1fe4012802b005a1f6480e908f22de16a4855900d08b147a622284371ece036485551e18b0e135a8b7cfa71de200ac016901d211e16a420f83869f4b16bc21b916e9e9b153c26145019e9a3e9c7788fa5213a47841d78500a3c347a484790b71f4a42742da8fa71de23d348cd8ea71d4a019c939901d249200ac8f090aaa4e7012c7a152498b360f4c1ce8f2b209a407410081ed1402489e0e49074873b01141ce51e9a16e3e9484e85b51f4e)))) (q (q (ReplayFast.packedGroup 6 0x33aa53dc0df198522b645682d905d6080c01883df016e17e4988858f02fa1ed4428861908121f1453b861704660ff4988814f029629ec0698d4e94f70b64175820306821c5c27482e1233629ec39e91230d66154c3ae48ad81720b64175820300620f7c05b93111a1632fc0dc88ad1a16163c01281b922f244dc42293131a4e072468953138b5e175c1db83b11a2e346c691804925024c36681813f1a0d22b616c82eb0406053c0a5932b13f902e616c82eb040600c41ef80b7262202e468588ad036e06ec8b78d26915b163c01f85f9004a45e43da88510f8a186498d80dd14ee33fa05cc4e109e600c401f843305b20bac10183df016e17e498880b9115a163c0be87b510a21f1491c8619263629dc06e8d4694ef082c11648ad807e36fc155c40f00fa280a05cc03f036e02e498e8dbe817306dc01f81bb0172103c8b78e34817306dc98940b7a62213cc2708d2f1bae0aac05b8cf3007e10cc71e840f140606ec98640b7855605c4697802509e613840a581b902fa22b44fe896b0f6a1edc3c580b71b1601242198e3d081e280a05bcd2f016e037c6ae8089017203f43b540b79a5e13cc27080b68557163c697802509e613840db817d0f6a1edc3c59139264600fc0248cf31b160aac05bc4311ce2102405b42ab829a052c09f8e1f1d0a36c42a78133055605ba05bc4f309d21384277814f029629dc4bf80a3016e034c89e53239a5e009427984e1029610cc71e840f14ee25fc8c08375264633cc01d81031b154c8e27984e909c213bc1d583b5076e028c72c8e711d2602dc8f8913c87bf00c416c82eb040613cc0a684e1029e450401e804708660f7c71e8d2f19e6362c20781f12646061c992c10115054c8e50181bf261b3a4c8b7c5bf03610f7e27084f3029e05348a08433006200f416c82eb04060f7c8b78cbf036216b42df8d27037e4c328b7c1f122de4c76207931394ee13a417081b10b921cf4562863b156d45be66c81b10b9616fc7148e3500aa0ec42c181bf22dd0f7e023803d004a061c1ef9313029e05348a093178382381a989c1f1081e163491c8a8310a644e48c08375020e331c0e283b71b050f7e0db81c51a4e16bc986403185b20bac101814d029e0f7c018817722824c3c98e802326260d8c6958e9d1c7239542da8033036e070c0e28cef1d1e0eac46ac055119f01dc92083709193037c110403187be0b641758203029a0b840a79327264a4c4498f80310442008c1b0932326220d846958dd31c72027c20388cf1cda3a3c06e9317037233ba018d311029a053c99688c91ba600c40118577119e06c474781b7262d2326464814f0296034c0a6814f00460d8446a532d9192053c0a58d2f2657082c0698cfea6234cac9888d2aa64b13cc0a684e1029e4c92995c1ed03e2374a994c14f0296034a993c2d905d6080c279814d09c2053c6fb93271a1d0f7e16c82eb040613cc0a684e1029e0f7c6fb8d0f263a4c9e9939325a64a10ca993cdb703e605340a7931f081e3794992c36100454c766878df705b20bac10184f3029a13840a79141261e008c2198de5036e0d8c207858d006637a499289092302020c3f98cd10f0a4c72992c3a9075637d40e88cd0a61f05340a7930ea647037c98d532186360d1a98fc14d029e234c011531ba63610242028d16a637347c2078e2c91ab052c46a88d3113202f46a3840f19fd0f7e16c82eb040613cc0a684e1029e008c1b0857108664c6c69583df1ba6065c0e08e1a87bf0d8471c80330ae217140f688d3080e39b44678e8f262e06dc0dc85f107be33ba98bc3611c7216540f6803306c6395445781cb19de0eac98b48cf86c639541b08e39075206ec41288cf115e1edc04191d919de4c7602a8076a6374c54989531983763fc4412531780aa3e9a98ac1ef11b94c4e2b8931303e22372989cd0b032e070468948c9829a053c4648022a62307bc685524f829a053c92781b7037e32fc01e930f804615c40cb524f829e05348a08d170b5e4c3401183630ae2346c0cb83a90386175c65f8849005a0154927530d829e05348a08d17007a011c65f8d03076e453c2408d330b4e344c0e09306a61704740af53098b9601bc264530784ca0652982c19f0342445296bc0a102b11e8622884fb014205643d092d6a6070c5c13f834726031f4c3f152ff89fe181a950c127025a008a136c26d25414bf60f08220a5f70d841b2842aa5af13ec96b52f98cfa1a142bf52f78a3649dc8ad853aa5eb15d42b5868ca5e70fb41f285bd222949de1919276a5e3202c29d52ef901614f2976c39907c54bae27584e509694ba60b192e78f4e14ea197c32f067a1d6a772d0811dca0eac84952e588d61212950c5a70335205627d92a1102930c6336866f18614b8e27e87e8a5c311d407c52df80ce06b2969d2d310fd4b7619485290e69094e17e817904a54a9e07d92a6a24f02d489352db8b46065293bc51b24ed4b6628388148bef19c42fb52d787e2104296ac52d0e794b4e40d8484a56b148495a52d1863a1cca948c88325210c0618086710e39208e4118494a59702ac96552cf83b60cec11052cd830609ba965c0a500454b262728430a58f10b4962c5a12445437686e871ca4f314a493c4345868a20f438f52c389d610c22fbc3010bee1c72960c7d30f554afe2e281aea57b019c11052bb910a1cd295cc7a51039) (ReplayFast.packedGroup 6 0x215298bc0b7001600c401291111a4e16e498b93310756345c4378d22a66300948888d2700aa01dc3bf9107226e4cfc0e29330a67f342c2c78854a66300940a6814f2282011c68b8d030b1a4604859931b1a464cc469953179a4e0b641758203036e06e46858d13036616740ca91bd855217ba42ad31122f2342a05bc00b0062009416c82eb040602dc42a9317237a4444997c47d1aa9444602a8583037e0ec42d99110a37b01541ad8025011246f49978e35009601246e78d8302e206e40be933b997a1ec2997c3ab045d46f62c181bf076216cc8de927ea62f009498b81f11ca206fc99787c3045a082499d80491aee04fc2e281b5266a368299dc4f309c210cc99e8e28a65f160c279814d09d21384277814f220e44dc0be890b228238a420783b723014c5e27984e10b8644ac1d283bd08664c5c06f932ea62f07c411793171c6a08240df822d24fe47643e3532f83e24cf46a35317845e014471a8583037e06c47d393171b7d49563da87c5245308b4104932901d12156038800b078f053c0a582ab01d104ee0818d76816f07c40058031004a0b64175820309e6138417380b702ee05c42c781b922be1ec41e3813b086221541ad80551f4e0eac1d78e2d1cea012413b8d7b049a2a0c04d8cbd81fa1d7a42ac3c70b7201c40128cbd074a03a48798854997b06e42c7915f0f6e47643da878b03e23e9c93f80070146102498d8d4f1c920f04879413b816e06e42c7915f0f6e47640058031004a053c0a5913102763e9c93f80550556352a09dc3c70b720e9442a83ab197a38c409d8fa18dfa384a65ec4e10b7213cc65e8701102210cc2a68466997b21bc703485589c20b6439481b90b1e457c3db913903e2009417582031cba393437d84f309c220442198e29081e0dd4560866b15850f1e0dc858f22be1ed43c585b903e200941e380a3000e3e9c1d2927090a739341d78e64878f06e42c7802508120f1c42983a507a60f047d380551c91214e1fe8f40878f103c2c785b9263649c40dc83a5078e3e9c02a8e28906f19c40838d8c8f9349548c0478d89022ae223ec14f02960aae10f80d2816f02dc0e2932e816f002c2dc82d905d6080c0a6814f1de606cc05b91410b3a47142f78f0705520e946a18e07045f103c7d040b79de601c46dd80e92402372a045c2e709de485c914400b8062005416c82eb040613cc27484e105ce13bc41b800b036e08bc0dc81bf0556022c6eb8e93016e387a155c2e709de342c6938d13016f16742df92172675022e27084f3006213a4277883705d60b8405b800b036e08bc0dc81bf055610cc1108025002a0b6410181f108fa4cfc045840f263647c4714408b8b7e13a4277808b1b7e381c714859d24fa485c88991ef0969022e0f8814b12fe163491c885310aa1e3489c87c906ea460404583a5225632f299fce35267b103c55f447d88fa38d42c69239081e0eac426c8532272460223ec5b506b607c42fc85bf08fa36ec703859d0b1a48e4207857f109a2344329876088fb16fc17384ef1b8e485c23e859d267715fc914d3070cc511f6274838909de12ec6df8d931bba103c2488aba8557012c1ef422f801606dc17582e1016e088427084e909e613bc41b8031002a0b6410182e705564cec65f81f1045e0da445681bb19d633542df859b1b8e485c2bf8ccb19f6198c8e9922907a60f5466e84b319c2124421b8ac8845f4cec65f81f1196e0b64175820300620b8405b82210556009427984e1029610cc66c858d2472103c429885512fe1e3489c87c906ea022e28280b50412028c1178ab701160c6c17c852702c61ea43ce876908fa055a99dc2eb05c202dc993c0db04414c8e240824d150d0aae06d8cf280170bac05b820900620b64101800b004a0aac9938cbf007e00f468b93111a1616349915339a26e1f0a993c1f1045a1f0c4279137247205f4456c8ad009600fc66648ad99b200f46df42ab89e613846978cf303e200fc21982ab1c79002e05b8209006200940059311115a163c991d179249f42dc3da400b85d60b8405b822100620b6410184f3029a13840a791410866011c0a7814d22820824012814b00164c8c927932703e208b43e1884f24724cde6b9813f1b3a381c999c29323954c9e68b83ab264d493e0a7814d228201dc3bf8781220e1f1411681f11a2e340c2c690b32302348c699931b249e349c0e285bf26630f6c8ea53239a5e38f40f8840f1406070470f400b829e05348a0932300a601540a7814d2282052c998800b02664ccc99ac2931c154cce029800b24fa4cca005c5f91a0e002c6ce53338bf2344c703800b83e2103c005533180a6015472c8db124fa387a991c055074a4c9c991931d1cb14c9e1d2931d1a354c8e0f8822d0f86213c91c8e29263b172c13c48ada622342c6eb822d0f86213c91c8dbf07bf01246b480b9829a052c09f8dbb1b260a4c09940b787be02e44569313199a0b641758203006202dc9888025263a4c8c0da9327265f07246dd532d8a3a4ba2993c025199a4c8c0ea8dcf0526364c029932700ee0edc09f8dbf265701246b453278b5e160c27984e909c213bc3c091d90f8a212453b85d71a7a0e941d8827912154c8e2d685cb0b7e370c6e780550b060ec4888531d829e052c4fe820b01a634f2989cccd036e06fc0d885bf1b9d22b605c88ad036e06e40dd81b10b7e)) (q (ReplayFast.packedGroup 6 0x13cc0a684e1029e00c40118361108237b42168d0f06c2379442ac4071249210601886f5000e17ec6f8478d87b2488a37ac14d029e4542018c0311be10fce23085f080631e346688031036e0fcc6f280151a1e001c4208ded076a21541e58de900aa16fc2cb82e709de21bc6fd85fd0dea3dca437c4371ff921560038031036e165c2df85f0908306dc9008de08f1b00c40db8df107c2474224dc5730c6100c60188df081bb1c8431740318b7e0fcc6f28025000e343c17582d901ba00ec0238cd103fa36dc0188dfb093637b42fdc6fb0f19126e1da9261233237a43f991cd0f0a126c6ca40318b2e13cc27085fd006218b41ed842c81bb0fcc6f28025000e165c6878d6d01ba17f401883a507960f6c1f08de91bda45ec668804d00aa101c3168077031606143bf8a1f220e041c1b740dd9ada0fcc6f280071a1e37ec2fd803d19a21bec3c68ded076a498406e8de88f1b165c1ed85ec8bf70fcc0038597009a0f8403943f3800e165c6f883d504cf16fc039c6fb0bd900c600a859705ce13bc2fe85ed1e9217c2003c031001601cc6f2804b007e36dc6688df1000e06dc0de8df51bc2166c1ea87010b7e17ca003c2d905d6080c018800b1bee343c0398de51be2012c6db81f3009235b401f8cd1004a05f43da87b70f1647641338df507e637b420483b90146001c03b43f39bea36dc0be87b723b233441e883f30bf637a402a83b100ed17ee3dc80b687e737d466883f30762172c6f443f39b6e07cc668814d0296280409f81a502663652133c5bf10dd03768e680b7827e3652039c00b1a1e37dc01882d905d6080c27984e106d216342078433016e07cc6db8df1008e35b403980dd032a169c6ff848102022dd206ec1c11bc101ce01e8cd1008e0b641738187032201cc1db83ab1bea37a42de91ef04ce09ca039c187008e35b401e8cd106b200948c087eb01ba241c51c8073013232f206ec0471ada00f4668814d029604fc6ca8de1239604d415284bd02dd02de27084f306d210cc0058d0f1bee103c01882d905d6080c05b804701ba3782133c3a523aa37c206ec0dd1ada099499240dd9ada1e346ff40b789c213cc1b484330016343c6fb840f0b1a00c416c82eb040602dc0268de1021a099c55c87291bfe2b0c3358ac10dfe37c205bcdb7004a00ec6b6810103021edc89c810306e9002e01882d905d6080c27984e1001634ac05b84331c720fcc677803d262217ec03f8e551082356406e8e6d080e0e9c555484181ce395473683a708722ab22fdc00b00620fcc67785fb00fe0a5a2fdc00b00620fcc677803d1ba64c4405b8e391a56009474e8841216a17ec3da87c510aa3a3c1d98e6d14ee03746ac4855801600c41f98cef007a374c05b8e391a56210401292110bf5210617582e1036e06ec74785bf03620f3c42082208bf742d43db91392332039c73643f380160b641758203006202dc71c8d2b004a0fcc6e980470bf63a3c0df83b710aa234472a847d1d3a172c2d788b51cda09e41e28e8091a30edc0df814f0296015403b91d901a621243fa821f1d39215600582d905d6080c01880b71c72009469583f31ba6011c2fd8e8f076e06fc2c38d5900a249fc3bf877d23b23a04883917d1092402473687f51d3a21542ec86d50a9a22b472a839709161312456c3c5052d21562d885b31d4a395425083c5225917ee71c83f31ba621542fd83a5075644bc72a48558b3a06dc0ca8e1b0b7e46f40d945fb9c720fcc6e9859d1b0e17ec3bf910721663a840e293071c3517ee09f80771d0236bc02a91cd1ca90fce0dc90b50f6e47642fd8e8f07e6395402a83ab00ed17ee0dc90b50f6e47641db927f2506356423e8e9c87e706e485a87b722724764908927f233235648f88e6c816f00fc0248cef1b0e04fc6d7814b23960a4c70d400b80620b641758203001602dc1f985fb09c200fc01d84f3086621540f888ad081e2ae40818d7e915b00fc71845fb87e602dc672446d8112028a1f9c2d905d6080c018800b016e21540f884f309c249541f9843119c2102455f43f3816e0b6417582030062002c92a8cb710aa07c401284f309c2052c22688ad06d20d642c6840f086623444bf854f01be2af4661851d09fe14e4044822f105e028c1d287870f160a5c3f78cdd06ea29ec3af846d0f9617ec22083f2915b0b6417582030062002c05b925510aa00944568cd902e201241e88cc726460f4414b8cdd06b629ec06f8cc301124c6a53dc05914f54c8e2c781f102fa06040db81bb049a33542e28ceb23a633da98dd33b198d495642a84f309c200fc2199323115a039c01f803b1ae607c498d807d140606ec03f92551c694c8e27084f3007e10cc0f8933ca62f040c55c5255807a00ec98b85b924aa475298bc2d905ce09dc9925255807600f416c82e703a609bc9924855804a32fc01f803d0076345c9888d0b10aa349c2dc92551a460f848ea81d31a2549566818d0b1a2e0b641738d3304ee4c8a42ac58d037620943db9137227221147bc8d1f1a460f7414b8d1b075216cc2eb40b7801600c405b93171a36170c92a8d2726624cfc42a5331837e170c012814d029e450499885c3267f44ac1e28d22a663345c1db85831a3e3de488388450bae16c488a8d23094234da92ac00b016e4c5c68d85c322560f2c6914855816e01c401880252622342c2c781b924aa) (q (ReplayFast.packedGroup 6 0x37b40184cbd8b4233ba46ac3df0062194c0df800711aa009c65e8e9d1a0e39b46e54d07878a448265ec5b300aa2c6c03b8dcb23b221242eb83710b0236fc1e88cb691ab00c40df8d231a1616240158d2b006206fc4568d2f0b5e175c9208d0687bf00c432981bf07be348c6c38ded1a1616240158d0723b221242eb85ad0b6235fc65e43df8062194c1ef88d509e613840a7814d07be450421680070b46194c01881bf06c6008c6f885fd0c5a079c0c28dff1bee1e043e29229006137fe2e683ed148137c627984e1029e05341ef9141085a00c432985cd1be237fc71883ed080e308a6ffc0310ca639541ef4df1829e05348a08e651bfe38b21efc0310ca63a8474e83df1be239b21efc0310ca63a8474e8363037e05340a782571e92375c2d788b51b7e0f7c0114f498062095c6e586531d423a740df8df70efe441c8048dbf077e3a9687980e89d43009c0df814f029616cc02a9197073e095c93084391bae0aac69e4e9d837e173427984e909c213bc485839f250601440298e591a9636847798f0305260752747ce29163636fa46ac027037e1734279814d09c2053c0a59141085a0f9c46a8e291c5a16cc8cb9261087238f41558d4691ab009c7478e490b662352747c14d029e101c45a8909147216cc0118187008e2dac0808d769cdb06fc1cf928300a23a1423e8d529cab0d8c0a6814f2282008c0238dff1c7335cc09e8e03827e36726ffc363037e380c42291071bfe402409f813d1b49380e3fa83710b5a16c46bf8eaa9bff05340a791410046011c6bd90091ae537de013927f00ee014c09e847d1a7537c60df81ed250e0e7c3da805100a61f141168209027a4ca469d4d0780ee014c6834ded837e361c1b1814d029e008c0238daf9a0604fc683c13d1a0d361e0a6814f1a3634ac2d980552282345c467c02d119d34ae6858d1b163701547bb46539b5e194c67985af006234ac66c8ce5197e13a41708b1b19c222d40db85511b0e335258dc3c501be33cc17582e1198608841058b1a9b5f00c43298cf31a5632fc2e68cdd0d4e330c06f8cdd19e6336465f84f309c2338421683e7080e10dc6104d87a42e1bfc39e83570eb51a9e044844510ed194e6728031000e13a427785fd1b0e06dc0dd8ccd19aa168c2e281b31de6485c2ab827b198633ec66585b100ae03a44568cdd0976124441487fb0c8e200c39586a70ca6253c2bf4d87800e34ac66c8ce5197e00c46d78ce11b0e22d26d7c5fd029e052c4568cdd0b66170467d8daf1be2034c66180591bd937c66f68059043e330a6f6c14d029620a41cb8ccb1ba7122c09a4daf8066161c3fb87fd220e44dc42491811ab249341fe8ccd19ee168c92145c18b82495a6c3c5ad0b6216cc67d8cdd1aff128488a4d5983764a1a695ccbf0062001c175814d05b2053c8a081fd199a07b40dd928319e617f469546e189421b82695c5a106c205340a7862d1566343e1bc802294f7001c2d185fd029a0b9c277814f02260fa401185c30afe495c33186f314f533be20e921a997b06fc69b8ddd073e4a0c0288eab08fa3592556c5c50b923aaa4cdc055072d241e0a680470215131e2fe91a282a3039c1f1411386c20d8c1f440b78b42241a018c0311bea343c0a581510226131c6f485b3016e334401f8de50752039c6f08ded241a40249998e030fd636548be805b09220e5a05bc1bd1b6e37840238d6d02964ccc05b44c7822605440188df5098e33440de899b1b6e011c6b644c7898e37c24cdc1bd1b6e378493e80b6822700c46fa81511336001c08983a5155a33441db83b91bca37b465bc41d06fd2ab601f8de50766039c6f6413d829a052c2518134822700c46fa8151150e00946878113007e00f401d80e71bca36dc6b68ded20121fcc3b7810102fd044e0188df502a22a1c4cd80251be2334409e807702263782543c5870b1237940258db682271dfc89b9107004a2a1c70186ed155a379408980471ada42cc6ff865904ca1a32089c0251b6e044c0264aad804a012c0248db71ada05fc124824d0da237fa543d1d91092491253dc72105d60b6427186331443062c0fe413d829a052c02a80531bd23654251813d052637824cdc151004a37c40188df51a1e001c17582d90b0215ac2d085a30b3e37940fe899b144201346fa8cd1076e36dc53d87b7022529ee8ec9139233237b403b805500a637a43dc8d94944337fc6db8de505b20b9c01d8d6d04ee1204126807d1441266e6db81711bca0d646ff802505b20b9c0a581b7037a3784668803b241a155c6b682771c063654240824d0caa1b5c0758a87133648ec04c81190ebe218a0a8c14d029e008c2b88150908306dc0de8de124ea36da0a8cdf1108200c46fa8007143e37940a7814d00460d8c6f480e719a229ec37a8d0f09d213bc5568dff02a206dc0de8de11b6e066490b85570366380c6ca84bb05521b5c248895082a30d8c6f483a90b660d8c6f48df101ce334402a8033089a052c2a78abd1ada120485988a3127a1fac3f981510a3a14e48be8785105e0e5c93f90cb26152af60a6810a955b482c37c8de094f705340a7857d0045287e2d083d1120f10741c14841829a053c420802291a315441ab816e90df0ecc45a48419bda00c46fa8d0f09e613841b083631bca10b46f483b3080e24241f390090fde1f6420383b301b6116421c8d408063) (ReplayFast.packedGroup 6 0x45046e781b903da01dc7d387810aaa1f148cb8439246e35521f9c3df07e633ac6bf814f029a0d8c01180491b0604fc6d592811cf935fe01883df009a0fcc7348ceb1a4e053c0a683630046009471a808b1b9e011c6c18cef029e05341b18023004a349c734808b1b9e49f470b4cef827e36aa045c3b5011608aa436c1c914f50fce0038597009a13a4277913f07e607248f991ef242e12d4979886c87e7344c0268e0f009a44bc1e584f309c244fc21685cb1c0e001c2cb803105d60b6420383f3149a07140fe8dcb03da2afa53dc59705ce13bc2fe8f730afe1bdc3758662919319e43718662811743fc8cc404d87be01340459121078a39f2045c3df009a022c728437fa66636aa045c3df009a33ac0458e931a4e00c41bf8e3507561a9c06f8d5486ff001c2d0841d1cfa0f441bf404d8b7e037c175808b05c208840d882eb05b201340e281fc81bb009c0168d16809b022c17582e11192013400384610b2e44c40a684e905c20b9c277814b0b7e06c40e481b50bda1b8c37d8cee809b001c53d8597029a053c316857b0ae6008c06e86fd0bde17b40e7804d1afe0ac40864d7f829611940b740dd800e18bc2cb826d05b20b9c06e8271000e29ec0a7814d0b2e18b42bd8d7f004536be6eb8dc30b6a465a6cecd871a26382c7038dbb00aa16547d34d87837236ea06ec0dd000d35fe086804c94f7165c20e83d306fd239e8ba80a29073072466a426d85b20b9c2df81c50bde471498781b30d02011c154827282231bf42f7408b800e17f4088826d01151ede72683ab1c61194e01580271a15159e39f864684db165c90d862b0b72191c230873f0bd908ae0dc90b48117001c0888cbd07be00c46938ceb1c6a009c045822b1b9e42d43db91d904da49fc997426d874a0eac14b8e50845733ac2d1865304560144997422b8b46486c1fe85fd0c56022c65e8e3500ee1dfc88391810b221c8474b4117808e09b2045c5fd036e06e46e78e170b8a168c987808b002a15fa088c00707be00c417582d903ce07f42d1865314f604446938e7d029e05348a08e350b8a22b4728805506b2009c2fe822b1d36239c0db8e171de606c40d985571aaa082413d8dab011220a43fb87f90f26191c05f872b022e20e42b3876491cf16dc02a814d029601dc3be917d1052266c6e98daa845722b472888e71afe08ac1a087390a9a1d6a6bfc1b7242e385a115c055004e01dc909878104121f1411548e78dda385a1f9c1b71f4217ba088c3df000e0b6417581fd0b46194c1f988e709de16e416c82eb03fa001c2d185fd05ce1bbc331857f0c8e005437785b9000e0b6417581fd0b4617f439f81110c51239e2dc85a30bfa052c2f684610c52191c3a088378e8605ba1f9c5b9000e0b6417581fd0b461b8c0e285ee8223044486d83f2822305340cc81110bd6244448d883711cd1aa6354864694f70f7c0038ceb14f63392677c4b1196f04d41514a7b8b7217ea329c14f029a45041d282970ca633ac2dc85ed0df63392329c3a50ca60eac7288e4d0f6b16e40394653874a38d42dc85ed0df638c21efc00705d6053416c814f07be194c3da8a7b228207f465e4a7b874a0a5c46a83b70762361a46accdd075233623dac65307be0e943da8ce1075a3a9466e47b587be194c1d283b907623a94724465387be05340a786530f6a4504425c84b076e0ee4716484b99c20ecc66c47b58ca60f7c018814b109632fc66681ed03764a1c3da8ce50f8a08cc1a0855102dd212e0a6814f076e0ee41d88e2d1cca39241b0928100463694024813f1af5194e1ef83a50062001c32988d5076e0ec44258d231a2e346c20e92271b5d212e50d8a7b109638f253dd31d037e212c6df8d4703da4a1c99c8a769437212c71448d58ca60f7c1d28031000e32fc6798ccd03da06ec94387b50f8a29dc661931d19ba0ea466c884b8b4232da329c3df074a00c4175814d05c2053c8a0884b19e633641d48cdd263a330c110820b0ca606dc8d04653829e05341b18023008e194c663484b829e05348a083a5006206fc1db83b11c520d8c011931d008e35cc71e82eb05c208846a3820b0ca7286c0c3810115f90f7e018814d029e194c0df83df11aa4504677802714f6212c6bf85b300aa01dc3be91d922fa21244cd8ded0916037c6838e3d0b0e4a2c2ec4d078fea3f7c6a3484b94f6194c01883df11aa33bc0a7814d228206fc6838ded10961e1406f8d9c9bdb3a143fa8e309b3b009c93f8077027b354c029813d1a7535fe013814f029a45040df814b1cb238a43fa884923b201dc0298da1266a04ca53dc3df029e053446a91411afe361c329803119de001c2d181bf14f622b42e285870bfa009c32592571cc216c46ce877f23b2441c42491810bb20ff436b86290e4239726ced27f043e352a53dc8d51afe053c0a691410b9a393414b8a7b1c25361e71888ad1c5135fe00385fd0ca600c41ef88d519de009c0a7814d2282168c0df85b300aa01dc3bf877d0f0247643c4917d0f8a21244cd848b1afe38c46c385851c82053c0a5854d0de21c8431586290eba079c1fe834108da08ac8fd8d469b0f16cc0a6814b0bb21b5475c8e45105204d46ce4d7f8ca600c41ef88d519de06fc01385b300aa01dc3be917d1336122c8ec88490efe441c1c4814f029a45042e68587230217641fe928b07d2154c2334cef9a46))))) (q (q (q (ReplayFast.packedGroup 6 0x39e42488a0881ff00c402683df07e60aac0458ce11c920dbc08b85bf01fe39c42da8055000e165c0a6814f2282071471681b3075601dc3be917d1336122c09d82071cca1ba42f74207829a0b84173814b196d04ee6e392171b4a20a473c41178372095c7078f671b8e35ec09f8da481ff001c2fe803107be01341f982ab0b72192c10f80e8811703fc1b7808b00620f7c02683f30556001c103813b02f6101c68d8117026905ee7148437087238f46a385fd0b72087c325413b811603fc1b78207089e00c402683fd07be0fcc155800709e60bac0a682d909d21384277814f06c245040fe922b026a0f1c4858e59037207b409d87c3226e05ec0118101009235da1e3c4f309d21384277814f0296015421b84391bae44f40dc81ed01a601dc104923e826b04d468d436f829a053c329914101b9081e07f83f3040e346c1d78031009a0f7c155836f0b6a0f1c697436fa32e06e46858d131ece371c986420781fe022c1fe803107be01341f982ab000e101c1038e29075e115c9158e3d24c206e41b78dbe88af00c41ef804d07e60aac0458407040e03fc17582d903fa0dbe7038f671b8e1c02103c08b07fa0bac0a682d9029e45040fe919a81ff022c1fe803107be01341f982ab000e0bac0a682d9029e32fc66e840719b245040fe8ccd245607b467984371599022e003803107be01341f982ab09e60534270814f011632fc07f8ccd228210b466c8207245616e40a6814f124a008c0c28a7b19a9081e66e83a70066053c0a58cf3086e16d435388c91986203c40680d3220e215c1048207230103fe018808b197e0fcc66e83df009a0aac00382eb05b213a4277817703da07f407f81b719aa16fc6e39217199612ec67d849111b229ec564843719e503fe04582d905d605dc0fe8cbf006207b41f98cdd07be013415580ff19e610dc41c8a0481ff0b64175817703fa00c400383df009a0fcc155859706dd022e003803107be01341f982ab0b2e13cc0a684e909c213bc0a7808b074a0ebc1da88531a3638a48fe91411aee242c0dc81ed01fe04ec3da8e588277053c0a58a77045a47ec6a540ff804e1f0c89b810102f5022e018804d000e0f7c1f982ab0b2e05340a7808b1a3603fc0db81b91a16344c8a0855a826b10dc69740ff80aa05340a780ff1a16450406e8d1700ee1dfc3c091070fb2460446485551a5e465c08bc43908fa33fa07fc055000e165c17582d902ee00ac0fe80770efe1e0488387d924ca345c4648d2f0bfa48ac08b862a811700c41ef804d07e60aac00384f305d60b642708027026a05dc0dc808b03fa03fc2168e292456498471e40ff809a03fc018813503720b64175817703fa115c1f9813b263e03a40248ab9262e1fdc6bb413b86c205340a7802305b20bac0bb81fd006201341f9804906f22abc074813b0fef06e4013814f0296015493080770efe44dc0bd80d3020e362c0ce8f0288af05340a78a03115e2804687917a826b03fc018804d07be0fcc155800709e60bac0a682d909d21384277814f026a07f44858457036e361c6e392171b2612ec6ee849111b22aec05c8023265645ea22bc59724c2375c1b7c5fd245618ac08b917a826b00c402683df07e60aac6e584f3009a13840a7814d228210b407f802700620f7c1f982ab00aa04d43fb87f90ffe441c3c487d90f0a11b403b81b708ae10dc5b5836f0206241c4e44b6b9c7a3bcc6a349c99afe3bcc69c4457829e05340a5845709fe2adc4e4891d0a3a008c29d818b25d220c45b982c30f3a181a09ac04d01fe00c41ef83f30556001c0e28135029e05348a085970ab51c067018d728ab716fc78385ef0e020f9209ac055029e05348a080271c0e156c40781350fde1e2c2368d431de6387c464c43708b104d60a7814d2282381c0a591810aaa266c483848b1ade04d409f8d988ab7441c3c4918108da15546a183951de610dc70f40ff804e00c4026800707be0fcc155859709e60534270814f03ce07b45b5877f0efa1e04883917d0fb2156c8a0842d245623240db81cf1c16015407f48c9829e05348a0930f008e232422c84371c1638a46bb930721663972464ce3d1afe387c85993071d51156e27984e909c213bc4858dbb00aa07246e392171b2620a46ee411786c216e40a682e709de053c8d1802306f223242f640ffa4c20d6c88381e7004e13cc0a684e1029e4504216922b1c7a46042ad85911d52045c6c5809901fd2dae018804d07be0fcc1558b6b00aa014c6d08dc71c152dae01881ed004e01341ef83f3055601dc5b58dc31b97382c6e38f671b4204fc6bb4b6b806207b402683df07e60aac003814d029e0d6c6e58459101a45f41ca85ad0b6a2dac1b091411bae21b46dd4dcb86b600c40f6814d029e10dc21c8b6b2282375c989821f1a792dae01881ed03ce0f7c02683f30556001c27984e1085a48ac71e8b6b1aff375c70f8f671b152dae0138099020603f41b787eb123e1d7a155c4f3029a13840a7814b1a4e33ac7348e51075e35fc15581ed1b9e450421683e71212008c0238d83027e0dfc70b40ffa20e1d9407f836e8557349c6758e691ca235fc1d784f3029a13840a782ab1b9e450421683e71556242401180470316360c0808b6a855735fc02a83af004e053c0a581b924c201dc749877f0f1211b41558d549aff01541d78027029a053c0a584071c6a) (ReplayFast.packedGroup 6 0x469c018804f09c213bc03b877d22fa28141f9839f1a56242a1f9c9fd142a1194230830314321e8450b439f8ca622d48d38031009e052c1f9839f03da04d46aa4d2b9a7a3f7c6eb4a058ca628146d781ed07e522d645a8de91a8237d46fd85af197b11148cb4a0d80e233bc0748653234e00c4027884111a217f465e8a0d116a37d46f280770b0e1dfc88391810c960ff42b5921a941b33bc42091a702960fcc506897703da465469e4cef80de00c2668c5850cb23582040c07724fe0202665c41d1055210646886e9836e1ba46658cd10b46322c018800f0fe20664131806b108206fc6778d8290831ba466581b719a2322c018806b108133466688df5037a36da668c1bf0372373a665c6e9164a06dc07f8cd119d6322c0dd8ccc90831ba40db8d951bea06f46db85a3191600c40078841027e35b23f8ce17037e3782374c1b719961fc42dd85970bde1ba47094ccb8fe216ec0db8d0e8fe31fc40db8ccb191601ac01847f18b7e06dc68781b70b2e332c6458031001e066400d82eb05c20b9c27782a30fe2019c0d782210bfa15fc33d86629917010c6454ccb964a06dc2df8ccb1a1e3352665c1b7199636dc6c385bf1a1f165c0884ccb8b7e165c0db81b90222378265fc2eb05c2481495e9216996f1db491d4c8b8b4607ec0cb4c2180f6001a5b5c2c10e4209da592c061000f039c0708006959303940184abb829a053c03780228bbb0a542ee48d19c363a040a588d0956f165401b8aafa33e45e253dd23f00ed2826294816290e721cc8c04a07808e4c3a4e4c50b060e1c7a46ccfcd119343341a348b59bea0ec46f448af876e38c242ac7c3107310f421c8e58901f01bc8d047ff8a161c7a3fbd21709691f0e27984e909c213bc6a7913d086e352a3dac10316491c061d68fee8deb055c2b3c7a511061c7a22cc52924f2431c8b843f39a56349a1efc02722210f1e1d7926081ff00c407f806719850dbe41582ab883a080a09ac96b017a281208bc4010f9503fe67280b501d2052c2a7816f06ae3352045c6b1096102060a680290ca647a4681404d806e16541ef90b48063001c073804c800f013400384f309c204ec21680ff010200c473481cb06dd00c6026813b010238b407f85c5000e053427484ef029e045c0d980310b4600f40cc802306c6392470792170aae458413182a91cf2369425d8e751af6124436b8481191500c60408031022e013409d8e2d09e6138421682eb05b207f415582570376022c501807f14020dac5034117809a02040e38e0e8103013409d8031029a053c09a8117036e072c0e18081078e38d46e78e51080e00cc0f6859522f20e9c1efd0ff23010f1e27984e909c213bc1f983c7201222d43f985b30ede356448543c79c5236fc2d98d590b123fc208bc04d02760f1c1ef811707e70eb41d98e28822f0f7c1e380ff0b8a06c410481350c6a013409d81171c522dac2d98059011210e49104117829e053408b8023026a13cc270804d027610b442a411787be00c41e3800709e61384026813b085a03fc1b78ef3026a0bac16c803d03fa045c20390090fde1fcc3ec876f08b2356469e84391b850f7e02680ff0b8a05340a783630f86008a08bc03d022e1ed403f8a00878f001c27984e1009a04ec21680ff06de3bcc018813505d6053416c814f1c6a101c1e38363004600f401d81fd1b9e360c0f69316878f355409d8e35029a053c72883a7087224741f98c2086df17142fe83c6826b03fc2e280070bfa13cc270804d027610b409a836f1a4e0f1e2cb8f730ace18a21b7c03101fe04d47798cff0b8a06c410481b3009a04ec68b8007029a053c0a583b306de168c01e819900460d8c68d843900b242ec29a816f054a344a1b7c13b1a2e0ecc67f814d029e342c0dd836f00460d8c68d843911790dbe68581bb0276345c01b85870076340c68992171a6e16c41b8914f108a211c24091370f8a34cc691817f04621be41248341058104d602681c71a2503fe279804d09c204ec21680ff05b20bac0e181fd000e01f4380408186c6172c0118081225503fe1e3804d006205340a783df026a347c73480ff06c646840118209007a095c0dd924f1ab103fe1e381351cd239c4026813b1c5a347c0188e4907521a9c07f4135809a0bac1708135007a1bd41b74135806201341e383df09e6138409d842d000e0bac16c81fd0e0204d42e587c380fe44aa09ac4f309c210b409a8ab7140a1ed42038d0b0376349a3dace35037636fa09ac1350f6a101c03f8aab074e0ecc72847b59c5210dc71e4701829a053c011855b8ae215ec31643df83ce156c1ef82aa8ab700f498743df8276045c1ef83b31a4e07b46e743df8276045c0a684e909de053c1ef820706c6172c01180250076156c0f68dbb23e6485c88a912b079a12d22adcd0b1a4e34bc6818595037616bc8a787f5108a44dc22bc10702fd0f7e09d8117029a053c1c483df1a16349c09a81bb117a28ec1f9c07f00450f7e0f684071b9e375c7f388c8878f013417582e1039616fc1b7d32703610aae68f81ed04ad045e08b8d16840f13cc27484e109de346c0f6890a827705340a78361007e008a08bc1ed1b7d03fe06d8d4e811705340a788af00450136026808b19c20fcc0188d1f07be0aac17582d901fe07f408b81c91c1d045e12b81ed1c92045c27484ef1c1e371c90b84bb1b4a)) (q (ReplayFast.packedGroup 6 0x16fc0078031008a1edc2fd839e816302042df800f0062005446885970bfa468c058847da4ae048a1cfc39f07560ed4724439f9c520ebc71640b18c5202c431540b9810202e470984ef001e16f400a88d109d207246e3886d197e12d4889437f801e44ba05cc00f24050206468808101720e94803837f07620edc4578e290886003c0208e3886ff02e404088d1074a401c71a83b501ca39a209ec043004502e609e8081029611f41b18abb0172385c029837e817304f4040839f1c6a11f41b18abb0086373c2ca80411b0601bc016884100ee1dfc883913701720dca23ec39f1c6a00b442088d1029e394402a847d1b9e07ec02180b307fa108c03b8e690efe441c8c080d70aaa355426bc439232d11f602a839f1c6a11f40208d830b2a0154016884111a2052c03b877f0efa385c883913722fa42cc0bf8e971cfa09242cf86f90d1a196474d882906fd11f61cf8e350b2a00b4420814f00ee2adc3bf81e7220e4034059439f91a2088e2d080450b2504f6111808110820e7c26b800f008a01040218649027a11f436885870e161fd41b885db1bae362c2d886d51d56387c14a91b504121b843f787f30f8a1dbc118817f068244d2370c7f521663aa43708dec8e17003c0a588451092441c89b91d906e601dc02980b91ace4ccc6b740b988ae02e2368c14b266d04f6022804300820d8c42088d1027a36fc6b98d470b12014403b877f23b244dc424817f0bae09342d885af1c8239143858e3c827b003c0218041108204f40a587f3220e1e14422807706e2014402985b11a76359415091ca827b2104368877f00ee014409e46d18b0e0dcc42091370da221248ec807700a234f422b8d388da344dc2c38373108223441b885db0b621b543868d691b2205fc124866f1b1a167c368470d90820dc42d887f5226e161c1b9836311a242cc22b8dd71bba376c385c5fd0cb2167c8d1464981020e7c26b8045008601044208db71bca2a1c6b680d71a82014403b877f220e44dc22b837289af088c221c36315750e7e1118363004a2aea111c081108223441118025005a00ac014839f08523a3c6b985a303f6066c1318e06873f053c05981fb0e15088e26b844310822344324805500ee1dfc883839f07fa069c111439f9082015403b877f226e441c4688097029e02cc0f381fb104a0e7c385cc251b7d192642088d1029e392421180d90166352c0f381fb00a2370c03b87b31049135e221884109ae1dfc03b80550bbb014406b8d4a89af025c42088d109e613a427084ef029e441c89b85dd09ae45dc1fe80b303ce07ec412839f1215177646885a10b2710a41c344d7908223447478e2902ee16cc8cb80d70872081a221c0430082011404b88410296110c3bf807700aa014c6d093331c15110e4208e8f226e441c420858706e60e7c6bb84571b850e7e2c38359108201542d98077232e1df48ec917d10920e5c1cf870b0e1a32ec0b8876087e7079c059439f8a3e16cc2c38fe123020fc426b4223884610a47164207829e351c69e8429024307ec05940a388520f9a040c03100ce33bc018804f1082234409080811ca237a46a58d1b0112081c93f877d0f1e028c0608209041639642e2921282470b9c27787210cc5028e6a58de91082346c468820724fe1dfc3c480270112168c018800f00360b9c27780a30245081e1dc82071c91048e68d8d4b11a2396441c8e490246081e1d283b7199638a2091c20b11a2168c420927f0f021f1411681e7032e0704705408191a204846778031009e003c4208123076216cc040802700ee465c3bf877d23b21e248be88490446354c10387c31aba287c6834207809e01ac69d88291aca16cc46885a30036210431a85fd040e468c6688fe0844700c403588d10b46003c00d82e709de022421c8445040e36c4051c5fd0b8a468c3258647033e06640cb81e701460ff431492f90e72198a103c5b3009e0e5c24588d110522ab4103839f04463a1492b8e8a873f39c473c85dd1c1d088e556800f11a2287c71e92571c89081e2d9884106e102062d983b11082234465c8cff01021dfc3be910722fa0e541cb8441088610e46918d1f143e03748f08d168103020468941a78b0e4602091c031024601ac6d5412391a237d46aa8d270062003c1f986a71d26013c420802700ee1df48be812110523a6c2e28123041217f439c86488247234400783f30d4e3a4c2e285fd009e168c09181e7032e04d60cf864a8247009c4208a7a824333bc018804f108223440a591a70ca60e7c03b877f0efa44dc8be81a706b604d410481a900d6067c0918df51b9e349c6aa8dab02e23e9c0f680890eca15544b58121072d048e1ad8031009e210432980770efa1e3c8be85b3072e081c69e8d0b1b26022405f8121024622cc3af420790822c6a0d3ce511bd2081c4128dc2826b00c409a81a7009e210432988d119de0e7c03b877d22fa088c2c98b1b1a55164e90988d0844700c40d3806b009e210432988d119de0e7c03b877d22fa1dfc89b8df51b9e349c6aa8dab216a3e9c35388291c6a164c7498e9b04463a5a1cfc031001e0e7c1d883f387e60ebc734439f874a39441dc83b71436392209ac653234e33bc018800f00e22104468814b01d2283445a839f07e6081c6a5813513f90fce1d883ab1cfa287c71a439f908233bc3298a0d116a13cc274807101d2) (q (ReplayFast.packedGroup 6 0x2ade11f82f0955b0bc40ef857e941b0c345064a8780d6448a32ec65d0afd29ee1f683e300c64452521c0610359286e0ed830d0006435c0fe4a198122079250bc18b040128360ff825584aa0bc2502c533067a1cf24fec6450afd25ae35e857e91ab077c30448bd8ef20d1a45ac6430c1122ce19a82f0916313ac21548af8312075243ec1db21851ade0d5857e840b0b9410246698cd220fa356c6ad0d6e15fa43bc23b10f921b60c181d490ab1c248ae4853875a3e92425c5b31fc121061d69152907316bc77d40b78b0a02da414c52326151f0e29490c88c0f0bfc30347b3861a4aa23d0c1bb25051e3e0de8b1a88e30d7c238423982ea08e2354c3030d51177629485dc89af0c8c26b4285860e0a123c4c5a7260d0c0628183008f0b00d4859477f80b620a23b2c4450b6a082c802470da0d61b5c834470b80963cca370c1d121391b4602591c28d5f0ca486588850a5217740b08693022a12d2354c50925ad19e6284834721be4b5a329c4ff0c930bfc29d880b25fd177619487328ac30c1c285879d219e055c95387e68ab3140c081830702ad135e290928c88fb146c29d44578a2e21aa211cd251a4613d21f9d16302c10f4e16f82d303fd0e7e291811d02c10e4e29d915b0e650e1617282d5030607fa1bfc221011a4a8a170c30d252a09c2143c2fb25250a16285815884db019c8da42678d5e1562115c33d1e19081e20a842509e905ee2cf84c6827b0a1c1648284826b01241c34123829a053c09e412189421b3207fc5fd01bb170c32340b98a9a1d4a05bc5b10dae1762058c69f107d001e03280d280072c94001800719c902067268e31074e3992003c0b10102018c00340b191a2000c42080b1074a02041df8cd9079633ac2c383631576009407f8041198e010c66680b919ee02dc67987f5108a44dc0bf8cd504921be43908632816f000c07f808106c621040588abb015a053403792cb11a20e941df8cd9079633ac2c380250082331c0218ccd017233dc2cf921a8163000c04080b7000603fc46890070162039442540b18006020405880b799d60dfc22140b18006234407f900719b202041b188411576161c00780dd108a1fd42eb8cf30b620e842508cfa8103000c59280ff01ca2c9400180b10102234407f900711aa33642c38cdd0b6621046708fe1108a210c8be80b701bb44dc8838587004a01040218373198e115c66640b7800603fc06e804f016e0e5206ec0dd016f10e405b40dd829a053c4878022810302040018b2519d502c66108081000603fc058800301ca03fa05cd0b3049a3fa205bc0d7198502c6468822307cd0206001808107c223442cb8cd50b7e07248f3408191a2165c1334027806e16548bc400391a202c400183f30102009c2df83a50b2e01ca013c7b7016e214a001c0b10886234404080b1004e02dc0018e29024200c403384e90006138427984ef11a202040588027016e38a40908d1b017203744208031009e01dc3bf91370456242c3be878f06b20bac1708d4b026a022472c8221041602fc0e2806b116240546d04121908223440a7842301b202cc6a581fb00a204846e14027800602e405880811082234401383f304da370c015817b1cb2081c0918e28840f2104468814d029e0d8421480230166013c03381e700ee352c3c0820b216d05ee1f9800311a20204013826d1b8616fc0588597108217f40918e2906c210a42bf847d0c51048e2ee8121805601dc3bf9107029e2adc1cf9264804f00c403885fa800702040bd80270052000c3298d031ece344a001c8d1010202c40bd80dd005600b400180b90b2e048412b8dbf06c210a406b8207087221dc6eb85bf0bfa191c31481230afd0486468826d01010376015802d029e02dc06e8dbf084604820bdc0550162020442088d1029e0f4c0bd8385016e108c06c80b303ce07ec03b877d22fa34ac55b8d471fbe38f21c2c17b07a601541c480b101022104468826d01ae01dc3be917d1a560e143e188551fbe39c21c2c055108201dc3bf910711a2053c8cb86490b6a079c05983fd0852499471e426d838a322a0bdc3d311a202042cb85fd02f618a4057862a82f702042dc88d10bfa0f4c02a80b10b2e01c4420814f08fa137403b877f220e192c10480d723461584059826d07fa108c0bd9265230234f41c2855509ad05ee1b08055108201dc3be917d11a20e24716817b232e0e4c48788bd0b6e122c2f58a431c89158602a884100ee1e043e280b903ce08b226ec01b0afd11f62dc847c82471ce409143d391a2020405883d3026b00c42cb85b9003617f42bf82e709de04d47b985610cc619ec33c84dd234e18aa2b0c5970b72006c2fe86a90afd04d62dc85fd026a00c21e9c3d300aa210403b877f00620d6c05c808109e613a427084ef0da201ac37085550ac216d4697913d1b623e9c044876501d635fa370c4f309d2138427791970dc244f421c8e7107b63a12370c437088a353c1ed8d528da3019c01843d3806201c41e985fb80ce03a21e9c8d1010202e40588597016e16fc78383890be207246ce40b787a602da1f9c36301622aea1cfc3fd07e502e604088d11bc216fc0e48d0e8163003c01280811082234417582e1017216fc058839f0bf608840d881c91c16387c6a185b5197919263bf877d226e45f41ca85550b6a45e46eb45fb801e164e06b8030873f) (ReplayFast.packedGroup 6 0xa143ff8097227d39b608e8e6d073d3aae3379014979f3aac5e751798b2e43c2344c5a70d1132568bc8c95172145e63369178a30f01ac0da4d65856a359232ed0d90cba13d232fc65f048d43a608d90e885970ccc165517b94ce05e457251798cd62e128bbc2fb0e3d3936355847309611efe2e3918a8507364434c87ab0fa60a0a3d6c32106522f5a141c2370505092e1948e4d256907d63dd82d1049607d2107c7ad0f7e083a786ccab1e1a2b92585cb0b0c0d45d611b83171b064c04140516386220bc28aec5a50d19456e0fe85fd22a7168c314501585fe405485d46d98d3a1b628a8d2090c0d4506359873c992b19bc64a513f8c1608023e7c2ff02021f3c303513da1661f82330c66108ea091a4bac975042b0cb41858214a2770c748904f3386523cca752c31d1d49222e23b86628e6f0c8c39b86a1023e222a89ac237260544c6389824505e144b686588851a79449e17a91128e6f148439b5123a17643ac18051219c3e181a6e5cdcb1959405608390149b97372c5a150e3823e438a88fc79d0c0d444e18e8346a2230c5c18e8bd6a20704740a250ff8cb21b2a6bbc3371aed43ce2de857e825f0cd409750e986421f4413f4e699cd21e7a866d0cd2191438e19186a11116135a868c5a321a1435e12082f0837b06f481350d1807a0662165d0cb110a350c1728d3c842b076c85988890f5234f20a0c1010281084e10a82cb042543363d2888321c543262858606a1770bfc282810702ad17de28581070bed42de3f08d82a1670c1c285879d219e42ca69ec3291a7942d63cd8606a1670a14874871ea13b1e740ab507580963cf23e7c79f0f9e093a834c5990d11405687b8250a01b1f9c2858881069a181a802c20303fe3ff602191549fe306ec0dc8ecc9fdf011c8b94fe9808601041374fe785ee07d24fec64313f93f862e286469f4f0c3c72a87289f4b45cc74b4fa184e6011c1384f778a520ca40b04a09865228227b9c03f085d3d262ba85ee9e670d1c8668d909e1b184c6334f0387320faa75cc59d0b3209d2755c11f023627a2754c59f0c553a966a587349d4314bc39e4e9da58209fa74dc1bd1d753a5e13788b3032d3a4e6d08d909d1f168c31547378d421cda745c6830cf61ada73ec715240d37ee2b9862a83af22146fd87090642432c4428a091cfa02d43eb81d704413a16095812500453a060358e789cfb0c8c29485dd04fa058255bc713156d39e611085c5036539d633387609ce311d427a434985ee0d22736c7ab1cd31e640a24d99866a3662491c92300453986459907504dd397665c84309a8714a419490cb110a350a459c26f0b4e09ca291c23b11650fce29183f29cb321142ea4e5584e2168c6664e5199720bc2726c88f0f5e0e7a724c53102cd391635982a29c8320f43f34d938476364a71ec5050206122271cc7990285375e0818dd6825f14c409781669c6b17243654e31869a223a714c53321b137762dc8ddc9c3f437c1a347978f2e0522709c5051c25386e32a8cb69c2f141417c8e138206055a707c2e504b607fa506c70f061a28340ff84e104ca1ca2705c10325c9381e1c39285008a07f2701c5770af6191a6ffc061223d37ee31a92dc9bef0c1c8684df58b7e07526f8c4730d5619ec66843f388d60fca6f6ca050dce1d7266ac3290a52471c96e47f18fe233526f4c3a91db534de1838d369a730c1c2858d389bcb017c0994de1a30e17bc6eec5bb0e79376e17281fc9baf0c1c86887a5252111e623c84f49ba71ebc44785dc9b9f0c9c95a4dcb8c7631fa0a0c3070282434212cc25905e1370e440834d0ab136fe030871a9b7708842e28db180c206ca2ecc3a50bb136be01d82749b4b03ec13b4da1a18e4b726b3c33b1acd367619c90d29b331ae46c9c12f05450a0e08d82829b2314a48b845078a0e102438f4d8d8ec244ea6c5c00f0359361e12f885d035a01ac25b4d6f847634ac86a87131add360e18b83469aff077c0ff4cf38a660cf46794d7b85ca09da38ec2fb0e3935de362873c9ae71a4c2ee4d6fa1aa1c5435b4205861a08141374d6d830608026b4c64522ad359e322864319793596341818904e9358622289309abb19146aac5c9140933de390827299e733dc6798a049aa71c8413a4d4f8a4a4a626a5c8bd1121351e88284b69a8717748f681609a83136c27584329a7b4b748938a089a77103c8274d398e3e43ac1424d37a19e1e7428582850e3e025c30590129a6713649644d2f8e2a077c1784d2b861a0634341827085c3182c33282e09a47053411e90d281a3142c1838d2302ad033e06880ce9a4f12942624d23a1d61f9a68fc6550dae32da68dc06b0361345e28984f49a271a1c1394619a2061862687c52722e1342e866815c9a0f0c6c464839e9a0743340b14cff8bfa07fa67dc30d05ca09640fe4cf78f06448c033822a99e73bc4891806b02cd33be08f814499d70b9416b82eb1841337617282d704e1033e067802299b30fac20e83e8979f2f3c08e89ae99a308fc3314cb7996e1e12666c27104e6011c0cb48db91b615fa665c9590afd331e21983d10861330e358925e997f08f40114cbda1a608fc2bf496b8d8625aa65dca7b001e00fc88a83ea96372c6c1104cb987ea0fdc0f24c25808a0fb2610d1db05e12c9618d8317135d2aee18c8aba9637019c0d94b0ba1be0d2a55dc3171615)))) (q (q (ReplayFast.packedGroup 6 0x40641d2839d05da0b6c80b93290e1620ac057836ea033464467183b11c95405e1ef87b92322405c1d883a919b61be4671501787be1ee48c88cdf1c960edc37c8e2a8f7301843dc46f9873a1be43854f479ca638dc1d38e6a8f730e943dc4d9b9c66393c1d38e66998b0e7417682db032606642d18202915b16a42ae47c98daa1b5c70493371c851ee61ce90168cdb01bc80c4615873a02122aac59d21e50f7e1d291e4873b0e741d291e526650e761ce81c11c1a172c30a8555198a07040db866d1c221ee40e283de8f7301bc6cd805324a21fd471088ad1c2919b670887b91c29185630a81c11c1118561ce81c116e915561ce81c10aaa169c30a4555998a07040e281c3036e155433693330b96157498e85811e8e1f242eb8845220e47cc70447c99c6e36b4016840500a61f22929c5d7108a441c8f98d75027e367a7a3c06f0b963d1c929533d9c32382471190ab1ae1494e22685cb00de494a999c39d038238328f9c02d1ef12dd62d486148cdb070433685a31c3919b61ce81c10c2b38342aec7150e260d8c8f94555838a070466285ad263a070c2aa844d0e2a1c4c70e85a30afe0d8c1f389188aab13c422684df0c1610ac2d681b70e2a1c4c70484050aaa22bc2bf836307ce24222aac4f1089a137c305842b0aaa1574016840523021fbc8838851108a185470c85db1c4619ac3368b74998b07040e18cd68da7213c3348614873b07040e1839d19ad069e38a870f1d1e18a40fd83fd198200cc0d344a5894a1b4a50fc60d000a20fa467c5c50e2a1c4421c8651043e33121cec1c5073a0f7e0e08e18873b233c98e85c90e2a1c4c2d483612346012c1d885b300aa07040db8de31c42389c99985db108645f41ca84371c2a38441ce8a1f1a2a0f7c70e48cf876216cc02a81c1036e233c70446d38e261c442e482a10da5485638987110dda485299cc3a90f094cde389870f267148562e384a10d9143962c383b724291efe72f86d71cc50bbe17783b90bad0bbe38a84f105de139c26f8e4b1cee1efc8728e7a8df3012c17682db266d1a26389870f04ca1be43445251805a494299dc7130e1e099437986888d1f0994347533984ca1a223abc3570ead4cde1ce8a1f04054cd62a98e66a1e71c54389836321e54cce38786d50dae46647115331881e4602997c3b1076e38aa995ce7f076233a2994cce91c9e0eac71953259c660ecc733518989464622991d323075a0ecc71553239c960ea4717531f81b635326a2c0db1a894c7638a871306c216a42bf531b9d3e1fd471d53179ca638dc1d58ceca627161c2c28e4290e710142c6887308b93c260f78f08a62311f48b38d82a61f040c7348e12a57b0c7427e92bca2d70c6c28e916a9acf1c446b3530d820637dc985c80b08ad21ee2ca887a9ffb09947fe5307861a434c697864aa4730fd4218478d807e1e32426c40f0066213491c5303806e0602980d1472181352e6a592d0a2f745ec5c652ff95ae184c62d52e981c210ba43dc87b06e94b9e0578200a5af046c1908d028777174403a83baa41337dc9048160a5a7181c904839ea59308dc87152c1a57614f295ec2fb08fa4aee45e883aa55b1a0492152a9868e46543f252a78c361822951c2f5068d4a7e28b853aa5330c0433892d2a52f0bfc0ab5035864e0e4a817d035076e0ec4817470180b21c02913c2f9244d46e636e91b8916b078c45a4d4f864e353a94ac2ff25fd222e122888a85b30bac001860b05b2080a948c02b04ad4a3618692ac8e470194391526185f24982898c14d226128c68b88a30a47f146c91f853aa5170c7418c831716214a1e8fe91bd25073b541d98ee6a5030c0c0ac5279832216aa932c51b0a3a25ea913c303244d498670f8158a4bf146c28e851713d93b068188ec1075640da92bc79d0ab1495687592d8a49f0c6c1cf524d80d646fa922c79d050a025c186820305ca1582862c561050a0b948624871863621c2900c8310a791e9e3d3853ca3e7172c2bf4dc99b9212c2829d053037e0edc80f5035a06a0eac81d5053a0a60eac82d4ec5a3e6409275fd1fd1daa48047734ebd9d8a3af41d48ebea4870c3c3945241a53e223a91fd2bb105d48ee28d92d0a46f0b74169827081e703cc085522b87ce0d841bb857ea4530c7442a521ba436378a913c307154d48861db907e8a47052c2914679860619e290dccd7037e3862908c6f104e5482e2b08830a40f0be40ac51fda3fa42241d59096a40747f476a920187523b728fec3b1076e41e28fdc5a30c613c960f781ed1e4947ce76581bf20c547c62cc859d04e147be08a84b2a3db040c0a251e986560cb442e4e0f861a383a8f3c30f25f21ca21c9c51b07254786288842aa3b70c9468151d59fd202ca8e8c0ad004547362d1904c893715ac24d4aad861a2ab28e3c4730d7612d269dcd3b20c1470e3ce8158a37b424484f83b11dc546d619b873ca34f0c3494b47a78f4e0582681c51d25ce058212ec31b1a05095612e82549eeb1c4411d8f74a3430b9416b8276a33f13f427d8bf0a33732fc17851998aea15ac34350dd85f643728cbc28705f64382788cf1103e63f3a7bec53d0f4e058a689c2730cb222ce4598d129d873eac761813f1ef946563ee853e9a7b221486581db066634f28c5c6a921be0d2289fc5c70965405638592db0d1610ba7b8c10d1ee11ffe183879d219e) (ReplayFast.packedGroup 6 0x43cc38a870f0162454c71d40b186de0e74520863707be38dc2d9836f032203ec1c483e70162169c1c88e4701f6483499e43918c6e169c2b583df1c6e160c2d9836f0bae210c8be80fb073a1dfc6cf8557267902c61ef819107120f9c01e83e30c6e38dc2c185b306de175c421917d073a1c5438982db05d206643348e470f921dfc6cf80b1234617144628557242102c62c185b31c5e175c4218857108a0d6c71f84370bf218f41c888bb016119a638a87130dbe0e240c883df07c618dc71b85830b660dbc2eb884321e60d6c1ce87130e1e231c44988b90c1a1d8437288c50cce1a1c72143df8c6e06441b7839d0b3a0f7c71787150e2622dc2bf85b91c7e10dc51d43df8b3a0e7438a871307be0e742ce86d510bd0f7e46183df14d918de0c890f3073a19a431b8405149918de398859d0c6e06441ce87330e261c3c34386f71c211cce73b848114b91cc63348637006a0644879836f073a1cc42d387330b66216c8558e7690b73de487a885a8e6739ac74c84050902291a398c6690b1a18dc01a819106de1c4c38787330b66175c8a788450902441c7bc87308e6719a42c68637006a0644879838906de0e7438a87131cd6101451c88b923020f9c3f7803d10a2065c0f391ff23463a52334c19121e61c54387866922a639ba398ce6710ca39da334c19121e619a439885a70e2a1c3c3148e828e6318dc334819121e60e241b7839d122e1cc42408a3d07ca0f8c4aa87328cd318dc0c890f3118221bc48b87310b2212044aa8e910e6619a24aac7150e1e454a48bc39d080e040c523486f8b6621bc31b88c10b660dbc855873091831c4c38785a710cb1bc4343485b8b660dc2398c39d1d46322c69a466986de0e743988c8b19e20154016925a8c6f19a431b90b903223842344c033266119a631b86890cd11cce2ce836f073a1c543898641116e0f8474147318b3a1c5438786291a591a262038405217234541ce8c8b1c3919a631b819121e60e7452390b90cd20644879839d0e1e29441b78a390d1219ac52784bf098229249868a4a8d1318dc1ce8ea71c4519a61ce819121e622e41b78a3907121c5438983e30b3a19062df857e8c6f0644879839d1afa153c6b88a471b020e743878a510d12363c33586ff149d153e1ce8405080e36246458d048a6f33c40df8df88323216c0c88e1487bb18dc460866914b906460c883dd0a9e219442d8e7506de16142d9921b0bae21248ec8e0912ba335a0c8c8650a9e216c0c8844d06de1c1438787110a9a255471386e51876312462385850b660d6c27e851b0a6e20bc4188885219e1ccc39882c3064e1c7c2fc88391086215c320843f0f96195c48b876090cb39d442d8e188dbf17242bf454f83221b7c7468e890b4e1b742a746df90b6388c2d3885b03221c4c3878e270dbe1a1a42dc0b910b51d5e37f87568d971c4c38885c9052a1b2a42dc1911d1a1b9c1c4871309da1c44273885a8ce7161c32a86d70ba62114883886521ca0dcc1b68673143e33c24aec0551e5506464a6819081731bfc05c494d8e1e1c441ab85530eb106460c887150e223f84710463f808e49d20c8c63f0d260e240c8856b0b6e0dbc27384ed129a38cc258858712ba25842e988451086441c8be877f1b5201ac14991431b021e1499d8e8892c31b5436b854f1d11257670a894d9cea153405c86ff06de0e74387894d243629bc5338a41097e29949868a5c929b00f41ee90028c7f39d473f894d017106466c68191073a1c4c38a857f002a137473a896112ba18fa4b0c9550dfe257a4aec3dd010918fe90d88c2832339d46c689550b4616042db836f03223a442e9884322fa3f7c06f8d5a832339d46c685a712aa16042db835b06de0e742fc81911c6e390c2e98655108a210c41f917d122e23043bf83dd1b3e155c90d41919cea36344aa8693089a0e241b7839d09ce1c3c38884ed0c7e12ec2a680b90dfe12fc6228c43148230bc61c872d0a0614dc41890cf06022dbc0c891d72435255636a80b98e1e1c4405c463f8b4e16046c68e7506de0e7438787110c7e15343a9894d8dfe386231fc5f90b6e0d6c38785d3108645f442b877f1fbe25343b086551b6a358c03289550d3e18fc10481b092ab30d44cd83dd19f125362db85d3108a441c002894d12ba245c4b0837309824c344aa4d8d8b6e1a4c73a838906b60dbc1ce84e709da39fc71984b10b0e36342d185a71d063a242fc86550dae174c4228843107e45f44ae877f0e06155c6d44d8d8b0e0dbc1ce871509e21c4c27384df0e1e1c44276857f1b1a3a0c645862908460ff4019918112ca253c8838697235936362fc889712ca253c34b869f1b1939d6226859d1e0e0f6c23084651cea177c3718e8d23221bbc74451918e221c543238e871c661c4c2bf87050e1e258c4b289431996249449985030e5a11ec29b83f11fb939d6783871108ca1ee638787528df339d43f5454f8e261c3c34343df8bbe15fa1b7c3a507be1ee41b786f910564ca48c8854f24a14cae38a870f0c51494692883af075638ba928cce3074e336a8c8c7b9074a1be441583df06de4ca466f8e2b076a153c72546f986de1ee41ef83a51f324ca4879854f8a9e1c3c38886f8a1e70e7427884df085a322c21546f98df61d4a1b7c36f0f720f7c98b8ced1ca60ebc99586f91cd5405e9978cdf0752336a1b7c3df0f72)) (q (ReplayFast.packedGroup 6 0x182c1b1844d21e60dbc1ce82ed05c61c3c17484ed06a621345908cc1149a31b406e8043243601a493e921706fe4cec07c8cfd19f2098c339867116f502c6029844d21e60dbc1ce80b10b0602e406c8405109a308c1e680dd01aa349206ec63505da0b8c0c840d98c6a0bb417180d901aa064206cc60b05da0b6c1018d19081207c455f40b986de014c22690f31bce101461183cd1be502c60298e37080a014c22690f306de308c1e68e7e80a7014c004839d0162394c2ce80dd0b7e0442058c55500a6386406c80b080a702c4004805301ba02e472740dd80123832029c0b100a60f148f2405380a61c5438880dd1d0d014e05880531bc603640048dea80a702c40718053007a018c1e4861480a702c407180531c1203661ce84e709da172c882806f24fa0a548959115078a12d2029c0b101c616bc029858306de0e7442681a701b233047fe8cf90742441c42285d30daa1b5c3658cfc87430dbc1ce8785199218fc67483c50cd903661b78583109a18d4305839d037e1fd4422910701b20dbc1ce82ed05b6080c3c48d350f0a34141c8c263243d069e058805306de160c42681a71a290d4e104880e834f02c40718635073a036617682e301b20646110880e81c7014c2c1800906de38ac4268d1d01c61fd442291071c1a0dbc1ce8ffd1cbe1e1485c8d7881c70024029836f0b0638ac4268d1d037e038c66f405380120dbc1ce81911c56395c2d181a71ca6014c66f803d03320924706920d22c2098c7318e5f1a3e35e2029c1a71ca637ac1b787150e2206fc02987f51fc2396a029c587073a322c68e803306de2114424910723b20dcc03b80531b46040c7f78d78834f168c99584611e0d06462aa819102e63a420c8c7150e2203740c8855d0b4647941e48536832306440b98e3a83230dbc0c881732635064642291070b0e0dbc1ce8a41078a0f2474185a312aa069c1fe802d230102c60048e4b016239bc0b9c5a30ab902c670880091c96155473581911cee017405881e71c5e161c1b7839d0e0a4414037927d04f60a546d38e7b0caa16c40b98e731de637bc6a880570ba6210c424886923b21a9424583a11cce0f34671802d249505ce2d886550b0e0d642fc88390d222114421872f0e5a213c883883f10d247fc30b8173000a05d435283ff08161c641a9837283231c4c38785a70d1e3842058c0091c96155473590f306de02c4690835b1cde064436f8e7683230644708435b8e2a1c3c8fd419180ba38bc2c38689220e211420781910dce39ec2d885d283232b040f88dee8163002472585551cd638bc1b7839d00861a2c0cb82490b4e39dc02e8e1104c635f42c38785196e441c2af91ac80bb1b5c73d8e11242a399a004c36f073a0644058805d072216d473585b30b0e19a473b861900120d6c690868b1c22098c6be9339220e21146f781bf19c6174c906919286b7064487980b100ba0e442da8e6b0cd239dc30c80091cde16cc1ad836f073a183c90f82631c21183e2c38689220e211489c840f1cee1c3c6be84811572247c62e860f0ad2199c2e9461986de0e7464585a31bde06fc6718e11007a483431f8cc51cf618dc6be400983ce01740c883910b6a39ac2c3836f1cde1bdc73985f90012348420786190d1100261c881911cde16d473586f71ce617e4058805d0cd239dc2c385b306b60dbc0218def037e338c708920d1cf6195436b8839108a210c883883f22fa1e140048897072e1dfc7ef8d7d0916369c3918d508def0e440c880b100ba16d473586691cee161c2d9836f073a37bc0df8ce31c2248342e28e7b0aae1b5c6d385d3231a1dfa334c6691bdd1b7e1ce87891c2119a60df8ce322c238422dac19121e61674995859d0e2a1c4c320839d002a40041c881911cde19a473985f90b6a01742c6835b06de0bb416d870f040638447b386fd1ffa35f473b84810f0a251c44a86f9128919a638a85b90e22191a1c8c3910a9f1c543888fe087bf171432843918722064402e90f30e2a1c4c4aa8e9f080a0f7c74a859d124a19021efc05d0722064487989551d3e10141c4836f073a17346278c2308720f9c6af803d07be15ac0cb82ed05b6035410143df8b9a06441c4836f21e6308c1f3839d09ce13b47108557241a12ec6d98ead092231821c8c19121e610dc627819121e601741c483df086e0dbc1c88955184e0f9c2038d2d0a9e15ac1ce82ed05c601840d880d50441153e02e8407032243cc4aa8d2d073a387431f8ffd0a9e3a8c2408c728c6f092468f43df886e0f7a1c8c405189d01760c890f30e2a1c3c02e8e370b3a0e443148e3a8723064471783911c7e10dc31b439187220e74779463780ba38dc1efc59d0b7e1c5438989330afd0e4602e8e37032238bc1b78d4908720f7c3fc83911bcd0f7e02c87150e220e547ef85ad0c8e38fa1c8c7150e2221643b28e3f0b72191a02ec1911c5e02c41b785b300ba352431e87fd1092379c1b7839d037e382466d916100c2485c9898e470f92174a02ec3910b6602c41b7839d1bce06fc7048cdb00ba458490b93131c8e1f242e9884322fa45fc3bf848b1b3e0a4c3f64391832238bc1ce8437087238fc7798d48816306441b7839d0c6e38bc0588d751d4e0f7c71b85b326260e4468c85d7108645f431e80d71a9118f602c843922650e4604b8637016235d40238cc504c63822058c1910c6e) (q (ReplayFast.packedGroup 6 0x183c344893d12761a940b688fc8d4b1ea4927816b11451a2630b85550c1e0c1c2858dd712a219b62358e13020618663cf881b0905183e25e866c8aab185c285861907fa11442fc88310c1e12fc2aa8dd71259186630b850b0c3220c4352860f097e1a2230cc44d06c21e741428097219e18644e446918ac61134348840b127a142c3528831219e27241b0879d050a025c369c60b085e2482352c53b0a3224b2205c44d08162482348c5630946185c285857b0aee15c42be855d106219cc34484bf0c1e332a347c0e107cd1a26339850b1bae256c29d85191269183e307853a8ce7185c22684c10816375c493466d92b6375c49e4669810617ba30bc617089a0d841b183e50c8219a4205c50d081519a6010801502161c5c2bd857106c218a449289430ac6040c7c880e108123be2320c57b0aee15c42be8cca8c6f15142a590d88c2f11341b086170ba220c43ce90cf0bf20a144e480970c33182c21785591241185e28a836706c6183c258844d06c20f8c1f285770ae2020c30ac6e30bdd183e28c8517125d17e618385d38f3a433c28382848ba3142c29d4581926611444924555924e114449a44a38aaa24542518555122a142c2c08831121e16d628c853a8b03113418383610f3a433c14289c9012e141c305842f1211158e20384051a71157e87589c88abb1e748678df709021f9a2aac911060e05b40b588f911360c6c70f85588a6f199407d80d089731c4429690d889470c1c29f841f90621e74709891088170d941b092fb085a182c04b8d3886eb12041ba43ff807230921eed04b09223eaa1e8c0e701c23c8c12b81ed20790f261dc8587005a46048ce835a87430a34933439d8bfa180411043918ad615cc316436f8dc617b21b6c06124650d6e02883b900ed0d4e02a802b155d0bbe88c833322dd0aae8178ebc809b101c026423184022aca117c1bb2045069e057870a832316240dd884a82e732a453385d11871038e01b83728173012c00284432611001607180b9000a399a088c6b5096100161ce80050e164a1420f82ed05b60aaa071c00501c60f447cc40e3816e02e470840dd860e43844e440b981720e7400285a906c21c5438984b9231e468c06e80e314b1037600285a90172463c38a83610e26468c74380050b5202e425c80dd086e10f498f40e39d0e10dc72740dd800a16a405c918f0e2a0d8438991a31d0e00142d480b90972463c98e85c909ce13b4258839d18f637cc3888c8520ea03740d58bbf0d423a3206eca431652089c1058bfb054a351205cc005017203744568005263a16fc72940dd81c60e7400285a901ba18fc83a82650172113498e85ad0e16079c1b087150e26044472f8d790b0a37ac0df82ef108e468c3e28e5b045a29dc09f82091a9a368c14992de822322b400240e3800a02e42d4855d19bd037605c8b75000902e61c4844d000a4c742df80b907d63e6205cc005263a1c541b087130b52468c2df80b7243638841ce843714b102de2a88756816314d43a940538e1602bc41540099c62353a002c009073a441403785cb0aaa00140388053089a0b8c17480b123ca44541f684a3094236b4151813f21723612058c0090aba169c2c0839d101e082488280b10aaa00140388053089a43cc1b7870f0e2202e420291f3220e211406e8e01016e486c14a8e050b621b5c2e940b7947202dc1f68e05242a378a06ed1f30fde1f14202802d037e08c45298a51257a21ca05cce0900a600146f381bf016200242ae8581073a203c104910506de49f414a8e470f9216c480d925303ce0e42058c0b10e261c54004836301ba3a7c2e1857f0b4e3a8c0028e3b005a1554748836f073a203c7798209017237e46ad805100ee1e048ec87c5109208c405b8e830682043c91a8e1c81bb02c471d80090aaa3a442c3835906de0e7438787110b5e15742d38ea301720dc45388a6f108a0f7452c40b9817200240b98df8817300242aa800500a6113487981bf12aa3a42004c00500e2014c22690f300120dbc1ce8e2b0172394c1f380dd1cae322c68e8deb080e06fc51c40dd801238ac05c8e5300a61134002807107ce43cc1b7839d080a28e40df8dea817300140048e2b005a014c22690f306de16740588e570b1a10148c087ef10a202e40f391ff01ba396a05cc59d073a1c543899001002a1902002c053089a43cc00482ed05b600142ce85551c56337c37080b11cae080c20280dd1cb6313c06a80b881bb1c5438985b9124a15fa058c053089a43cc4aa4005801200140588cde817310f46a640b180120e741b78e2b1ca602c472b8deb017203660708d1c8173161c426822f1cb63bcc6a640b1801238ac2c38053089a43cc1b7839d19160d6c68e81e70066101c80487ef220e1e2c422846d1a9a3bcc72d85af0ba6383499d920d0f7d001600280b102e633c2058c0b102e63a0a058c063007a0e740584005800a00f41ce80b900c6172c88a8e15073a139c276927d0fed02e603180b1879a0212002c0b106c6014c22690f306de0e7438a871319da33d466d85830b860d64202857f0b4e33e405c80d91df62114421910710d23de41b6800519d21b4c2b185c3220a01bc13d9115091612843528cfc81b333b42d88cfd00de485c90d8a39149e1b941f640b98dae33f4674921519ad02c60588cd300a602c466d840506b233b42d785830c6a) (ReplayFast.packedGroup 6 0x7440cc415187d21d2c0a8447f85fe44ea0a8c1510aee15c41b183610bda17bc232808307c911ee46890d8881715c42bb866887d301cc205896282a30d8c1b083dd02a20fa221fc01b15910f760398918877714ac2584375924a184c46e436f87ba40e20bec52b0965022e017890480e70d840be837506de01cc04581d320a20e9c82e438b888a24ca0bec36306c241e41b7807306ea42441d9817c86eb039c039436f80e60e941b5c01b002a0212119c1ed1e51022e045907f0752427a045c3ad074e4222039c2330ae20d841b1807323fa15dc1d2808a846701cc1b1836120b20eac828408b8dfa17b2040c03710f501ce1d2857706c60d84039920324e23b9a039c3631dba08cc039838b125901ce776808109020e942b8857706c20d8c9018ee70bda08cc76e838b0116113403986e31dde1244247893122ca38e44194233929e15dc1b1808b089a3bb476e8ce7010201cc2bd8367046612c428a852f0c8e3bac4ac894308f611fc499843f1fba4592119c36106c6480c77383a50ae215dc1b7408186c23b52039c36106c64ca4040808b06ca0d9c039408b86c60d840458ed51dba0e9c771408b86c60d8404583af076a41e2045c36306c241fc1d5909081030d8c1b087b719c901d68ac8144805f022c017855106c60d8403a86370aa6020203ac36306c2154c6cd40738a92150c27a402f80ea022c1d285770ae20d8c119802f076a158c1d383b306d60dd40398ede86eb070c1d383b307760dd41b1868920750eee1b186891ff10dd606d80e107660e9c0db8363006e16541ba81d31ebe3c8404481ed11ce457a1bac3630d12416a1b5c233011600bc1d983a7076a01d41b18edd02fb425c0e99058805f08cc03a83bb01160d8c017817d21220eac1d48ee30396427a0bec3bb01160d8c1b0817d01c20d347728097050a1e9444183070df6256c949893c869b0edc6f4417d8776022c010801b002a0d8400f893d06d6248c217860b0ab900be0db808b06c60d8429f88310f3a433c2608df7050a1f9c4e4802f012e1644305842f06ea1fcc3b7817d04ae4324474818311a607c481b8ec10752074481f423387760d842f9836320ee41fc04583a50ae208cc04b80e101ae0a147698f570f3a0ec441890810a7e1bec7a28d61210908ce2f9857b0aee15c42be82330f3a185a119cdf706c20eec2f9834d2106022c81885550fce162c78d81f1085e0d8c83b8075060e142c709860701fa19cc4998925071608ca339c57b0aee15c42be88db1ada23aa2aac57b0aee15c42be88810fba15521a6c3070c162724440834d0fba14fc709893c8be7022c183836306c217cc348907b07723b4407086730c162724440834d1c26250a339c36306c23c641dd808b20fa10bc204867312391a462f9836306c2022c34890788be7022c1d683af004200541b085f31dae036c7ad8439125a042c0818f8e8be7022c03a85f30d231bec1d284ca8d1315c41d2857700e519ce010801b002a007c2278453124517ce1d683af06c23b5484481d320a101d604583a50036005404283bb011601d41d285770ae20d8c1b085f31dc63b4c76d83a90ce517ce1d285770ae20d8c34483a707663b742f98ede8d130e942bb857106c60d8476a8ed1075a17cc76b40758776022c1d285770ae20d8c1b0869100ea20c429f83b5075e0ee483c85f320f501d604583610f3a433c34482851392025c305842f00ea22e2348c08b00ea22fa344c08b074a15dc2b8836306c217e42609077076241fc339cee50be71bec2f94657861a060c6bd90da8abf157c6fb464184760c349664471a4aa1aa21ddc641128508ce28c853f10761de441a8801105e1c1c1f888150f96195c23887c110c619dc1dd8233230608b2320c44d0c8219b625f853e8c2f20c42aac53f1995022e045864108171544205854b266a15542a98e648abb370c4e445558a8a4362251c309084308ec15285608117102c29f808b0842128c1b088310f3a433c14289c9012e182c219c461085d022e0458433106213063ce90cf050a103c4e44433881614fa210c40b0a7e022c418855d1241028605a88288117250c21980a10816128c2858421011614f425fd257106110ce205850b0a2a108429e88310f3a15644a1442188161554320408b86c60d9c28b85190a3624bc49c84bf011502862058555060e142c32080a1050a1e743d28831110614f428c8935252624b2050c0970842102c2aa86410e2e15c42be8361014210cc30b8687098224b230bc40b0aaa19042108097014210cc1b083070a16146429e8831219e272494986d28867142c1b08927126a10bc28c860b0a7a44044e440a192be102c2aa86410a7e102c2aa80a10a1620c486787e9219e272430587170eba237447783572489108620585550c82128c28587170842185c04b84610eba10cc05088dd12660c2c28c90e70a7a238c41790cb1f9a05a4452443388161c5c28984328c2f102c2aa8641050a183e3ce88310a7d1086205850b0e2e15ec2b8860b139218a43a9888108421c443ee853d0a2a147428c90d902962282219c36506c210cc493860f232a2202307c307252624822aac55306c238bc7168636898319ac843440b89460c1c28586170d221554260860f0cda19cc205466d8a160c1c30b855509821a2449e44c1897e13044a5866d1279183e2fc85550c2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48fa005c151005e00543fe875d12b200bc3fe80150dee250c0b787050e4a007c29f88330f320d9420f800b01be08ac08a91ec801725643fe853f10661dcc0058a050d260d843ab83e90fd10d861b1836101b60f9c2e686db12bd0d9600a8900803f113400f402f82a20054017890082c70ce4939402f92b213fc4b2894305f21dbc23e402185f2444a00fc5810d2214441b287050041005600f801512ca1d0c3fb401f82da13fc4ac401582d22294194816d12b214740178015001614f441790cb110a058c05a91b3003e238a017c01502da25642c086910fed007e6a7893280370cac2a3401582da256400d894309fe0054017874311bd00560b68959002a1134017801f0e8624da00fc3030a321e2200dc16d002a0d9c230801b1222150c3a686f6803705b44ac84ff002a113400f853910621e7400d8e1286cf05a41b5816d12b20054226802f0e9a0d9a1b5c16d12b20054226853f105e20c486588850f3a13dc28d847b06d61d8419485dd02c21a4c08a84b90a8f0a9492e447b82da2564195836a88a70ca41cf440b86ae409a1c5c35703a90dae4b2895f24ee23d200ac8dd002a0dac1b2437589fe4cb21b5c16d12b2025c0b4873109fe0c0c978815886cb0d941b0842d08f610ba15bc3031c25007e28d8546802b05b44ac801508a600542bb857106d617c41b580150aee15c400f82b70bd9007e00f855b20c10dae2bd85710c5a007c00a836306c2425484190a90752246200fc36b003e005448c87c502da25644928549262a070c12b436b803e005448c836b0f89007e00a85770ae20dd43a685ec802b15c41b1801506c21cec00f83e70716095c04181968717102c39d800b07164c54821438b88160d8c1b0801f07ce1cec46e81f303de3c3c81b80d507163d42205c57b0ae218b439d835720c1007e2bd85710c5a1cec00f840b0eca0dd437e90608ecb007c3a6840b86c20d8c20583e487c307cc0f69040803f0f8439d816d12b2007c0b48357016a14fc417883121961e7440087430eca13da400c57b0ae218b41ba90608fd3002c1b0907f214240f48518f230b1a21323b2ca090ec3227435488988e7705b42c08958803f005400f80b301d11cce06b82208e47001412b81ef1bdd044e17681128cd30eb41dc8ed08c1f00140fe457d863a49820a8c55102a11556066812e88a7114c48e8455121d114e2288453121115261b1836108aa40fc81883a9206d151e28c893889ef24ac35488e0897313fc30387608893146c329443f864621521eec60f25290d9e399892912d2237c28d883880e7161c01b81bb22d9002e1b283611c06002c22683dd12b201cc3fb851123c21c1421686270043025c398802080e70f744ac85810015008627f853b10621e740ac801b86062372005c43f06ce008470180730e76002c2a389590ffa1d74288853f10621e7400d84490d521554860444991ae040c860401b919a1aa447d400b8e22006c00a801f0e0a4364468844901660dd4005874112b224043f488a48893006c1b28361089110fe010857b0ae218ac3058e0309722564001843e8973380c010847b0e0a0d9c7cf447b8af615c4400862c86cf380c38880210e761d243a183670af615c4315851306ea11ea1b3c1691c061d244ac874309fe00842bd85710c561cec39c874700e60d8c1b08367098a132c29f8723097611844188115085e1e74681809705860562224cac908550dd61ba8962887f143c25c40219c060f744ac86350af615dc3258933004214640ed84ff0e2200bc29c8963105e20c4348831110121e7449283f1089202d421f809702b20be43a18900887f15dc2b8801b002a00c407481fd03863cfa010c1db06761c442bb85710042006c00a857d087e00bc072896306220bc40fe8f3f033a436c12343dd8aa201ca089c00503fd022e80b931680e715ec2bb86470cd205444ac807307ba1c1404587230a3a13fc08943dd82a22564039866909ee24043b28519022705442a4895880e70f74039811308c22462089c15112b20f7427f80e501ce006c564857b0aee192c388844d08ce044c41a8933124a237428c8839a5de1aa241ac01b002a0c440ed8f4303f920ae18181f102b119a641583dd00e600bc3348461123520ae0a883dd1c0619a4289871100361cec56490d88cd31d0c70143dd8aee15c41b183611c061ff41ee83e50cd20f8a400c5110c551ff639f87f7805e258a3f9c2f91b051fbe17a8d828e5f13fc39747ed8f3a4a523f4c4ff05f245aa3e2c36306c21f1477283a90f930ec476947c586c60d8483b834d21251f0670981030f2d1efe08e8d028def0e9437b47b78a760bec95d478b88a214f2382c14b0e09152629d88310f3a152486047898a721dbe4058e12883f13dc3b7890f0a320be420f853a8edf14d437b4765805e24da117c22f20bd1d8647486a911951d5e693822a8e6713f427d89288e63146428e88a08e5f14e4396c80b25291c8e01788a88e333f047d58fbb1e6e1a9c77e47058e2238a237cd0bb2572121237bc4cb00e51b86349925c8ce70c2433946df8d021b4e18782728d4b08ec19b8e448d230d941b08627015e43f2344d0df02ad19ce11d82a504e518de17d8d828c2f0be48c145f3856a060c13a4555820624822a4c02f0206251a2a1c02f128d13060e381b2891f0c741c943e986c60d8407083e483a3) (ReplayFast.packedGroup 6 0x242c68686a701b634fa02dc5890f42347402d8d0881c7162402dc05b10a5036602e83de80570f7c01540739bf237bc2048d10805712948f2802b036e036c2158de300e63882045c845226e3562039c0050116211403991371b8a356406c408b800a477c6de4073800a2114421913722fa3f7c69f8d5901c23402015c0610362475c931803901ce0bb416d800503fa13c426f870f085a126c01b8230804f02dc91680b70aa2001417482db000202dc37882710dca022c02e804d23ca173438a82ed09ce1c3c276854f01c2036c0fe80e7004e00ac039835302d2160c07180368b0729cc54280bd12f9153e38787110eb10f7e38a871107bd022e000804d016e47942e680052436075480c808b0a9a153c00282e905b61bc413886e509ce13b4511807306a5153e93d80b681df140c94c405d8a9e0172039d149098603bc25d405d8b06001416d8001009a47942e682ed05c6088406d921b01be035c80c81fd1402378c02e80728b07000402685cd000a0bb417181d5264e002c3898715034215fc38890ec8ac700fc1c0442b8b6216bc75644238e360a8c0d643c799ae00140dc8dbc86e31bbc8344353800a36f4711824d1ae105fe2cb862a806f001401b8db91a2207cc6fc404d809a02dc37d922c821f16fc0e58db0816f000470a404d9c3200064a68000806b00146dc4001800202dc6f94027a6463d1a000c027000200fc9628027000200fc27884df01c210c41c0402b9aae35441d68d4c8003009c01a8765000a4794026817f0002095c6e8810f199d00063888353203206ec2c48ab506e22114421913722fa2094000802b19c6337c4299133119e33d21b8c1bb06e2392c2d991de86e306ec0c885db23be1b5434a86cb1cc50d4e7358e9119da394c2c781b9075e0d4a0bfc0350e2a1c3c0714073800a01ca026c0350e2a1c3c02680e38b4218aa039c2571ba2333c6e28d0d1bb206fc1e3405d83da34a4660878f1a390136002804d00ba01cc6ea8e910f1e395a039c05d006e011400281ef1ba237140df858300aa214c7828705087234fc38a87110b8a087c328405d800a333c0f78cf0809b1c8c7374037800a00dc39d8dd4806f07bc0f68d2c806b001417682db03fa401c08940278eca1dbc01a80050e2a1c3c01382571c5e00dc2ca81bb0a9e39cc2d7804d00ba1fd4039884507fa44dc318817f0b3e39dc61886f70b1a399a02ec00504ae06ec2a78e730b5e38bc9919325076e1bfc671806300ba35643c4405d800a095c2ca87130e1e44dc42285d500ba1a5c73b404d800a095c0dd8e2f006e0bb416d81e703fa209489b88450fea0edc2158ce2804f00d41b885630a9e0ecc00280271bb206ec07085aa804f009c0028760804f16bc1d987150e1e06ec026807323be0ff44229137004e079c318859f01c2161c01b913702fe441c07184f109ce137c38784ed1a6a1bdc337858d0845158e01a800505da13c416d84df0e1e158c21681fd0c5d16ae0028dd9009a34c22b1c03506e20ecc38a87110ac616ac7f08cf48b57001466781bb006e161c38a870f0b5e1fd4039884507fa441c89b80e3004e05fc0f386310b3e33e437b866f19d2163637f8c468ac70dc40df858d01ae0ecc3878c43000a34fc2b183c88b1b0ecc38a87110f1e3f848f28c271cb610f406b8d4c86e300146e0837103da34642c680e119b51636002858d1b810dc60028dc106e2336c2c6c78f0ead0dc617682db000a0dc40fe842b801600e417484ed038e0db403091d701f24b2a1b8c0051b8206ec0878cdb06e2071c500410f87722aca01ac765006a38dc0878371816e4c92087c0051b8238ec0f782ed05b607fc559403589be13c42158765000a043c2c680350b5616b43db87c504ae39dc391803703760dc44129323226e017472c47c58f6e10141d98c228f6f001417682db03fe374473581ef080a2afa2d6c00b0e2a1c4c2d640358eca043c26f84f10856001417682db03fe1bcc3db80350b621f143f48405155607bc3658dde8fd31b2c73d47c587664c8c99292151cf51ede3b2876f816e39fa01ac4df09e210ac00282ed05b607fc01a83b326460edc12b8ce30376018c3b7840f0f13348401c81c701091dbe39181c7140500d62c6800506e2095c2028aab03e2343401a81bf01c2333a01ac0050e1e45b401a929b1ad50dc62c6803703de4c62087c0050e1e39bc6ea8e91006e16540dd83b30ede1bcc0878371108a44dc0bf82490c65043e2d886cb021d1dbe0058e91000a1c5438985ab1d461dbc2d6c5ad0afd1dbe0028dd50b2a00dc3878371108a3a0c88391370dee1bfc071817f0cde311a3b2c6fd039217d23b0c0b71b991d5e8f28e2a8e7707c4686473192da291450a841f14751c160028dd903de3a7a37bc037220e44dc071867102fd1a5e2cf86868d23040c0aa462d8016080c0ff808d22511606005833304764354691814f05b23fa40d480228af70cc4750457785ca0b5c137457180961c2c8098f3c8ab7002c05391d08a933b1c76683ad1d91151e00585a3098d150e0058123006113de00991c8897312e427b8f23080a3c7227bc409081e41fa25cd0a11e52101c845447b819a05ba20fcd4f218e3f321f4c6f10fb50dae34b92d086cf13fc1b2c47d22ce00821b1cf2f10610d860668339222d054627e87b6805f4aec29d401f85f21dba00ac3270c76)) (q (ReplayFast.packedGroup 6 0x8ec6cc4489861246a2243c487099e122245dc5c7005522e60678166916f0a4c14a92ea8da708ec36948ad86ba0d7c3b448819c3e054a180c61b00b503be18080ef1102134c3ee85ac9153143c39443e19e4a0f82452cab91506448c5614671992a2e3c6498671195d228e33184db09d610c4942454d83861532450c1f7032d2276025885a913714ac88a46b18d62281244cc30d1ee9225e19c8834912b44146e448938a221ca243dc18b0afd21be14e829905e11d7e07580570ebd1d9e02b80890ecd21a612092e090cb01bc352463f838218fa431c5a90c7d216e13291548f0b004c00781388eff1dfc8f587848a9b00f480143db8a9a0f6c8054859829a02dc16c48578a363a9242ad30b2529214628c851714a9213e3ef8020845f08bc12b405d86661c4c38891170e2a43b402e46f78666076c0d4870f06221bdc05b814d21ad1bde188870f0666076c16c914d0ded21367c3813f1d950f861f08f0e9097189c3ed8ea70401211e17a917483ef00140fb46918a0a1a421b5c51b06d5210e0a58d9c869b0ecc1a646a5800a3d0a31ec2a90d4916761d6863c8b13165498142ed85be0bb220cc4190b11009e2ce802682270b6c08942fd8c3e23520fac2fd03e9132617a913485070c8414143df85520f7a211d31d09910956002825485db0bb4211483f8a5e455c3b0873a8487090c331483d85961f7a41cc3110c4e4a7241ac70f22c5209619d82f08e0b0be43824801863a03723fec2f91a0d1fde28492608feb0be498047e985f214240ab45f785f64c82173c2e7059217da38ec4fd0e391f1618b86968f6f39041a345d18a3a17423d3c4f925ad1e8e08d930e8f433dbc77a81f31efd1e3e7f2902903da3c5a382c7ff216d0b9e17383008de3244c7fb458185fe4482173c8830ef24a8a029c7050695010e0a6814f00450106378832d061208240f381db1a460104021814b09de0b9c27482d91fd209bc13982e30306048c2c0901d00c201bc8dc87f11c4a05b405780e500d612ec02987a10f1e292c5168bcf14ae113c34e8d95203636aa3c7c78f09f611444b892d714511e3e4b78a2703f7046c19084ff1a05014e5248a5514c611443d040438f1e02bc378832d03b607ec861818d0f1e348c02182e3093618d402990d502d21e8c3d38451139e31bc7498bb88f4f32145df8e9313b11e8e378878f065a348c02080e101ca02dc03587a19f5e3e1409f8ec883f71e3c19681db06122adc02081fb04ea167c06b854984620882029c78f0082014c2a481fb1aa51526196830900a61d3c3a6878f0de2435486981db156e348c86183851c1e1ca40c6804310be1f6c1c384db09b20b8c8d7816901c2039405b806f00d60f9c25d817309962f3c7df40538f1e0cb437890d3046a435469181db0f42430c1c2818d00860b8c31a849b00a6217c3a886e30df605a405b806f00d612dc6568bcf19aa27a487189ae80a7076c3d090c3031a1e3c378832d1a460c2402980af01c2039405b806f1c0e0f9a029c1db0f42430c3c786f1065a434c1c280530f1e035c0b4832d03b61bc486a90d30f1e1e841c290c3031a348c02182e3093605b473c806100de03943d1854914d625d453447a3987a30fc10a89c48a93414c2a447a18f1e02bc020878f03f609d42cf832d0c52035c1ce478f8de2435419690d303b60c2486d81fd03161e3c2bf80c71cf11e3e18481db065a2adc2a38067236501060ed86f106120cb40208cfb05b20bc2020c6f100820cb4691810a88171e3c2058e9b1f8d1e3e7f88fe3037e3ada378c30902da1e3c174800504e21c4c38786870de238523c7c2e9000a09c438787110d061d4a3c4c8c902c11dc60e18db08edf0c64112918a8ecb1e7470b476183c64a9a3abc2250ee11cee36086bb00b51cc6398816b17aa13fc3ce883117aa16d45df473182d22e9470b8bc88e4707c41a54705a2ce14ea37cc31d256a1e8c010447d89fe11f21a2c2fb068919469728651073d151e0ed85468def076c88b8547a1ce151c0fe468985f21a2401046cb863a1ade17a850b22411ab68658fcc8d2f0be470f8e128d2b141408386f887e704741f9465190361eaa318c293148507de0fb81f905e107462b985750ad607422edc70b239a10ba2eac5fd0b86016a2d6c4f90a7516ae17d9293107a18da2c7c51d0f4d16360228223070e169439445898bfe023c1fd400b80162ab22c1c00b23cd15fe0058cbe8a9f002c8cd44df80163a12263c00b1d15129600589fc819f002c067449b8016359a24cc00b197910ae0058c208847002c67543df801635ba1bfc00b12d50b8e005837e84cf002c13341238016048a118c00b098d05ee005817a83a3002c35b419180161ab2071c00b2541036600592f8816f002c965408b801646aa02ec00b2345016e005857e8047002c011404d809a3d9421c9098809b10dc21e8f5c8057018c24c4027807a0742000c04d0b9a0004002802b03aa017402d8d1b0b8a009c388921b148a28548f28a3b0c76396c6ec878f19e9016e02685cd0002001401581d52436009c02e84e705c61c44174842300ce059c398402b80c2009c02e8001009a02dc8f282e305d200ac21181b701b20384073800500b636e46fe8deb1bde038c6cb405b800a016c72d8dd91a6239cc045819080b7001402d82570f42348202dc00509e2139c26f84ed00b6) (q (ReplayFast.packedGroup 6 0xa040108949155d007e00f85ac955f2abc28d869718f12abe17c92c0804313ec52882810a321e2c418883b0f3a1de455780209573181c57b40218042385c59d4a5194a20a045948319156b14fc45ec83b05f222f2528ca510a320a04559cb2109fe2ab2528c281156613ec28c878b105e2024528883b0ef220c43ce87f31c2e2c1a559c281155f146427d8aad86322a1617c802e85030a045428aab97fe19b45fa4a738a321e2c418879d14e52a16140919f0a3214e453bc8310f3a256a539d2270d52384c54f4a71867a02ac05280d711b529462988d77025e18d45284a638a6a1d72140cbed162e2fec140873f0a3213ec3c5882f110a298a140cb17050229ae29a875a94c72fec6a78c1a85032fec19e84fb0e1e14c40a585190f1620c43ce86530d522d9c551830f05021b14291823b03be24ea140c4fb0a321e2c418879d105e1f445d2831f14c618d45028693180a384c162828094c7146427d878b10661e644178809148202d41158115028a295e0818c0494ab1aa40a28103153d1d5e17b875694a749046a74a51816a2902341cdf10d06016a48bd0cf122d1376185823b091234bc045813109ba4972527c80f240a0a4c25b4925807e0e1a48bd2af122d0666185852f124a35dc36285c51a3606c451d864b0036003c0cc4a4d822a23f251dca3b0c95275e0ed81ab13ae0e82524c37907cd0a2e35f86c70515291e51485ee948314649524a3b83be33fa51cc52f0e7212ea123c013030a091a392c7250c3a4922032c0652239259612a81fc85170a2c4b24a2d94c24bdc5154a29873216ec25b449f89b2127a513c2e501f2022a4a0d2131281288e1f2859b10bd287e2978d76942b077404a49419282192a501c2e503be0a8c500c6bf00b5197e239865e93fb1e0c25949e98306248a4edc20312d218a2434c12910d1197e35f82428c5b022c31641998ada0662276c2f109da197c25a49d78e26187c08949ad807e4a224cdc1db06164ac487d497d9be224b24bac56b221925c627784ec92df0cb40ed830b21f625a41ce862892db060c66e90da92d73e54771813f1f7925a610185a303f9259e488861e8cc344c430f44ed89da198417849659a5e016a4b1c80f0df616fc68d922492c3217437d86e30b7e461c25b495f95fe041c59b495d96ce305c60288e31749256e6028559183112fe25f85ac92af1a044ab86de92b30f8c01f83ea92af3e848b949558a5e1874311849b0e76455a458c4db1161254e0988129015125468e591728b8f171c2dd83ea85fb1ce417e494f863a0c5c4db44d389a616b24a6c0211645252e63c8c7524ee2ef24a4c31d06322cba4a3c10318bd2516288858285fb0bf439d4943894a20fa44bc1db112d24ae0a68e7091c311cc30f467f862219fc47040a9925602a4011494183be080a412c71103b6209249ec51d1ef924ee39e88350b8a076c325493989360b8a49bc1310252008a45fc2270695091e12385750365189615488be8c3f189430f805a925724ac01144dd8d8e1afc26e49359a8212ca499c6810fb524c628c8c86890b19ac24246dd8dba1b9c1394259800a09623e4cee5069a1f2483b492f825a038c0458094925b177c2f2805a91730ce445c410588e612d2077c10501dd24ae045890c925311cc3314927803a11d49244925a57e097c2bd49238aee4aac13a49218306436c100872119b9247e34b8ad2923b188c30e805a923715bc7f5491586f210ba487c319121d1dae28e89148ad31dac2b449198a322fda48bc79d2189245628c89d692270c7418b8bd292231c4c8a64903863a0c6c4f6475f8636240a1acc3590ebd1d9e1ac8766801b0d64006456986b215a23b5c3590ed5243e18b8b08921721b41538cf29213348c86a8138920b4a545c44903862e26b2480c23b0ac122b615288ac91ff181c5ab48fb854a0b2c41748f9a49a006a47bc8851ae522ae187860b0e4222aa467c29901eb03d446748f1863a0bdc6a7822513b5237e94991010b59233e035813891870acc02048ad861208ec2b0889e90f3142c3cd887910562722455c27702ee3f9a453c2d31a85227e3d488890bba3ddc283c693022a006a1d1c37925e50d762e383a286b325041ac835d11fd0d7e3cd882f10f20a14283853c86bb237c27f835f06ba22ac45387071ff614644568169113d22ae3a188ad11f205a445548a7915a05a445348ad91be13fc28e88fb115a233c29d8707059a20bc4188d0321961e7408a88c312060474303917112a623c447b88fd8d8a006a45dc8bb096522b647d88df0a3a23e427f89670e0e22b4418886a91870d040ad88c302dd23ee46f84ff11f60b1c46748fb91be13fc28e853b10621e740ad88f9118605bc3a18e13129123e646f851b09fe0d7c1ae87091ff523d635c801a874744541d1806904551ad635a86ab00b523be152804091d70cdc35e873c91d30c6c93048e788e63342471c2371d552386311872891bf230c4ab48dd819a08aa46dc53101c6059a46bc1df03ba492246ad1670c6d234e31390e691a30cf43628d92919f0d7c1ae851d1ff5031606480c50045233633287da91970aa436948c3918605b447f48c9a5ba10f450448c79bba17b2462c5090b0119de90e867691870d644a048c185f2451c30347658eca21c234ac66f0d290d661ac835f0c33141408186191c2d1d963b287e0917f) (ReplayFast.packedGroup 6 0x4bdc4d84a8d8a3613ec50d8bbd0a75286e47786531341283628e81d7004213ec57b8a0d14362cb496b853b10621e743a18bfe9437147427d8a1b0e8614ec418879d0d522bc250dc51d09f62cac29d88310f3a1aa45798a8d0e22287c47e830904760a940358219184e21ba506c51d00420cb427d830b03b62ca45b8870f0a761d0c4b180411a46283430586230006286c55b80b7019615225b8c02116522cb627d92d717b12cae28e86529653076c185832d09f623bc59487430dee032c42c8835046a090405b81fd02ee1f3c5cc4b298a3a13ec590c53b10621e743038b9695ef147419684fb15ee20bc41890cb110a44b43ce91711eee17740ed86070d5204543498a8b00362a5a57bc51d10152666417853a901713ec29d41d79016008423881d7130a075c3a3827d061642cc41881d70f1627620ebc30708e21d1c196851d13322bc41af912d03ae0b9454b89d5855a350a1afc30709f60d7a4ccc51d0e8e0c2c859821510621e2c6424963905e20c4865879d22e2181c5ae480b8042258c405893d88e226142e8d0cd08e213ec2e892d710622a2c2518a9690170c2c405893c92c7253427d830b0eee1504405853c929b11c4576493d89f614ec2e8851913b1202e85988308cdb24ac01146398202045490445d38f3a0ada076c5ad00af202c15b402180ae2c842e98057004203b427e8c6d0e8631ba076c5d300ae008407685398e8e31ba076c02100ae174c31c832501da2bdc29c40ed864a2bdc6288c550ba24b5c68188311762045486786c501d9174e02b8b2100ae00842e9863982d2273a2e9c057083e313a29ccc550e86314a076c01b25c62dca02bc0ed00ae258c01085d308a22cbc596874702d214e459540ed80ae114401080ed0e8e32142e9c05708a2258c2e98c8281db015c4b180210c72114427d854119063214076816913b103b68ed85d125ae04544188bbf219e1b1497180ec8c731cac02b8b29004114e622885390c0b375c4ea453989f6147429c45d38a3613ec29cc5d30a7509f628c851b13bd068e31d89d880af015c4b1802102d227d433689e081630f744d040578162015c27d851d0a7a20c441790cb034645c458641a380421d1c3ce832b055a068c106d29515f9068e11d81999a862d2a058c057016205d627d8b56816300844b18057016205d43628a1f0042308c302894c82eb1b1400d8c2280af05d4010874712c62dc402b417589f6147429e882f21963f344b1802102ea083418484fb0a3a14f441890cf03464b646188198841b00844b1817509f614e20d1d2d71785066696b8a9282eb02c428e84fb0a7a20bc865832502c204547e68175159a1b1450f833106160d5c15185c5033209044a081a3016d05d641890cf25b2320a076c01b1701027e94a899880af015c15983090a7e20c427d8bdd0612056c29f883109f64b5c5e0891717b1015e27d805725ae2f4a02bc4fb064a24f48ed80570a7e20c4867879d206a48fc106863902ea09f4076809f17b12dc6010832b055a05a43a38b70841b14fc4178709247e08343eb830707ba2e5a618c357122d2f7661892d717b930c627d879d122e4b5c5ff4b55a19e2d3c5a692d925c62a0448b8b0094b320bc86589771f9a29624a6c331054a4974325c5c51a3514e629f882f21963f3419292d70a722d548668bc28c0b0ac4184894d026208ec0d2864b0c0a3dd4613c14f23aa00c2612c07d01d1308e1ee8afc978314fc418879d09f62f0496b86a9152d063e05b891d040608040ef808b031e016a610c3dd13452ffe3548a9a97a70f745ae49fd93fa12c25e7c6a9130d2f0627d851b0a7a2ef6418879d149f1aa44c2496380421d340108a4f12c62ca60b48b28971303646684b2988a213ec0108c81190a2ca44ec84590a360c9c6818bbf206a14ec08a86931062006c3ce860717012dd61ee8b8096e314fc417888521962dc25b7c10316752b4e28c878a92c7293c010896315a60cac1ab853f105e22148658b6f16e32dc46a789d907ba350c11d8b8096e327dc7e68c848417428c81e820b1ec12dbe418879d105e263c5a58b352176350c11d8afc95a713ec29f882f219622145698b6f1f9a353c4fb4b1196224b5c4c94b6f931e2d5e96b8b0c949f1d0c010496382d200824b0c96312c1091e00782469143168c450478b89f61e2a205c357081529065278d8684d31144520425984d20962244c32b0911253e18d894e90cb110c4324b53838e3f6a318c1c70c611ede17c87b68f130c6c3c44b0386320c5c5814b37a5462dc431b8b5296470c6418e831b13252c7607d8e968e630c5c3984aff905e16b462d4af7817a4cb2569c9d915674b5c5df4aaf8a322a122c7c2f91d490086010858f155e2c7418c869718952abe2c785191565294627f8a848fcf1a5c63b46ad8b022e0a010c0210b1e1144594861186321a5c639460d820248222e9c3070ba620c22c7c02117da15a62288bfa8a7314742c78539023620bc3568bc0813f1f9c32a809b850a272404f809b0c1a18442b442e183060ad41704a3b90761de48c14949861a1ffc4a48916932b181c4ca494d8306069451d402180423e7a4a4c183057d251e11e80ab02150a061868916804329441408021128e2c7428c84ff0a7a20ec3bc894c928f0c6427f8aaf09fe146429e882f106222143ce8d4f128e4302010c4fb14a2)))) (q (q (ReplayFast.packedGroup 6 0x181c4d1438f91aa13ec28b853b10621e7449c882f2196493c61083610c6a13ec28b853b10761de441890cf0f3a20bc40482f90c0e43041a388f317362e0c07e82cd07e20e362238ffb071e0e34237809a92734a54580492f89f62e2c303879d10622b4c63e48d589f60c6446a88fb8a2e2a1246ac581171522fe45f898e919722fc59e436586ca075a448c78b0b5a31c21b2c4fb06c9208e34088ca822f120c1638116900b1a8441147cb803613dc03591bf1d2d100620084828cf32c248b8898c83af075c33c8c1a83230aa43408d2b1f42064426f925c8cf3008427d816924be14ec418879d0cf21f2c4028815151a2f3a40ac35700812016418879d0c0e258c4d147cb82d213ec6538b11087a27da33cc4fb24be14ec418879d0c0e1aa43e58678814313ec29d882f21961bdc0508a1a8f972e644778af08cf313ec65389f7087a2d2a0ebc4fb004214d428d81d702de303429d882f110a135c5d284fb0a3614ec418879d0d52181c33c80cd0f032d9c551830d0dee42cc60c46798a362c5c33c8bfa83af146c27d816903ae14e429d882f110a135c4d884fb0a3614ec418879d105e221429c86070f3a293c4d0830b11de0a944c789171b9e27d43a689f283af05a43c081690f9605a428d84fb03ae27aa3e5c4fb13d62cf428d853b23b640d441881150d261e7400d89048f8b01ac484435f97a245c4865835f19491e0627d8bd125ae27aa397c72f15f11dc6303899c8cf313ec2288a528ad3135c4c48dcf136515062288bf68a7b01ec074448d891a1f2a04fc451013d14e619487be88cf145c21fc51918f910f619287be86930a9448b415b8fbe21e41a44087862e0c6c4d44029a33e4b5c5cf40218042056c0438029019a04bc398869718b5104617c84ff0a3a0c6c01740878052021c5f642cb8c0e2d7a076cbf3153a2f9c28d80ec84d3146401742478e620d1a0adcf9f010f05a401480870a7200a44e780870a3600840148aff065a432c896917105ca27545dc4087810e00a44e784ff25ae2ee401489cf0a3a008427f853b1062194c5bd88ef0f3a13fc0ad8743158a0adc62f415b91de0a94184879d0a6a1d4c0ad8a1f11fa4a0410c8131012e00c47ba4087804200a404389cf0a8211641348247176109a627f8268848f146c27f86530a7623ec5b94087804200a4165853f09fe20c412380870f3a25fc15b89ca859731ac29f882f219622147bb85dd022a0b2c22c869300362ee2165c3dd16f509a6194923f087a4cb2123c9d125ee26a20ebc53b059620ba043c51b010e26620add0cf15862b0497189011505021e28d88ef1a7a194c4cb4029805210fc0eb8021019a04bc0b484510e2213ec5df856905f20c5c6c185810cf21f845c08acd0bf224e46414029887e075c27d8021019a04bc01480870e7e056c17c8247062e360c3f287dd0a7a146433c8acc848f2a5c46a8519102a2f620adc0cd045604b408a812f0672076c5388e7921b602fc26487f309f61f943ee853d0a322e0205fcbbf0a321e2c418879d252a2d6a043c02903ae0084066812f010e02fc17b8731255102fe066812f0a7e20c441d879d0ef21fcc448408783ae10fc01080cd045604b409381150a6205a409787110672052c104853503b629c49678e791aba18d40db90db0eba0c4441a81fd21ce25c43b882470c161c94074892f010e119c1f783a516ea056c27d85190f1620bc4188833101220143cc8269088e104402c80bf0f26051c3c0927e80531f140eb802102d210fc27d873f198618d44ae851907e21e2c417883310121f443cc8269088e016453980cd045604b408a8169025e0ce4245853503b629c473c81b7174a04f42db8147028a01c401480e908ce0e947e2495d8e7e2aaa3e2c43f03ae0084066822b022a05a43e2853f106220cc3ce879914aa00840668169025e1c4449c895c8f8b05a4531473588d21f2a0c3c18703a9115628c851b180110fe0eb8021067203340978e49022a10fc22a87310e6a1f1464e82f7261d1cd627d8679152e0be4988445586720334724812d024e04bc27d81db222e02dc73c863521b61ab439a84548d5b17147248127025a2b1a22ac0cd025e076c19c8e49024e04b405b8e7921b60454356443f83ae05a42b481d702d2306c01081d7087e13ec28d853d10621e743548169154510fe19c80cd1c9204b40938169025e076c88b80b71cf218d486d843f089a1154074808317c910fe09784fb087e0f745b44ac7862243bc0c74a958d2e2b1a46ac47117851f1654d87c515b5224670b8a948e6b146c18e92290e6a113422a889101d21de40418b368d5b13ec5ae831709921ab45cd851911aa1e2a5aecbc516ba1464396878a96e3020c0744b5190622b4a21fc51b087e14f43968b50965b0c7433c4b29930a184c4fa42cb86ae0b2a57bd0cb1eee04546a34af3866646a2506c45113b1255606380cb0045075e0eb8f9e92730c4419d81db1a4624e4270800305b2182c05590c30e520b8c0c6867d094924e619d81db12aa404c86180ab031a24e24f1c6a91552385c56d48c393564bdc4f141d7941a075c01088c30e9a27d2461c74711861d3465a48c38e9a147419688c3219644b48b882e513aa2f62461c4fb0f36181c3548b9711862bba546c82f1062432c3ce917117fd28360eb8021141a2a344fa874313ed2a3627d8a8d13e6) (ReplayFast.packedGroup 6 0x146c027802105c2319218ac4d7023e2012170c4bf18ad08360f0802283af0aa4480417586524bdc32983931a062ed42838b76822f0404734409f823e04744d2404f813e013c010811708ae20c43ce8e170d522b5a08bcadd0d521e741af40fd9c2e2e1a05fc311071902c607a822a809f0084027809f017e02c422884fb0a2e14ec41888190f3a20bc1ee80fd022e0e3c59a40fd89f6145c29d88310f3a083441d877910621e7417c86071b060b845ad40b181621c4427d80fd062a075c0ba438f867a052c38883da871b08ec697838e83af052c59e81d721aa1cc218ac31903af2abc63d40fd956a0c6418b831b01fa14fc418879d03ae23fc28c872f05c3033437b40fd8ed6194c4ce40bf813e013c38884fb00420b8428b853b105e20ec8658779249e173c05f80fd061a0c540ed89f50a460be46c18bd8862b13ec28b853b10761de430b8b4881fb13ec28b8b20817f13ec28b853b10620c5469b851709f614ec41d87790c6e20bc865924f087e02fc3598a050c6a13ec28b853b1062433c8bb87070f3a20bc40485f92182481c3038b7501fa100c476838c862b13ec28b853b1062433c38e866510761de431b85d1062a183c30b8b0c8c1f052c44c82a908d2337218ac4fb0a2e14ec41882fb0f3a0c5410645d189f6145c29d8831219e1c74332883b0ef218dc41790cb249e10fc4d888bf131e0aa411d87b314b1173e223809e8a830c649514451863213ec47d43dd86823e7a170c711088e05d40a5833d05c20334115806b12120f741afc83106bd0b8663d85190f1620c441d879d219e1de44658ca509f61c748bb890505c22992223c34114c50b3623487fe82eb10444f540b188a231ea04fc09f004205d405884fb0a2e14ec418879d0d5213ec28b853b106220643ce882f022e2a7a058caa101621aa20bac169009e027c0ba8743009e1d1c16689f5127a2532166c4fb0a2e14ec418879d0d522bbc2e88aec82eb027c0278743009e00843b5889110621e740ba87470d522b842e88ade82eb1aa44c040a1863e09fa04fc09f014205d40278f9f067a052c3888021059a0f6e06687c504550b360278cf31f3d05d60b48815059a13ec28b853b02ea26c408f8021026e20cc3cc8a0d06ae111c4bb81471f623ebc03883db10d9111e0a38fa91f623ebc0df83db1f650b360b482cc86bf2b4c63d42cd809e00843a1835f13d5028601080a109f60b3428b853b10621e74223446f8d3a04f2050c09f014211bc027874302d213ec28b853b10621e7441790cb087e1efc41482c3016a25bc04b815888df00840b4876b09f62244417883121961e7447f91710ee1028604f8021014205d40b4843f89f6145c29d88310f3a10fa0bac4fb087a05d2050c16909f61dac050889086bf14741af40a1905e20c4865879d0cf2075c7e68770813f013c3888535013e08ec05088ef108605ba050c0a10042303427d85170a7620c440c879d105e045c602438f84760a9c1c7446983061c44186852303ba0cdc11d814b1a5e06340c5837f09be2814779822a871f1ecc0d280d88143027c05082a5009e1d0c0b4838f09f6145c29d883110321e74417830d122e045c4f2438f89f6145c29d8831087a0a9418689171691028604f82a5009e00843a18169071e0084418830d122e329204fc09f0042028416684fb0a2e14ec418879d105e432c23480b5019a20a44ca44698f3a079c94a878081631e745a88bf68143027c010846902d2013c28b80a109f6145c29d882f21960c2c0588829016a25bc0d480b710b2090441240b1941a02c2234c46902d21daa234c80b10620f763ce890486cb035c115409f8042027c1ee8364888f4a545b343dd813e13ec28b853b105e20c40b488190f3a0f745b0811788d6384c3488103022d0f7627d85170c910d960b482cd96c615041ee409f86ca13ec28b853b10621e74166809f016110fe30389a0859b13ec28b853b10661e64881843d087e13ec21e85170a761efc16688310f3a0fc47fd846b157110fe0808af486cb0d941c7c76b10150d96417883121961e741b2929513390d9627d836508a2075a1b2c51d09f61cbc7e681d78c0e2dfa04dc1e115e5013e1b281d70042013c04d84fb0a2e14ec418879d0682278a18ac5170629026e571843f0d521e7441885ad191d013e27d804f0136145c29d88310f3a0be47098a85062e2f3218aca3b0a75026e4898446809f13ec1c7846f0a2e14ec417883121961e749278aad009e1c3c11d82f902b2384c04b809b10862cea04dc99305b24352027c4fb0a2e14ec41790cb249e2ab4418879d04760c3417c8159012e013c46a809b04762d3c41a8a1c809f0be427d85170a7620c43ce8159012e20bc865924f155a08ec18688f301362d3c02782a90ac1026e18681db0c1e210a027c30d09f6145c29d8831105e432c9278aad10761de447982f90f3a056404b82d9068e0b3418a90c101fa03ec4198773219e2d3c4728b55169a1c7438f87ff0cce100c0c582551ff6077423484df144e013c04d869b0b9e1b6a479c9fb2166264a46ac23b13f625ec41ac2a70ac111be11d841113da11bc5a08843019a0172237c319088f1a5c647419184760cd40a5883503ba0c346978190871f13ec46a892f0a2e14ec417883121961e749278939088e033437b84fb125e145c29d8831071e11442fc8c86888f)) (q (ReplayFast.packedGroup 6 0xd0c656889f0f3a0d8c39084511d4e4a14633840f0d223242207c40f02063242207cf8b081e3e02228c1530402025c07086910816296a1b1c2a5047619cc7d091730216006c00c871a834b08ec0d2928d08a21eca141c70f0dee4354065885881db30445a1822714cd02c605881690e9a02c426480ed16b22e3c4cf84590e862e4a076c0ed099202c423d832d02a6076c1b184fb046e0a0c63489f10a1243a485a4283850627ba27dcbb7135e142489690b4899302c423d832d02a6076c27d436386c632c223dc0b102d214dc65680ed8e8602c60a9861703b602c45b28beb0a1203b439f8c1508f61bdc5d182370c96058c19c86350e6e1322325c9bf22a2364223dc0b5019a26fc8a88a0881db304c5b2815303b611ec5d180ed182a05bc9648163019a0ce4264c6ad181503b611b815303b60c445fc86070f9e03b43cd8177181643a40fe8a71137d02c630b80b10e7e11ec888864a81631d6c30b847b01620c5c26486971709132630b816f019a08ac08a84c88163054c0ed831116b22edc28488c505922c943e7814b019a225c0bb80b114e207f223dc15308f61bda049c4f50e4a024a30bcc110c2e0c74325cc67118a2e3230bc6170e7e32b230bcc111952319c3258afb118a0b2430b464b8c960c64462464b970a2bec324c3190d2d185e7558b3289c30c7434b44d1818e4bf21b1cbd711c6325a129c92b0ab503b608f80ec82a70d8c6568ae502a63044268825306c632b40a98c1115ca3244152823b065605a44f782b71a861e6a268cbd502d227bc6c884d10f51121622c8ca884a7054c60882530e9a32a2129c48514ce2e345728253192112160a98c11171a0d8c656848517aa0a0c0b489ee890b054c6088363195a05a44f7819d09c10d8e0a9874318210d0e152823b23e2217a17bc303261d03b60808cef0d3a147c07683630f29094e3378107217643dc129415382a632b418e82f682a7054c5ea831705ef1a5c64841538c922b9417b81530c2e27ba0a9cae502a608a4533819d0c91054e18d848518ce192439f8ae505ee0d0c3ef90cb073e32840f486c502a62e32324cb4315ca1d5c3f084d18f3a0adc648425188c22dc2127ccb90a2208ac50c80d701be186c218415386360d0c3ef90cb0fc20ccc1a081011182054c266823502c20454151819d058107d6956875a83e7423c47541e983d2186c31089430e7619f447341e98a22490c45a89450d0a191441f41538f9a1e740ab8153049e094426881f303d207d231bc61b0c420dfa307c21905e117e63108944890b12142fc8b2d195917e62428aeb063a183a242c5f906822b944f782f7090a185e066822b022a4c3c648460f8d2e2b522fcc34108750b7616e854985ca08fc2a445d1907a0d1a2e7c7211ca9164e47b8af68a6f27bc270cb43083e31fa171c31103b607fc873833b0e22348c0c682e30c8a190c24d84e10b050cde19b91408a471e743f44507866e4974325873c89f70c4437b80d70196164c87389110356247226bc73b11cd12165a1876f182108e62358484801b08e400644cf8a521c2439a86ae891f44f42fb447f9f4203ca237c18321b625b429b857688a3077c06c443f8a12481a1eece0f20090f6e20c80e887270c4431185990e510b2e1f685bd07c9045e00780d281db045c303404f805203b439f82cb07b60c54027845086c7133c3bd42cb87b60c54165804f173e0be422b88310f3a384c5d94315872600a2170c83105864272014c3dd09fe0b84027929f10761de401483150fe62fc218ad29f10761de4027863717d900a602782cb05c20f7427f929f105e432c41d8779005220c4867879d0a2e2eec5cf9177062a0b2c076804f00422944247834a805300a421f8363217e18dc4d443dd85c20b2c0278021176a2fa418b869718ad0b86170874701d90b86165804f00420b841ee847f08a3047c27f929f105e1f4428b846f08a22fba23fc04f059613fc170802101da0c541ee847f253e20c4867879d0a2e2eec5cf917714a2014c247cb0310560e3c548447fa53e20bc865851706c600a417d8087005d0f765da8be9062e0f7452842e182d213fc010804f05960b8494f882f0fa210fc5dc92d708de2742170cbb525ae0b82228c31714a110fe08f811d135100a601489ba880713f48bb42cb81da013c01082cb18c2115c418879d0806385c62d44038e862fb21eec51918990e4e3a180ec859713fc010804f01da0b2c630929f07260c546368831059a2fb441890cf13921e74142883b0ef21c8c55f431589fe0084027831518c10e4e1658f9e86c7274c9278bf086bf1acc50285c50476052c19b8711260d0b2e010804f05960d7c152823b061213fc94f88310ac231b21afc4ff0042013c1658315a53e20c43ce84ff0c0e2dea165cc6505960b860b489cc8597147417040ed81da013c63740ed81da013c0108c61177205d628d83230d420c54267839281db0f6c1ee817506be013c1b1833505960c3c11d82a9032203b427f89570dc2123a165c04f09fe4a7c418883b0f3a1de4165912716f50d8e201882301f613fc29c929f06c626ea201c4ff0a7226ec23f899687bb05d40278bed0df231aa1edc04f004231820bac16906be013c0ba89cf071b13fc29c4175809e146c01084ff139a05d43a68c6286bf013c1af836717d90d7e0b484ff009e0d7c29c89ce86bf) (q (ReplayFast.packedGroup 6 0x4be0eb889e80af2bf400a8057003e1d340a88b4909fa147429d812f10620c240eb41518e8e264c28d874d132212fc4c5412f89fa2d5a050c1d71061015e00a801f168e14d44c7812f0ea6147418a80570c4e1f6c41c92e71c1e0b7c13280a109fe14ec0cc882e814313fc5ab40578a3a015c195823b054a13fc29d882f1062350c3ce8a81056e2cea02bc51d09fe4b5c29d80a100ae2c1a097c98f0e861474184812f25ae14ec418815103160d246eb8b0683171474097853b10621e7496b8b39161e384c16187bf1a06293459f41518a3a04bc29d88310f3a4b5c1848b0d04760a942b08b39056e29fa097c4fd09f22ce200fcf9f002b007c00a8169162d02865408a7d25ee29d200ac169002a007c5b3402986ba2f7c5024015802a007c0d280a10a6a05a402780290eba02bc31381af0a6a1d7402787db0cca08144198773182e303436c8ba4805300a43ae40a1809e33cc29981f302d204bc11d833d0e22052c0c5830f0a223dd40a880a1049d062e0c58c18840b13fc22b89190a7506960b4873f19e6189460684ff14ee4a7a0c8c0e71ee5062e5fd82ab1809056608f869d0929032631d8bfa802b007c0648015009e146427f853502d214ec4178831110a1e746a78c09056e0a0c55440158192007c00a415189e2394200ac4ff002a05a428c8c1f097e3022064c01f02d22fea029cacf25ee2a4a00fc01f15fa0c6427f82f904d20c6400f869716f900be34b8b86803f007c017804f09fe0be40a8819100a60694418883b0f3a1de40ac80970192189c0c581af88d20802064c511061e14cc388814b0192091a029c19102a213fc0d2883110761e74867877921821fcc3da8519035e100c143805310562c1c1668a78835f040c59c419182a206441b38b4082a305441a086d514d500be00f802f034a20c43ce90c102062cd20c5c1af08ae062c41841af921e1a5c59841a589fe14ec22b8519164d062e41d879d0ef2062c860402f803e00bc0a8c12f09fe05443ce90c10f6a146429d883b0ef2062e08187f3160d054627f87e1106216d40a8402f805e18945a341518fe62c12017c02f251622f2017c4ff08fa14ec28c8b2e803f00bc00f40c99eea07cc1278cb90143049423c402f809e00bc064830f0142144417c84ff067a1c4418c8341029600a452884d50a3249841a380970fbe1f843f2879d0f761f74860853f01f6113454a822503b21f5c11a82f111563972064c6d5088d00be17c84ff063209a417c84ff063200bc18c85170d2e31c2050c2f909fe0c641b38697005e146463c401f803e0692014c7db015e189c6b680a10d0a1cfc299833d025e0bf415f802914090286057884a805302bc313830f040a062c41c894103ba170c12f401f803e1cfc3248c98803f00a406483410a6a1d7400f835f015e06bc0508213044e29940a88a2e84270c643fa914b02061f943ee8457191106be15a846e81431ac431a835f063202841138697179229740c1870481430d7c18c87f52296040c3ef8bc90f7a1f441098211016a0b3c11581150141032600f81af0a321842062c461019203142ad8914835f0be427f8319097e45a41128ad6803f0c6400f85190fcd007e00f8c9a825f04bc50f88d1054e3bca0d2c1a5035d0a0e288862703e906960d283410a6a1d6c499804e834b069418c8af1044a0a0a0d2c2f9065e23c40d2432f86322b3411287f5063f040c63941af86ce0c640d78c85193a0aae28c84be85071fd40818c9c84bf236c07184bb08ea03120d7c2f909fe24c401741a590ae18ec566419188ae20bc41888850f3a0dac5b790c082a3145c18b815082c70c94959415386260bc208bd2831dc503b60088116817f01fc03d80228163054c18880b1015e189c87380bf0e8605a429b8cac817f054c05887db015e189c05f831121ce03b41f486f30c9a372c83340ed8eb602fe0a9816f01620c44057862721ce080405f846919e502fe0a98311016202bc3ed862721ce05bc39f82010b4e4bd434689410cb22812058c15306221c3c05881a5029602fc0ed81630672225c55b85471a4602ac05b85c5033e01ac48e88b907ba136492140bf834a05a418f80bf02a602c40d281910d020c446c580ed250a0e1c33f862309b207fc16f828281db054c05880bf063e06940c8868101da362c197885d035e097c2df81ad148601ac15583630dfe3b0a1b1d02b203e3ea47bd90210efe40b219ac0ab142d0cbe085801903590a0e10091a701560a0a18fc1a50eb633cc0d2875b0a660cbc0a580b102a60c4411d84691a5e0c7c13b868506fe24ea18fc0fb017e03b4608834b063e1f842918b1e863f0c641a586970fc2148c62c40bf82a602c40c180bf0d020ad466e8450850745cc06b8166817f054c0d280b1017e0cd418f875b0a660cbc0c1814b06220a0c6b68385015634bc1b1827701b23774070890a86c745cc1b242838e420a0a18fcb1516662aec34b428382a602c40c18311063e0d8c6018c590fe61fdc3f080970f3a0a0a1b1c69718210cd65d18abb06c502fe0a58335017d06960b781a50e9a1d0c5ea89ef090a32b223dc31103060ac449089230156103c158892103061ecc946867d0d0a077c02d80e11be9114686d82b50be6251c3d9440f847a042a1b1c697178d0a0e86d87e905ca36920d2c16f0e8627bc058815305060a943a681a50622) (ReplayFast.packedGroup 6 0x1d407485db1b5d01d629a844d08c2130c38185f11d7203ec03a853e81470aa411d82cf0eb20c3c28881f5033a173a028c0a30492007c066805104560454010873f059e05a436a83390a6a090c1ce862b1d1e05fc2d081451d020b9416b8cdd04ee1bfc3738ded23ea45cc8fc803b01d2118414b812c8147092400f8051116a033411580210146051c37785e10bce070c02d8df10271051e066822b028a099c50284a50cf637c44458139833e04e20a2c2b51aca49b445740a38492007c066805104560b3c01083391d020b5c05182e50dfa1bbc7d08fa48147092400f8339019a01441158e8105ae008439f82cf02d214d40518335043237b2096c44d01ca0512051c8b504560ce46f88cc3025a049c32284a5041a1a0c1be927880a314d40b487590a2207d43108249003e1c3c0108681061e0b3c06686d50672052c2a482f106c6477402886ff056a1bf437381490506059c27285150146039c07082fd258d028e0a3827701f6028c0d180e908523afc131836f0de2115c0dc83471061098e5f08367186d068e226841d0a7e3afc418879d03460d241b781b90de1051e124801f04c61c2c6458ec31d7e10b40a3844d0a7e20c43ce81a30692047c1668229151d0a0e3c29173032e09da0a4c249003e0b3c06683390296118466c8959050601c407085db02ce09dc28a80fb014705243cc883310d50146124801f0a6a05a43ac851106c6477419c81f50c4203342a4861b00421a0418782cf0b9e1b7c4ab82711f42042c05192c500a2070e37185e11116016a028c0cd014614d4261833902ce13940db81690e061a4c2e081c31d7e0d94072805120ba01345d440519f863acc79b8fbb1f7e3f047de858500a2214a1b2c42d089a14d4261853f1d7e20bc4188719110a1e740d1811f059a48ec5d740a388c217ac04180a304a10d8e124801f067214d40b487590e1e052c187851103ea1884066854905e2078430d80210d021b546f88e490d6a236c1768115024e255c05686ff056a1bf41b191e5241e051c17ec0ad01ce0bf20a3c0e9089a10740a2c53f1d7e20c4419879d0f320d240a3814506ca06fc10c8f631e4e425c35390ac86cb40cc8248e1b20950d8e05f839919b10d86940828515b108361068e7886bf078c110435d9f7a124484843478f3a0d22166c11f173903d62f185e900b500860278249003e0334010848b0a6a05a43ae8249003e1d6c1a3814b06720c3c0ce822b01ea39f41ae8785059a45cc0e08276859b092400f853502d21d6c46e80210916092400f853502d21d743ad8347033a03d43c282cc86bb068406c42cd861e45cc67b82cc868f092400f80cd0492007c29a81690eb60084245822b068e0a4c15f43499466385c51e43478a6a1d6c115875d061e0b3c16683350476173a19ec7110f710cd63c280f51f490cbe20591050e160f9a010c1690041097e419879923d9096e12d924280a720c43ce882f110a252c12f84f9056e014a18ac315020628b452f432b81f6011c20584ff062b055c1818a0f13fe4bdc50942cf8672052c0ed830d06c202bc55b854684870e74754420583b60c34510402194c6013c29a875b0042092400f8535098a081412182cd8a22490c45a86850cfa03642528d548487357418787210c42186c16680cd045600a41c785110672052c02d85ed047e0b3c05687850c6e090c27580e905fb00fc21642cf822a45cc911827704e622840e6928718560bdc55842cd9aba033411580290a660ce40a5805b059a08fc141402980da00a2166c0ad184a378465d4283a2e609dc13988a1039e07341f542058a6a1314124801f071e0334115844d01ce118429f91e510621e740d185330a221c3c19c814b040a490c45a886101b237742098ebe840b188420e88c71d7d068e61582b715610086124801f0a6a00840f4875a8317078448641598c0218aa00fc1a3003e015c00a81590e9a062c21e84fd09f21d1c102418b803e005402b81a302b20a0c11d874d05660c240c5929f241627d2141c01f002a015c0d182ab0e8e05661418158855726c40ba89f682b30c24155815904760a9416684fd24164a7a166c2ab009e13fc94f89f513e620bc41888850f3a20646e789e7056e382c466898682b305644f381751355056628b845708d620bc442881f0ad227e40ac89b685570c2415584fd253e20c4210848b0a6a131409b930d1356047c1ab8fb085571d0c4fa428389fe10f20d2c4bf1911068e00a8057034627ac27f8325265a02f463d41a3803e06940d1426982c245c408a88f517b106960d2805684cb147496b84bf179106be28e84ff0a7620c43ce92d717960adc54c41a5834a06bc27e83250a3a4cb429d80bd1062128c55941af835e093c05e8c83004202bc16c83250e1e1f6c313883908f6212c3428e0f09fe4b9c19a82df1a06099408a92e109ba2aca0d7c24f017a147427f853b10621e7456682b7035d097e63c82b715a1093e1928374834b069412780bd09fa0c94681811511fa2aca127c1a5064a13f499641a58e860c9427f932d017a340c96b811511fa2f0a0d1c01f002a068c3a681a513e9068e00f8057002a068c123c9f313ea375c4f041a38e8627dc19384ff034648fa109c85d13f9081663b841f193d07ce20f8c1c835f31cc20f8c9c834b276428c8199897e27820c5c4fd09f227920a8c62725cd))))) (q (q (q (ReplayFast.packedGroup 6 0x92400f832d0042497c26280ff1d8a036c07091dd1b76176c1178219009a014c22b8c7a81ff07d427c85ad10621e7418a40e580ea1b3429a8753041a1d6c1ab8249003e0cb4184833d089a118407280e701be062c07f819f0062070c096c051004615fc2a781a11cfa0bb423b8b8881ff14fc418879d105e092400f91e50a6a1d6c1ab832d0042497c26285f51d8a05144bb8ebf030e3e64911832b0aed01d629a833d0492007c07f81e90eba0c2403a8a1f11fa0864094813102422bca03ac249003e03fc29a81e90eba07ec1ab83090a5e0cf4010812d00ea132c0e285ed0b36165c8f88eb9047a25448fa912f0ab624d20e2c1fb061214bc0f4805104b6036c03c80e1057a062c2bf802308ea12c425989511a2501d60968249003e03fc29a81e90eba07ec27f8357067a0084041825b0bd201d4172823f239e129402d81c5251e182413a80b50c1603ec13184ff13ea0c1c37a4075825a092400f8535067a03fc0f4875d06ae020c12d85e908c207ec27f83090a5e0cec13286bb08e6246c12f84b5096204541e08075085d097e0968249003e14d419e80ff03d21d741ab808304b617a419d830903f6099435d857b123611cc23084ff07960f5451c842f022a01d604b825f0a3a340c29d82c300e9097e27f802104be14ec28c87770c0a277212fc83104be15844f242658d0e10ac459890704e1096e184833b00a222bc0cf804304b608fc2bf84a509a1096e0fd833b08560bc435d82190af504b6124801f01fe14d40f4875d03f60d5c010812d099617d40bf8db11d8905fe27f817e834717d429a84cb09fe039c762817f92ee09940d7412d825a15b429a8249003e03fc0f4875d06ae0c242308377034647c475c817f047a47d42ad842e834704b41bb84610492007c07f853503d21d740fd83570042068c11e825b085e138c2d1827501f6042c03f84ff0a6a1d7419780e9016a25dc131c51d265a0b8429d425b88c215b42b780e10ab60e6c91541a38ade14d43ae8357061222cc8fa81b2825b092400f80210a6a03fc0f4875d06120cec1ab81a303f614bc6f0812d0af6129423984b50976132c1e2825a825b0cec39c86bb0259096e124801f00420c2419d8357034614bc0f4857b0c861294878823f08e6135c25a84bb0cca0efc1e6842f065e398407d80d1035e25e20fdc6450d8215ea07fc5350ea61d6c124801f067a03fc0ce823b041a14441ab832d06123e9c12d867d03f61b1c21581a91591096e11d820d0a220cb418485cf1f4e19f40fd86c70856016c0a684f3217a10c48d28e6083f708ec1968309003606ac0d48129085604862ad803081ff14d43a9820d024203fc0e1c5bf0bd903fe124801f0a6a1d6c196835701fe04840e18753041a0c24028922303f6036c03c80e101ce062c121c42f0afe138c2a6827083f714d43a9820d0492007c3ad835700a2488c288832d06120cf401091e507163afc0cf81a10086048c26887610afe008c06c805b04e611d4494895109661a4c28a886b105e22144e385dd18661e9c5d741c38042092400f85f503863b1406d80e101ce176c6dd836d0aed070e93281f50b5a20bc418879d12ee164c15b8a12824303fc29a8753041a14443ad83570492007c1968309067a118409080830342065c3b0858301b2016c30588e7047e11cc0018271038a0fb41f584ab040d065e0d0846121de449432382ed07ea42f42188379014e067c021854e824743bc892825b0855048607f85350ea608343ad83570492007c19683090042068c0e19105096e48646ff8ec481ff14d426584610ea60834288875b06ae092400f832d06120cf401080ff0106068409187610b06036402d860b047e11cc4948003093a197410386bf0d2614d4265812107b60f9c05a85cd032e090c3e181fb1799090e27f88c313cd065e27c81970a3a1f0c99685ad064220c42e98a9a832f09f42d688330ee61b6c4f941238106068423090ef224a191c17683f5217a331c4088379014e07540cf81230a9d03fe29a84cb0ea60834288875b06ae0c2419e8249003e065c11d83430b9e03fc3b081ab0b0503fe11d830901fe0de47d28e9700362af410c829a81ff118407f868f085d08362b5856d0bf1065e124801f004214d43ad8309065a0d5c0d184cb08c21d4c28881c3032e090c7d3820d231e0f541974243865a134411e80bf10be0cba0cbc46106ae0cb47ce8197231e0cba0e1c249003e008429a875b06120cb41ab81a30ea6144493281f50b5a20bc418881912ee070c0c382e51f4e1994106836906f22c74243420d8ec21184390867d01b2478424f839909d638d425d41c3804207d429a87530a221d6c1ab8249003e0cb4184819706d20de438581c30cca3334207827483eb28ac52f8a6108b225ca0e1d2650b5a20c440c8e3c832f3e7487784610386065c07f83e701b601ec0708e79085e138c66e40ff873203fc0e8d0bd0c8d070e23080ad00fe10bc2ea83e68347472c7d282e500ca3a020c3d0cb225a28c20bac23b15e600141384167a13a20c20a2c145147d052628d846680430084027414787720ebc84b4145944a05d4522413989b64b0a096c2ed1635028e73e84c680eb470c418405180fa061a010c0210492007c29a80cd02d20b3c0288625055207440d480a30a6618f43598337022a04940ce86430432156c263890d09be) (ReplayFast.packedGroup 6 0x7860048ca882ef0024656416780122baa0b1c009187d057e0048c3a829300245b641318a520c6c08d8f3322e20b1474e401183b6456c873400f8022003c0d780d281df1b1407741198d8235a208bc095017d041e73682c3261d03fe176822081fb223c3d7888d0eea149c05e863b02c6078422540c98e261c5402d40a185a63cea02bc78f03de07c478040539ba63dda027c04f0e1a41ba027c665104e1c348384021822e008484f83b5211100861dc9220803f1484968401581922c5a004c021001205a400f851b002a03f45b34009802a268400f851b002a099400f851b09fe013c00a8009172e08cc5458303170204c47098b86803f00540508b98802b112400a80a109fe4a543ce87e1106214ec28c8bc50fde007c0b48052803f028422a401588920bfc27f800901424a54080879d02ce20c429d8519002a15544ef401581420522004c0ff003e005402b8009224e1fb43f0400980ae146c004801f002a4a543ce88310b5a2c4a02bc009003e00540508b2f252a14643ce8831020d002600f816900ae007c00a851b0e5a16b419384ff0b0200245fa40ff82d2007a02bc01f02d2028400f8015252a1e743f088310a82302422a85ac8013002494a401f81fe015c00f89a10a364a543ce88310b5a278207fc0570142014c4f38057003e02844d184f90b5a447c418405781fe2cac02b41078b5a2cea07fc0ff003e107c5958b8081ff007c07f80bd049d03fe0508c79020e2e0a077c9370969028601080ef01422e0428c80fd89fe14ec418879d01f903be05081f516cd02ee08c80bb02bd028602784ff252a1e9444180ff0b022c2c16487cf02ee028407789c90c1607bc9738ad6814303fc27f858106324a543ce87e10fde104442a80a103f61cfc65289f50aaa2f620fdc73f169103fe0fa80ff049207ea07fc0a103ea1cfc60c40a181fe13fc64080a1252903fe07f86530a3231ca065c31b019507d60fa804f02d2097c057804104c6096c27f89a125ae2d6a12dc25f03ea013c05781db0616080c305874309fe0bfc94a856704b5098e19881ab04c5097e3a1825e84cb12fc5c3425f8e8e008412f816913422a2c5cb83050a3a2e5446f8b8684c7076c18590fb05b2259a0fac743003e098c00a805709fe268419281f52659098e3a3825f84b643348918c9884b705a408082ff09fe059c4fa424381b6030a11cc627201d08ce05786270622439a102c533066e1d720fdcc0522462d9a0fac0bd170107ce6398b351a9e32720f4c1f317f907861c491ee80071c4419d81af1a460b8c4aa860b0c460b7400190d283af0b941ee41918a0608e201cc039032107162828e0a838715bc26b41af8156081200fc249003d069694281fc83470a44145419985be280a0cbc30d13d106260a68926830f0f8412b410785fe13e4083816682ff05fc78881f11e1105fe8088233208d059e28e81670a7505163098c1882631e6c3ce812d240104be11081ab05d904b686588851191048e5458aa3108e2a5a07fd0bb0f3a20c4269869481cb110424640df914e075a06cc60b0006081a065c3171369026e88281b30b7e0faa029c51d04f901460a7809a80831c4419d8d23061a02bc02082d91049010618681db015e01d4102820312d2014c0114021809e14d4124801f004201440b7830d03b60cb402080af05b22592050c79d0a324612028c0210a6a05bc01080510e8e0c2406580d924be028406f84fd01ca329c22b92d71062075c5ed40e589fa14e40d240df994a0e3465a40a193ea27ac22b80a10555036601080510e8e032c06c851d01be32d425f8c9c81bf008402880cb0e8e036419480df00421d1c06c80e5061204ba072c51d097e13f496b8bc881bf147457782690f521e7415b8c9a81b327d44fb851b0331032e028874d00423e7a028c051009d031e230853c80eb078406383f7014e0252029c0cb0a910146124801f00a20674028823b0492007c029833b0a6a01d4262833d0042037c3ae830906ae0d0c27f80d901fe1af4361883104ca1e740728ec501c2039c2ed812d04e103964288a5d097e0adc50840df80a614d4010883680a3092400f805300ea008429a80e5106e1d74184835709fe03fc418879d01be06240cf812300a222bc07080e7025a036c0c5857f04e104b627185a5085d048e0108eb901f637dc0d789f481bf14d4124801f004201d402980e5106e1d741ab83090676131419e819f03424c140918031025a031c06f80db042e153c02883a30bd9048e01084ff01fe048c418412d8342067c29a84c504a2062c01885ed00a2153c91181e30c5610bc0738ebf188630d49868c2e8247025c3ce869106c103fe22b876b0a750396124801f00a60cec29a8075098a008441b875d06ae0394882812301fe288c2fa412381b603846dd8db10bb6466466e40ff9d8a05fa072c4610345014e29a87530a221d6c1ab8249003e01d40108053033a08ec7d3867d01b206ac36440d984760c243e5405381ca014c03a86cd0a6a1d4c106875b06ae092400f832d06120cf406c81a10bd903661068511032e06843b0805b01b208fc5c4847f04e5039602980e500ea1b3429a8753041a14443ad83570492007c1968309067a014407f80db00f2020c070818b2446090a07fc05103aa067c0d080430246134409640538a6a1d4c106885f01ca01d429a875b06ae)) (q (ReplayFast.packedGroup 6 0x21dc095812501460b7418c83d5001207c4141815b044a07643de82110c6a08140f641f1816e11ba0cac3d5111222140ca41ed8012028c3ac41ab814610ea084c009021106562b0815b061a0a0a051c0090145064e0b482e282eb0f54017819305c605d400d90c90f36432c162417587aa00bc0ba82dc832700bc0b482dd07aa4324365879d02ee1f841158541019a093a0b9c6cb005d059e0b9838d02ce0b740b9c2ad00bb0784004805c82cf0f5417d816705c605cc0bdc1150f1205e6293825a82e705cc01783d502eb0b9c0fa417380120d0431e875c82cf0a4c11580cd049e0c640a3c69703e9042619b8dd703e90176051805d005d028e0b482e300360a9411d8309066e15843d482c480bb433419b4057a37a051c1f48edc803705b4009c109002605a402b8177042a0b8a009c19d04be006c009819d01460ab437186b90dca017421a8ec48213004c35980a380ae006c1b3405d8816039c1a4824280af002402b819d04c9015e004801b0556004c0808057000a06a414a854300ba0a4418581db053501760db81e725b6471490f868b0326028c77b81f11ef5015e00d800905560404009829500ae0a440bc8f7080af004c14a81a90616076c0fe8859053603841e38de2808f143c004401386ae006c017816d001205a4009801b008e0674199833706920b8c28590c90f9e1e6c11a82c921960a8c1cf8115062a3ddc2bd8176808f05b400491b30616035c873860b0202157c19b404385220a2c167816715960ca43064031a04e408419e8f4e802706a41aa816d0012086400d80430026015c018862f033a01740238343014740a483681bb037e3f9401e8ece808f01743178047203a47141a18fe520e605e4126855f05210176132826708e2098a018c0430026156c018805702da002400d821f033a06ac02e901524b247140ca84610ada028c3a3864680bb0674199891102da002400d834100ba00e403f917902f6028c36a802f074607d2040c481049a07b404040a386c6132c0b990ae80bb05b4074846104be102c2fa8747100d015e19981db10b202dc48885468087006c02182410212008c03a8299033a015c05b899a80af05b40048193008e18bc051805700b9028e317834306f9015e070805680bb0a44891827c80af040402b87a0808f0aac16784710599010e021816d001205a431a833300360a8c0ce821f043204548db82f112221c44002805d01460d4c3328371008e038420581010851028e17e8cd5052d011e332817b006e0a4480682ce803723bc18482a502da002413780fb04e2006c0ce8047043205d43328ea7203a10a4936840a808f09c40d4816904de23e400d816d00120a9411d8309066613442bd89370ea63fa40238031014509c6150842082eb06740d4823b04e2281c0ba426f861208ec13786dd054a05b4004842a84df0c24152823b04e61c9c137816d001205a44778333003606740d48e970a8613dc73e8489098e08642bd875288530344132442188521082215c23b1a2510a60b6816905c605b42148747115a05da214c2a502da00243a988fd062a04742628fb0884305b41ea441f820200ba136c1d5052a09b20afc15f02c61a6419543018c420c0220ed05120ba0ecc8314411854e1902207c7411645100e2f782cb0be907a64e181e916310fe6301843087d30eb4773434d966a3f34639433986721f241a6866887c34a1413b85a102690f7682a9061080e3c5a0b2cc8907b6326205ec9c117f6306c1928527017a059431d8da08703169445443398f920ce41da83a71dbd0ce676b83af20f50bae17588d6814b4b141c0864f112502560ee80a5012a0fe44ed41fb83f60ce40b68bec8673316c19c84e118dd0ce662d81fb06721d14635433987ba273c18d919706710f760b581fa87b71ff40c8c3db02d6278437c8e17020627dc3cf881b0e8206444fa43db801207d417c8337038b4a4c335887f103607121eac009066d0f1618e8d4a86971f7c43c834a86df0bec2fb878906de1f821d1d123073b0e7416e83370e9a07821cec39d182e1d2c60c439d8ea21d3c659438f8caa19dc351438d80121d6206fc2a904761f7c06f87e087170e341c58984871b2b741c68aa3249e1ea43ce8e1715ad0e363a88282871705ac1414385a5fe2b62051c32d061208ec051827086ff15ac6fd437d9f6a3e2c09f8ece83a344940e843759652273a08fc11d023e26c2137c2e9000a09ba1b7c4cd256d0db600481690eb90dae18682f10a9e21ec05582d486cf00bc86681e085ab0b546ed4365815e10bc7cc92e686c3149c0b042c5849e3f3412d40b1876a0d82017c2c5005e05ac4d0402f81622d9c18d802e816305b41624009801202c21b1c0090ce105ce004817286c300244394349801245ea1a3c0090f590d0e0048f0c867b002438043398012442a19bc00919550cd6004845c865f002422d432b80122eaa193c00918590c560048ca0860b00244e242fd8012267a176c00913e10b8e00489ee85c300245f142dd8012304216bc00918250b3e0048a88859b00245bc42c580122e32155c00917210a5e0048b9285230024574428b8012260a141c00915c909f60048ad484d3002457342678012282a132c00914d1098e0048a4a84bf0024533425b801231fa127c009168508860048b4483f7002463341f5801232420f7c00917a9) (q (ReplayFast.packedGroup 6 0xf820adc141008e0c443ed858c828305040abc5510011050602383110282052e057858c829305b400441478622073c07a861d1afd0506188814103fa20e49424141801203a40b581db03ba034c03480570e4208040e7889c804300841f68064827b01942fa8551083904c6207869682131e5c084400b85b20c443878721040202840eb85a722aa19f400540e381c63e12095cc051912327437c8c98824f0024092812b023a1d040938ca72196213a095c00913d627cc37c874113ed049e08e8a09194d04964e0811d181904660b28c048227299451a83db14d904260fd85090fd2055c4e08c0d058639b2080c4091a7503de7fa8381070503962758475142a008a071cf831e620cf47c440cf8c0e04043cb405787d6015c03240cd87ba3c4c2028f1481670f9c19c806580e601945f2407382da004a032c07306360192047c79d0fc221c2039c041138d019634b8c2e80bb3dac7b68f69067a3cb2029c74b0011010e79a8fad1f660cf47d74037808204246e3805307da046402e80c906ee16941bd85a105b60ba41d2829300d606cc0e081b7036a08240728115223604cc13b801d00ca044c38780b3006e010a032c1130e1e05b405982bb006e1b5445280732036107c6c2405d8526371c084805307d6033402e84a9095a0fb40358119036607040da80e500ca033c8e5911d026600740b6808f0576038c074821b042e153c187875481c71b3c059822310f9023e0b6801d03820ad407180e90d9e02cc11183d3011e445c49590ed2361038e3a5821b01ae085c17883130402081c2d08629236217fc49540cf82d601961498dc70212014c1f580cd00ba12a425683ed00d604640da806506f21b3c07b812701c6033c0c540f78526033403581b3036a447407b8250819b052c8e58442811f0fec301835e80cb371c084805307d60464149806b036a023c07480cd00ca03de10b80f6811f002402e8dc70212014c1f584a9095a0464149806b036a0ffc09280e3011e345a092c29300d64474099801d0166076c07bc16f06a247a417840538212371c09591e5002605ac149806b01ca017408a80f70d2604944d38053175d049609e87d50fa61ebc3f1812506423ddc0b08527185104961ab87f31371046608480e500ba371c149806b1e06172c2e4805701ee0d5c0b5832b02c60c8c1708697064d03de08a813301ee12c428a852b060a058c195834722e21eac3e9813d04fe057c11b8149056604c4170410980ba0a4c03581c70c62155c084889509ce13a429585311bca447488d811902de00242b581c7065a0c241598d2305e241348cc91a082330d5c15c4109852601ac07b80410265039602e829300d614bc084811909820392084c52f00d633cc10980f70265039602e80e50a5e0a4c035811903660ad409281088257479402b412582d60db2084c0e5052601ac02e852f023206cc15a833b02121c446e391cb026600740a680f702563bc410b91570a9e12bc187805707d60492095c7110676348c0a6801d02de14bc08c81b3056a1c443a080e901661b3c01083ed024b2eb46178be5188216ac62141098a5e0a4c19882b1150e04642ab40e586ae0a4c15d80958e8a004a043c33b25a901761498137008305ac00940298a1220643ce8e13020611ac16384010ed1007e0348bde8023118c3138364800700440018c830022004c0b681af0e220cec691895503b6000c020830d012a007c035822b17f6123c4ec4011802605b40d787110676348c4aa81db000601041868095003e06a4030819f222e004404b86450052149c02e82850f36432c69c860b03fe06343a285ef09360afc8b887f1145d0176001804118da00a4001801302da3064293833b03b606bc3888d2312aa01041868095003e06a488b8011012e10fc3cd90cb22e22f62014c01302da06bc388833b1a4625540ed800300820c3404a801f00d608ac0d491170022025c0148c1913a6032c3fb4029802605b40d787110676348c4aa81db000601041868095003e01ac11581a9222e004404b850b005226ec04392608053004c0b68041061a000c19d81af0e22348c4aa91170022025c0ed8095003e01ac11581a9138226c418b87f6803f21641b54013802607bc01482e302360c8400f825b07aa149c306402982d200a200fc02f0052064c184801303de03941ab805d003d039618383d4803f1ea400f405d87aa142c867871f0f3a0a1400981ef06421c1c2b0823505a207ac14082828053004c0f782dd062e051a00fc17922e1004e00f802f00260b7417a802905c605ec0ba401380520b8c02e81770a52004c1278325003e0f54017863902e900a601480e500bb1d1c02e40e58146093c00f802f05ba0c6435b83d48147007c017801b05ba0f540ba81150d6e142c0ce814105922c2c3e781b904bd00a60bb801f02d20b740b983d4803f007c0d582e2803f0f5428580a305ba1c1c11d8167029604240f08d99062a007c12780cd07be0a0c092831d02ee18f4359819d04be096c01482290a3e40841a58f4f01ca40b2092c0a305ba0f540a5810903c208ec0b38d99062a007c12783df0506142c124827b071a1cac31e86b3033a097c0148229204243741a28697205a16dc2c5838e803f028c16e823b02ce0c640ca81250d261acc00f8176824b028c104800902ce21dc0928d1b0b8a08143ac412582ce) (ReplayFast.packedGroup 6 0x3f1c37f806507ae3ad41df8fcb00aa052c7e885b3098a122c08287fb100602c40698ef3043e3bc4136827b05260a9c7ec8f9b02ae3f5c004863281a7095c19e8f38816301941eb8eb5077e3f2c02a814b1fa216cc24581050ff21f6412b8fd5086e0492032c14b1fa2039c75a80d31f960544073814b1fa23ad4058825700ca3f240698fcb006a36dc0a384130836125c7a6414782963f440738eb500ca3f247d1814682af1b5c8fb40e781ce3f1c0a58fd104ae03b45a98fc882a346247cd414b8aa21bec004875d06ae3f1a0a3c13f1edd05067d89059092241aa09ec23b061a0b640ed81af20260ccc45081fc826b0be444041318cbe0c02095d09b214a02dc8464077874a01da094c3a50bad049e1d28334824b0e94197410b874a0dca084c3a5230104161d2839681fb0e941ca40f7874a45fa032c3b700c903c6227806481df0ed403240ed87660192069c3b100c903161d78064817b0eb403240bb8756019205cc3a900c902de1d3806481630ee4032402b8056425a055c52f01dd011e0238fa6814300b4058409381ce090a048c527017502362bc81c28117011c2c1407d8b361e3203cc3290ba1017e199860e8097032424c403d9bee329201cc6ab020900ae7df8491216100762dd8614801f197c35f865b25d60fdc49b400b800a16a402591e500160ef42e5802b00de004c8d880e9003a0e1c20b800e803b156c1c3400b8096002c0098955001616a4025886500de02e40e08005088647941df83bd043e067401c8217250a18242e5805b222a010410d9131228a0914239820907fa0e940db91b1002205b449586cf003a4bac8ab88a322361d5413586d50336079c812822d20361f1c4098335083e3e5a00ec4af0ec6007408640398b964704942800b042e086c002804b088616a42e5803d12aa00740cd81f90cc1007611e825925c1002e94280b90382001402584430b9616a442e801d004e00e420a805f094e002c298887709ea23840cd400b803a002c05c804b23ca0efc0e085cb0056042c052405f8b96470201cc5a923ca4a1400e8027077a0efc2e591c110ba172c06b81391a6610c425a83f51401009e2868012803b21742e5801d0252470200ec04b0886217400e82990f060454942800523ca0ef41df80b90382172c037886500460234048886f004e1b44244826b0e06013c01c926b238200f625484ad040d00e605a850d084a09a411082d7018a076418c822505da083c0ae4027811a07dc185926b0a1a03140b7401d84360a7442e40118b9601bc44d400f80264454295892a800f00242a980090aa200240b5800f047202ac00380e1001e189c09c80090a8a0044258874100a61f6c06d88390072028411c85a525ce458400e90ff0b7605ac013805f2236011c21883ef0466038c0818b35193a31cc4f080fd03e500460038009001e08e41e18010804f22ec25a401d85ca254c151913f0331003e0048545000e036c070804706221c3c007801d00fa01e404180e500ca03dc17590db03fa009c0e6841c803b003c0048545000e03840b68053008e0c44387801d007a024c15f808b1152080c4d681dd03be062405f80bc8117014c004816d000e007401e8093057e15140b5804706221c3c30e86230e4206244928de501164344139823f123a02dc05ec0650bea107205bca2925d9022e07081fd027a01ec045403d800e0384004816d00a60c4403f803d007e080416a8b6b0279024e003801d10d200242a280db01c2024c030808a81270b64188820303fa25a439090d10da6068c12a828f096a12dc03180e4803b00242a280e105b2011c188870f0076042c079801d0125003e0048741000e00240b5816d00e2014c007810881570024029816d000e03843a08311025602ac0ed88d3034902ae0048131017902964268fb080d3100c010400780d247740ab8047000e00841c9800900a601a42de85ed029217bc0b5874104720c44387852b0736029405580b7031215e430e81471152065c28040b790b202dc09980e9024a2554045833f21b613b2055c1570012011c00380210726014c03485bd0bda0e6c2f7816b04720c4408680ab016e042c09280e88157002429580470e1e0624078857903be02aa052c1570012011c295800700420e4c02980690b7a17b41cd85ef04721c3c052818910d209042bc81df021a02ae0a3928c814b055c0048047000e008402983930bde05ac18880b7031e03a4092865f0e4218b2034c00702ae0f9402380210726014c2f685cb0b7e02ca00cc7410011003e081812a8017007400c80d2800f055c0a48007001e03a2003c009026a02d4023816b00a60c44005800f00d204940528627046620e43ed843124d6001c0ef92f5105a03b2052c047070e4a141c981d4801f011c188814a80170024023816b026a0c4400780a50156002c1c392850b1a188c100400b8012011c0b5800f016a014c31382330fb602bc218926b000e002c2e380eda5d6049c7d840ab808e060c436839302a20e1a034c311001205ac83a80ab026a02d4029820103fa189c3118ff503b60774069800700d2015c7d88a47024d02ae05580ec826b014c0238009062205043ed874f0e52188c0b5815b01d204d41608387024b0614076c86701d902f658b8125017904d602383110e52188c3ed81350fb6011c188872900121d3c32b82bf0476)))) (q (q (ReplayFast.packedGroup 6 0x12940a5403f803a12da00dc02500360ddc0db804700de172c02d83f5036e018c1df815d004e0ddc1bc91dd101e01d4077401b8b9600940238433036e01bc180861f014e059c1fb84eb02ba06dc8ee9105101e058c010801b007e01fc055401b943e006c3aa40a782ce0fd4219815d036e04a453d9105116e1ae40a2406f8b7a0f040b3843307ea24b47a540478252009402380e102ba009c01083ff06ee105c05380ef23b9011e039802507960f042de8f0b015e057401381b7008e016c85e86010bfa01bc40782ef0e65011e1e583c102ba17942cc859702d222c40234101804602ac4348755041a0432023c3f7036e47740379105116e02b401180ab10d209043aa8047021903be0b28f030736032433640ed804e016c30f923880c7018c1a740d7829a0482004c0d71d6e00240df8fe281af035c76681bb1d75035e0dc81bc81ab0f9407740cf8ade3d22066c9030d2d03162cb859b027d02f626688e88177327434b8c1a8173038406d8116816f008402b803702e9028e0b191dc813f04c44f04085810a03543af869701ba3232042c09f023a253c34b89e080c3047c5e8811b13d5012665a8c9b005227d201fc0270b86074201dc9eb032227ca012c129000300ec012803f00c202140e38000808b05fc1c54001807600047f9804501ce0122040c2f90f11012605d905c808b009403e803a8003009401d803f000203cc012803b007e01840428045033a0104000911b03420af40b64001804a00ec01f8061010a01140ce81a1038e04ec2a681650ac6009c03a807301c2008c00084751256081c1fa82bd040205fc0a38693105a09d40914045804a00ec073856301c2059401f9223258a15ac09c82bd13f900ee01280e7007603a4022922f23ca015a01dc0d7004a039c0408ee323ca015c76e859b1e82488c01d80491dd63ac421b831e807716e401380e7014600ec04a843107ea191a040d1e5004a039c02b859b010203142df85f103924172040c0e7004a015c2cd85bf0be2072482c403b812a221a012c0e70266479401280b90b7e0404076402581ce04cc8f281770172009483f8f611f7a039c0708f23011200cc038854d017a03341e8803b02e23e541ac87870f6211b42c4840d019d009609980e123ca05dc05c80811eb23c747db9079087201842a681cb22de02f47f68209004a00ec0b8876701d63e32040c13323ca02e405b80811f2600ec05ec0612479020609980e123ca02dc78f84070172039c05e80ed03a616fc2a691d31fee0204095413381ce04ca0bbc0e701b604ce8f280ee8173039c8f280b8824b038409240f19116197c09940ef81e203bc76a80b71db903be07880c501de41e20bac00b03a905ce0b291c682df28a478140eda0b2417405b9050817b40e481e80b7206502e605c907f20f202f484440b981da424405c909e81db02dc0769096819b095c05b8ff680270334009416d82fa004a008c011002505ae884801282d315940094167a21e004a0b2c52b0025058e25e801282c314b4009415f8e92004a0aec45f0025056e2a5801282af1514009401f803e0e42043c0870025054607080130b8a143411883f900b5031e057911704a2031c19981b28297004c28685b903a1051e1dd8012828b18ac2cb859f0e05050e37d86fd0149028e2fa80a30bd904fe0708432826311ac30c4125897207ea084c4e3026102ee83180bd20b100a6282810308d6148408e832908a64b4c1f986510f521eac34f879d10321e6441086910906050c24980290b2200cc05d81090eda19d2080c1c70aad03de21382528147028c073859b0bd247940e581c9209e415c05d8ec881e341fc77180bb2121039e2a980128147166c2cb85e90026039c0fd80f1080a028c0e980f68147004c202844d01ee038405140f181e217a407381fb089a166c094812501c20402092c59b0b2e12e2080c01302020492094c551002503c607381fb0026166c2cb80f1089a154407084b881e317a42b580e703f603c4009844d04f205b40b580e917f6276418f8097063604d2092c1290025039e2cd85970bd2039c2268013085e049405080b701c215448f28edc824b004c226842f01c20494094c5511da9049600991e5020303142a8907881cf165c2cd844d002610bc2f4856b01c2039c895926f23ea03dc7dc8f91027e3b6207bc0ef0aa23ba2073c0e7016e031476c40e7a0fa03bc77040d5937a046c5d040d3980a0dbc64d40cd8a56441444a817c8163306460b8c05038a3032051c3dd02020332049ca9f154207145524065954605140fd403584ba21c2016c35d214d007e003897480133f3c032801f1f8e119400486ff06ae1d7200fc551005a02c47e4814b1fa2095c00f8845220e402406b8efe803f00b405180931f96052c7e880b11f92161c03280351fb2128400f8fd50b5e04a201ac14b1fa202c47e485870146491c032402d814602c47e4806501263f2c1e68eb5005a052c7e8858704ae00d46db8f3907920d6c1fe840523b200240748fd310923f1c06984c50832144c24b40d380ca052c7e886d50dda17642d88fd88147024c7e581b7101e028c88240938162052c1c480b3012602c40a583890166019404180b102960e24059848b1f92095c7e880d31e72016442080e11dfd034e032848b02963f442d980d51dfe40243f5917d01ee3bcc21b8fd48163) (ReplayFast.packedGroup 6 0xc6c99080bb0d2e1f7c2948f33078a1abc3c48bc90d2604e40798115005612da001c24905f201cc3aa801f06364c8400686970fbe000c865834c803f0104123400d85f20c6c99086970fbe1f8449f8c9b15ae3264865879d0e0e1edc33380dd18e602441428df703d60d84687809d013203ac00682d0801f01cc02081190eca00ea004c0270082009407390bd0866025c07080d50596007c045800921f2003c97991f500da0294153802300c200c401d402380e601bc058400f80e6009c07390bd004a10cc07082cb003e022c00490f90eaa008407a80ad012e05a4279849f001e05cc04681150cca00b40114031817a0202016c0730082040c06989e0804701cc02080d11832032c09a4009804e039c85e802508660384165801f00420354056816907ee22c40398009073625f42f781012209002607380250866038401080d500e64bcc8fa806d02860024089401f81ce009421980e100420354039810d003e008c01592f300da050c16080a4805700941cd88690ab5008e073910501a9007e07380250866038401080ad021a05a4279849f004e42f403980f521f2007c00782bb20ca414420f8f8501423aba00fc0e723ba035200dc575000a007a00bc1630b2e0f3c00e81468027004c00b8129003600ac07380251dc60f6483f80e11e4600cc06d8f610112016403f807b0106008c352916f04ae0f44104859501821e4488391370216060417f87c08057006c0948013004a039c02b808300f6036c070909f1ec23c8c2d98059011203f43fc87930182082443a820a8037006c094801301ce00c4015804100e600dc01684b7007a303c0668c8e807b149460682f91d4a27ac2228034805700c401280e7025200ac02b8083002e008c388809502be0b0415f803d1ffe039c094802b00ae005c0118025010602540af82c1057e00c401e8711007e0c34934403f81ce04a40158057004a0f8c041809502be0afc0208031007a03840ad801900de46ec0c3803f124a039c0948431241e01140218984808b024c55340438636341c48f403f804a0ddc01f806506ea1d941c2403f81ce4282018c0e7025200ac90680568057009401586fd0106033c1ec807b025216fc8b78f4b008e039c092402b81ce005c0948ee280470094073814f029a02fc67040178252005c0738fbd0036039c01b401b81ce006a00bc0e7002e006e094905c802f005c07381292079005e09480e7002e06e412b811500e2006a00bc11500e2039c00b92910252006e02b8f6712d5005e012801300aa01dc3be917d002e01c40738129214e015c3758295039248c200bc4910b6e0412009c12901ce4242000c1290002020c2f580e7004205d402b4011a6420c6c685400b804e00448ee91050886003a004c1b7000a033c2ba856f0012005c00583790e1641d400d81b1002617ea00dc057000a08fc18685790aea15bc0db801b0fe200ac0258067043a031a00dc2bf10b648d44eb84ef0cc5005e05980a300d100260db8005019e1c4c00482c1057e08fc14a8031002e06a406b801b0eaa00f402f82610cbe47740948056803706a438985790aea19f40458109061e222c8ee80511492008a00bc031036e001406780090e2615e42ba908f0362006c00b875503ca022c18786e9074100c600287130062423c00d87550cfa1f6a018c87d0dd2435200dc16111d5001601280050252006c0ae80d506f2015c2cd81b7006224b438a83f5007e1bf4021403f804e059401f892b12c201ac03a802280870014094801b004a057406a81b700ae166c01885df00861c2c4968715008201cc02280a500a61bbc09b8d1b00d60a74467827503c6035c0a9404580ae1b8c92686ef021a47d491b925d0135010e05780ec80630014094801b004a057402b80d50b3600c201ec161236900ae0db80b308460022009c1b7034d0016020801b025200940738043000a40f41fe8127101a45f4822903901b616747a9400581b6001400980250252006c0738043007a00ac3188f5520c6416419e905c807b322463d89eb167a040c7e682270f5230343ce8149007900ae03d80d707c60ddc4ac81b71b7e06b401581bb01860504385863f051a0a2405780a901f2228409c4043804a0314073807d01c205ac1fa892d006306dc42f4013836e039c00d801300fa04a400080c5003a0384907816a802704a4000807301c2006c07383e306ee25640b2800501b601ec009803100a627f427584750272056405c4031803606dc07383e312b20ddc070816501b601ec009870b000a010c275847501e604e405c82df0c02016c2e484b70c6221d411785770e7a4574027803101c607a4113895e808705944fe401382ca001c07680e50ae604440a3873b0ea9001603a804100c606dc00d804701ce036c01283d706ee02fc077810f000a010c23a8012808704dc0308042800b036c0db801b008e018c039802501de0ddc0878db107ae038402080e7241a00dc25b8087057e014c00282d305be011443185710c16021402e84b7063e03fc026802c808b014c0fe8044800b01d405f8053036e36c41eb8005222e01161bf8044821f0ccc09740ff981a033464440ef80c60ddc0738150800b001483a8d230e15029e1258c0880df0c1c17c8c1880c7009400d80e7008e04a41f1404781ce01f4031804701b6043c2df833301fd018e2cb92e8808f)) (q (ReplayFast.packedGroup 5 0x2904283401180060094073808308220a9c0748add016a058c42680108017023c001400580060c6c17c8e1f004a00140b1800302ca00040fd85091c2e00243ef84cf07e231ca004c87100050016007800305f2014c18d800103f6231401780051e664c8434b80df179100160018f3306362f6464182a911b201e45a44003800601044f080090a0a040c344809513ed000e00f8009008227842828001000e07ec8f1857d003227da000c00100e6001460c80030c16295c2af4005800201cc02089c10016009400280530006001c0008073002e11645fd8ba51546301408482b707321e6c0968012802f01cc00180e7000a014c012816300320a7c30d80070002302455483030f462e9c084865f00360e643638a37096e020c07a80b680171c5c000839c800b00040398c0d0032000403980050016029c006c11d0206041a005c001001301cc02089c0800b00040398041000a014c4e14005800201cc0028053180d001608e8019000e1c5c000807300520bdc55440018002014c0008019000618840208023004a003c0b1816505f201cc18d88710d2e02ec3ef85291e66163c3578c73006a2f2431a847311b202d40878b348003000c3058001012a007c18d80dd0029000600080030c160be40398041001a1b5407f8d07009220044fb40018002038400540018006182c03980410eaa00140048001055e107c4a7855f002b1a5c64d4005802e0014001860b0029005e012816302ca000c039804101ce15bc389847301b20354010839b0eaa007401c86ef01e1002e01281630006182c03980e7010601fc3aa802702ce13ac00b83e3002a002c0024027804a020c0b181650006182c1e18e4d000a005652e855d14dd000e0948002801b0be4039804100760464709879b0f4a432c441924f194a0a1c6514009856a0002001c02500120de41b4802700e6010407380030056040c282800d1a6610c4935813907de27045fd8527006200b4606801500e601044e090cb099e45c460d80ab174900c60398041138214140818817103a432c3d28fcd056e4a5c58b8aa3202600ba016c46b09050056039879b102e384c2ac82f31832224c3328e3c801b0024001802b020600b4282809702aa1e6c44290cb01c200941bb80730082039c4e08c1b08a636447bb8c0d174a04540b780c925ba003400a402d8a0a025c0aa87a5110601cc04a8019183201bc9498c168057000c0398c04801b059420b81a901ed000e020800906d200ac0398003012a003407f402b85f2341c04f4003801e003400c801f00060c6c01786970d6e326a006c041001a008e4f084e113ed00360b282f9004a00241bc807301ce) (q (ReplayFast.packedGroup 2 0x14241f884cf0f361aa4551800712b50016002800900060c6c0398095017500260008003063607ec462802f0016385c35480090fc22b5c0038073001e252400a400f800a0004001831b03f62314017800b1c2e1aa400487df2196493c56b843f012e1fa407d82f9002204f40078073017600940b181650d8a) (ReplayFast.packedGroup 1 0xa01cc6028003001a00140398001012a006460b8c191bae3012000c12902ae0014001800100e607ec5fd8c0d1836)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35895 : (runProg 6 (evenMask 217) (s35895,get4 s35895 0) p35895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h56 h64 h72 h76 h80 h83 h88 h103 h106 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s35895 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,Z7537,(R u1 Z3 1)⟩,⟨(R Z1144 u88 88),Z5317,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1931,(R Z5731 u103 103),Z1931,Z1931⟩,⟨(R u113 Z2714 113),(R Z6484 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z183,Z3878,Z7742,Z183⟩,⟨(R (R Z1382 u19 19) u28 28),Z5430,(R (R Z1382 u19 19) u28 28),(R (R Z1382 u19 19) u28 28)⟩,⟨Z2156,(R (R (R Z5832 u56 56) u103 103) u120 120),Z2156,Z2156⟩,⟨Z2985,(R Z6634 u44 44),Z2985,Z2985⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R Z4540 u56 56) u120 120),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1507 29),Z5520,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2334 45),Z6032,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3098,(R Z6948 u28 28),Z3098,Z3098⟩⟩,⟨⟨Z908,Z5216,Z908,Z908⟩,⟨(R Z1760 u106 106),(R (R (R Z5628 u56 56) u103 103) u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2522,(R Z6208 u44 44),Z2522,Z2522⟩,⟨Z3353,(R Z7238 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R (R Z7634 u28 28) u88 88),(R u65 Z32 65)⟩,⟨(R Z1198 u88 88),(R Z5345 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1964,(R Z5753 u103 103),Z1964,Z1964⟩,⟨Z2777,(R Z6520 u28 28),Z2777,Z2777⟩⟩,⟨⟨(R u14 Z267 14),(R Z4224 u103 103),(R Z7798 u44 44),(R u14 Z267 14)⟩,⟨(R u83 Z1406 83),Z5458,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2223,(R (R Z5853 u56 56) u120 120),Z2223,Z2223⟩,⟨Z3018,Z6678,Z3018,Z3018⟩⟩,⟨⟨Z525,(R Z4596 u106 106),Z525,Z525⟩,⟨(R u29 Z1565 29),(R (R Z5555 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2394 45),Z6072,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3195 128),Z7003,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u83 Z969 83),(R (R Z5243 u56 56) u120 120),(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1815,Z5657,Z1815,Z1815⟩,⟨(R u113 Z2554 113),Z6258,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3455,Z7311,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R Z7662 u88 88),(R u65 Z66 65)⟩,⟨(R u93 Z1292 93),(R (R Z5378 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1990,(R (R Z5783 u56 56) u120 120),Z1990,Z1990⟩,⟨(R Z2810 u56 56),Z6558,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4297 u56 56) u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1465 u76 76),Z5478,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2285,Z5956,Z2285,Z2285⟩,⟨Z3042,(R Z6821 u88 88),Z3042,Z3042⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R Z4659 u56 56) u106 106) u120 120),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1606,Z5576,Z1606,Z1606⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6122 u88 88),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3293 128),Z7087,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u83 Z1017 83),(R (R Z5264 u56 56) u120 120),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1847,(R Z5684 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6364,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3545,(R Z7379 u44 44),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3830,(R Z7707 u28 28),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1346,(R Z5402 u106 106),Z1346,Z1346⟩,⟨(R u72 Z2069 72),(R (R Z5803 u56 56) u120 120),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u113 Z2939 113),Z6594,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4368,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1491 93),Z5497,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z5998,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3082,Z6851,Z3082,Z3082⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4713 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5601 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2498 49),Z6158,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3318,(R Z7145 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5294 u56 56) u106 106) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,Z5711,Z1864,Z1864⟩,⟨Z2663,(R (R Z6450 u28 28) u88 88),Z2663,Z2663⟩,⟨Z3615,(R (R Z7515 u28 28) u44 44),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3680,Z7542,(R u1 Z10 1)⟩,⟨Z1148,Z5321,Z1148,Z1148⟩,⟨Z1940,(R Z5737 u106 106),Z1940,Z1940⟩,⟨Z2731,(R Z6496 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z195 1),Z3882,(R Z7748 u44 44),(R u1 Z195 1)⟩,⟨(R u83 Z1388 83),Z5438,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R Z2162 u44 44),(R (R (R Z5839 u56 56) u106 106) u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2994,(R Z6644 u44 44),Z2994,Z2994⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4556,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1527 93),Z5526,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6040,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6952 u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z924,Z5223,Z924,Z924⟩,⟨Z1765,(R (R Z5639 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6216,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3373,(R Z7242 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,(R (R Z7638 u28 28) u88 88),(R u1 Z37 1)⟩,⟨Z1212,(R Z5355 u103 103),Z1212,Z1212⟩,⟨Z1969,(R Z5767 u103 103),Z1969,Z1969⟩,⟨(R Z2781 u120 120),Z6534,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z283,Z4248,Z7803,Z283⟩,⟨Z1443,Z5463,Z1443,Z1443⟩,⟨Z2230,(R (R Z5863 u56 56) u120 120),Z2230,Z2230⟩,⟨Z3026,Z6690,Z3026,Z3026⟩⟩,⟨⟨Z554,Z4616,Z554,Z554⟩,⟨(R u29 Z1569 29),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2398 45),Z6080,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3209,(R Z7017 u44 44),Z3209,Z3209⟩⟩,⟨⟨(R u83 Z979 83),Z5249,(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1821,(R Z5664 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R Z6268 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3462,(R (R Z7332 u28 28) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R (R Z7670 u44 44) u88 88),(R u65 Z70 65)⟩,⟨Z1307,Z5384,Z1307,Z1307⟩,⟨Z2001,Z5787,Z2001,Z2001⟩,⟨(R Z2835 u120 120),Z6570,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u72 Z331 72),Z4316,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1473 29),(R Z5482 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2293 u76 76),Z5964,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3046,(R Z6831 u28 28),Z3046,Z3046⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z4671 u106 106),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5582 u56 56) u120 120),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u80 Z2476 80),Z6132,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u128 Z3300 128),Z7091,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u83 Z1024 83),(R Z5277 u103 103),(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1851,(R (R (R Z5689 u56 56) u106 106) u120 120),Z1851,Z1851⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6372,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3551,(R Z7502 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3850,(R (R Z7715 u28 28) u44 44),(R u65 Z127 65)⟩,⟨Z1350,Z5410,Z1350,Z1350⟩,⟨Z2083,Z5808,Z2083,Z2083⟩,⟨Z2952,Z6606,Z2952,Z2952⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4436,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1495 93),Z5501,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),(R Z6004 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3086,(R Z6864 u44 44),Z3086,Z3086⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4732,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1712,Z5607,Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z6178,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3323,Z7179,Z3323,Z3323⟩⟩,⟨⟨Z1101,Z5298,Z1101,Z1101⟩,⟨Z1868,Z5719,Z1868,Z1868⟩,⟨Z2670,(R Z6458 u88 88),Z2670,Z2670⟩,⟨Z3620,Z7522,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R Z7547 u44 44),(R u65 Z20 65)⟩,⟨(R Z1170 u19 19),Z5325,(R Z1170 u19 19),(R Z1170 u19 19)⟩,⟨Z1948,(R (R Z5743 u56 56) u120 120),Z1948,Z1948⟩,⟨Z2751,(R Z6504 u28 28),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R Z7769 u44 44),(R u65 Z232 65)⟩,⟨Z1393,Z5445,Z1393,Z1393⟩,⟨Z2209,(R (R (R Z5843 u56 56) u106 106) u120 120),Z2209,Z2209⟩,⟨(R Z2998 u106 106),Z6656,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4564 u106 106),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1535 93),Z5531,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),(R Z6056 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6975 u44 44) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z929,Z5233,Z929,Z929⟩,⟨Z1786,Z5645,Z1786,Z1786⟩,⟨(R u49 Z2530 49),Z6226,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3384,Z7252,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R Z7644 u88 88),(R u1 Z41 1)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5362,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z1974,(R Z5772 u106 106),Z1974,Z1974⟩,⟨Z2785,(R Z6542 u44 44),Z2785,Z2785⟩⟩,⟨⟨Z292,Z4257,(R Z7821 u44 44),Z292⟩,⟨Z1450,Z5467,Z1450,Z1450⟩,⟨Z2236,Z5867,Z2236,Z2236⟩,⟨Z3031,(R Z6757 u44 44),Z3031,Z3031⟩⟩,⟨⟨Z558,(R Z4632 u103 103),Z558,Z558⟩,⟨(R u93 Z1583 93),(R Z5566 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2421 109),Z6088,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3232 u64 64),(R Z7042 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R (R Z5254 u56 56) u120 120),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨Z1828,(R Z5672 u103 103),Z1828,Z1828⟩,⟨(R u49 Z2577 49),Z6278,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3488,(R (R Z7346 u28 28) u44 44),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R (R Z7690 u28 28) u44 44),(R u1 Z89 1)⟩,⟨(R Z1330 u28 28),Z5388,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2032,(R Z5793 u103 103),Z2032,Z2032⟩,⟨(R Z2839 u103 103),Z6578,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z343,Z4333,Z343,Z343⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5487 u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2300 45),(R Z5982 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3050,Z6839,Z3050,Z3050⟩⟩,⟨⟨(R u14 Z689 14),Z4684,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u80 Z1644 80),Z5587,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6140,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 Z3309 128),(R Z7110 u88 88),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨Z1031,Z5282,Z1031,Z1031⟩,⟨Z1855,(R (R Z5694 u56 56) u120 120),Z1855,Z1855⟩,⟨Z2648,Z6380,Z2648,Z2648⟩,⟨Z3572,(R Z7506 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3860,(R Z7721 u28 28),Z141⟩,⟨Z1355,(R (R Z5414 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2107,(R (R Z5817 u103 103) u106 106),Z2107,Z2107⟩,⟨Z2965,Z6614,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),Z4463,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1499 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z6012,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3090 128),Z6876,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5200 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z5615,Z1735,Z1735⟩,⟨(R u113 Z2509 113),(R Z6192 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3331,(R Z7204 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z1111,Z5304,Z1111,Z1111⟩,⟨(R u45 Z1873 45),Z5723,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2677 u120 120),(R (R Z6466 u44 44) u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3639,Z7527,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,Z7553,(R u65 Z25 65)⟩,⟨(R u83 Z1187 83),Z5335,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z1960,(R (R Z5748 u56 56) u120 120),Z1960,Z1960⟩,⟨(R Z2757 u56 56),(R Z6512 u28 28),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u14 Z255 14),Z4196,(R Z7778 u44 44),(R u14 Z255 14)⟩,⟨(R u83 Z1400 83),Z5452,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2219,(R (R (R Z5847 u56 56) u106 106) u120 120),Z2219,Z2219⟩,⟨Z3006,Z6664,Z3006,Z3006⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z4576 u56 56) u120 120),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1555 29),Z5539,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2384 45),Z6064,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3176,Z6992,Z3176,Z3176⟩⟩,⟨⟨(R Z933 u81 81),(R Z5239 u103 103),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1799,(R (R Z5649 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2550 113),(R Z6250 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3434,Z7285,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R (R Z7653 u44 44) u88 88),(R u65 Z62 65)⟩,⟨Z1278,Z5373,Z1278,Z1278⟩,⟨Z1984,(R (R Z5779 u56 56) u120 120),Z1984,Z1984⟩,⟨Z2805,Z6550,Z2805,Z2805⟩⟩,⟨⟨Z317,Z4280,Z7846,Z317⟩,⟨(R Z1460 u76 76),(R Z5474 u106 106),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2240,Z5879,Z2240,Z2240⟩,⟨Z3035,Z6798,Z3035,Z3035⟩⟩,⟨⟨(R Z562 u76 76),(R Z4648 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1593 93),(R Z5570 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6102,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u128 Z3242 128),(R Z7083 u88 88),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z1001,Z5258,Z1001,Z1001⟩,⟨Z1837,(R (R Z5676 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R Z6356 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3496,Z7357,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3821,(R (R Z7698 u28 28) u44 44),(R u1 Z101 1)⟩,⟨Z1341,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1341,Z1341⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5797 u106 106),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u113 Z2921 113),Z6586,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z383 72),Z4348,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1487 93),(R Z5492 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),Z5990,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),Z6843,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4696 u56 56) u120 120),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5593,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2493 49),Z6150,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R Z7130 u44 44),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,(R (R Z5703 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2652,Z6388,Z2652,Z2652⟩,⟨Z3591,(R Z7510 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3873,(R Z7734 u44 44),(R u72 Z173 72)⟩,⟨Z1359,(R Z5424 u106 106),Z1359,Z1359⟩,⟨(R Z2133 u106 106),(R (R Z5822 u103 103) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2973,Z6622,Z2973,Z2973⟩⟩,⟨⟨Z455,Z4516,Z455,Z455⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5515,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2330 45),Z6020,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3094,Z6907,Z3094,Z3094⟩⟩,⟨⟨Z894,Z5206,Z894,Z894⟩,⟨Z1751,Z5620,Z1751,Z1751⟩,⟨(R u113 Z2515 113),Z6200,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3339,(R Z7208 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z1139,Z5311,Z1139,Z1139⟩,⟨(R u109 Z1917 109),(R Z5727 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2682 49),(R Z6476 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3645,Z7533,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R Z7539 u44 44),(R u1 Z4 1)⟩,⟨(R Z1145 u88 88),Z5318,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1934,(R Z5733 u106 106),Z1934,Z1934⟩,⟨(R u113 Z2719 113),(R Z6486 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3879,Z7743,(R u72 Z186 72)⟩,⟨(R Z1383 u28 28),Z5434,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2158 u44 44),(R (R (R Z5833 u56 56) u103 103) u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2987,(R Z6636 u44 44),Z2987,Z2987⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4547,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5523,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2335 45),Z6034,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3102,Z6949,Z3102,Z3102⟩⟩,⟨⟨Z920,Z5217,Z920,Z920⟩,⟨Z1761,(R Z5631 u103 103),Z1761,Z1761⟩,⟨(R u49 Z2523 49),Z6210,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3357,(R Z7239 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3722,(R (R Z7635 u28 28) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨Z1202,(R (R Z5348 u56 56) u120 120),Z1202,Z1202⟩,⟨Z1966,(R (R Z5757 u56 56) u120 120),Z1966,Z1966⟩,⟨Z2778,(R Z6524 u28 28),Z2778,Z2778⟩⟩,⟨⟨(R Z270 u8 8),(R Z4228 u106 106),(R Z7799 u44 44),(R Z270 u8 8)⟩,⟨Z1409,(R (R Z5460 u56 56) u120 120),Z1409,Z1409⟩,⟨Z2224,(R (R Z5857 u56 56) u120 120),Z2224,Z2224⟩,⟨Z3021,Z6680,Z3021,Z3021⟩⟩,⟨⟨Z531,Z4604,Z531,Z531⟩,⟨(R u29 Z1566 29),Z5558,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2395 45),(R Z6074 u44 44),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3196 128),(R Z7009 u44 44),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u83 Z970 83),Z5246,(R u83 Z970 83),(R u83 Z970 83)⟩,⟨(R Z1817 u103 103),Z5658,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2555 113),Z6260,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3456,Z7312,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R Z7663 u88 88),(R u65 Z67 65)⟩,⟨(R u93 Z1293 93),Z5379,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1995,(R (R Z5784 u56 56) u120 120),Z1995,Z1995⟩,⟨Z2828,Z6560,Z2828,Z2828⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4300 u56 56) u120 120),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u29 Z1468 29),Z5479,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5958,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3043,(R (R Z6822 u44 44) u88 88),Z3043,Z3043⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R Z4660 u56 56) u106 106) u120 120),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5577 u56 56) u120 120),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u80 Z2470 80),(R Z6126 u28 28),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u128 Z3294 128),(R Z7088 u44 44),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u83 Z1018 83),Z5265,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1848,(R Z5685 u103 103),Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z6366,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3546,(R Z7380 u44 44),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R (R Z7712 u28 28) u44 44),(R u65 Z118 65)⟩,⟨Z1347,Z5403,Z1347,Z1347⟩,⟨(R u72 Z2071 72),Z5804,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2942,Z6596,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4408 u56 56) u120 120),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1492 93),Z5498,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),Z6000,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 Z3083 128),(R Z6856 u44 44),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4716 u56 56) u120 120),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5602,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2499 49),Z6160,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3319,(R Z7152 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5295 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1865,Z5712,Z1865,Z1865⟩,⟨Z2664,(R (R Z6452 u28 28) u88 88),Z2664,Z2664⟩,⟨Z3616,(R Z7516 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3684,Z7543,(R u1 Z11 1)⟩,⟨Z1158,Z5322,Z1158,Z1158⟩,⟨Z1941,Z5738,Z1941,Z1941⟩,⟨Z2734,(R Z6498 u28 28),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z201 1),Z3883,(R Z7749 u44 44),(R u1 Z201 1)⟩,⟨Z1390,(R (R Z5439 u56 56) u120 120),Z1390,Z1390⟩,⟨Z2189,(R Z5840 u106 106),Z2189,Z2189⟩,⟨(R Z2995 u106 106),(R Z6646 u44 44),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4557 u103 103),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1528 93),Z5527,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6046,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6953,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z926,(R Z5228 u106 106),Z926,Z926⟩,⟨Z1770,Z5642,Z1770,Z1770⟩,⟨(R u49 Z2527 49),Z6218,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3375,(R Z7243 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R (R Z7640 u28 28) u88 88),(R u1 Z38 1)⟩,⟨(R Z1222 u8 8),(R Z5356 u106 106),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1971,(R Z5768 u106 106),Z1971,Z1971⟩,⟨(R Z2782 u120 120),Z6536,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z285 72),Z4251,Z7810,(R u72 Z285 72)⟩,⟨Z1444,Z5464,Z1444,Z1444⟩,⟨Z2232,(R (R Z5864 u56 56) u120 120),Z2232,Z2232⟩,⟨Z3028,Z6694,Z3028,Z3028⟩⟩,⟨⟨Z555,Z4620,Z555,Z555⟩,⟨(R u93 Z1580 93),(R Z5563 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2409 109),Z6082,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3211,Z7029,Z3211,Z3211⟩⟩,⟨⟨(R u83 Z980 83),(R Z5251 u106 106),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1822,Z5667,Z1822,Z1822⟩,⟨Z2574,Z6270,Z2574,Z2574⟩,⟨Z3463,(R (R Z7336 u44 44) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R (R Z7671 u44 44) u88 88),(R u65 Z71 65)⟩,⟨Z1316,Z5385,Z1316,Z1316⟩,⟨Z2003,(R (R Z5789 u103 103) u106 106),Z2003,Z2003⟩,⟨(R (R Z2836 u103 103) u120 120),Z6572,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z332 72),Z4320,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1474 29),(R Z5483 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5966,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3047,(R (R Z6832 u28 28) u44 44),Z3047,Z3047⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4676,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5583 u56 56) u120 120),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6134,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3302 128),Z7092,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R u83 Z1025 83),(R Z5278 u106 106),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1852,(R Z5691 u106 106),Z1852,Z1852⟩,⟨(R u113 (R u83 Z2617 83) 113),(R Z6374 u44 44),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3559,(R Z7503 u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3854,(R (R Z7716 u28 28) u44 44),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1351,Z5411,Z1351,Z1351⟩,⟨(R u45 Z2084 45),(R (R Z5811 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2958,Z6608,Z2958,Z2958⟩⟩,⟨⟨(R u1 Z408 1),Z4452,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1496 93),Z5502,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),Z6006,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3087,(R Z6865 u44 44),Z3087,Z3087⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5193,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1723,Z5608,Z1723,Z1723⟩,⟨(R u113 Z2506 113),Z6180,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3325,Z7180,Z3325,Z3325⟩⟩,⟨⟨Z1105,(R (R Z5299 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1869,Z5720,Z1869,Z1869⟩,⟨Z2674,(R Z6460 u88 88),Z2674,Z2674⟩,⟨Z3632,Z7523,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R Z7548 u44 44),(R u65 Z21 65)⟩,⟨(R Z1171 u19 19),Z5326,(R Z1171 u19 19),(R Z1171 u19 19)⟩,⟨Z1951,Z5744,Z1951,Z1951⟩,⟨Z2754,(R (R Z6506 u28 28) u44 44),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z239 65),Z3910,Z7770,(R u65 Z239 65)⟩,⟨(R u83 Z1394 83),(R Z5446 u103 103),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R Z2211 u44 44),(R Z5844 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2999,Z6658,Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4565,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R Z1552 u78 78),(R Z5535 u106 106),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z6058 u28 28),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6982 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z930 u81 81),Z5234,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1787,Z5646,Z1787,Z1787⟩,⟨(R u49 Z2531 49),Z6238,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3385,(R Z7258 u44 44),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R (R Z7645 u44 44) u88 88),(R u1 Z42 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5363,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z1975,(R Z5773 u106 106),Z1975,Z1975⟩,⟨(R Z2786 u120 120),(R Z6544 u44 44),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4265,(R Z7825 u44 44),(R Z298 u78 78)⟩,⟨Z1452,(R (R Z5469 u56 56) u120 120),Z1452,Z1452⟩,⟨Z2237,(R (R Z5869 u56 56) u120 120),Z2237,Z2237⟩,⟨Z3032,(R Z6772 u44 44),Z3032,Z3032⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4636 u56 56) u103 103) u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1590 93),(R Z5567 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2424 109),Z6090,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3234 u64 64),Z7054,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u83 (R Z986 u81 81) 83),Z5255,(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨Z1830,(R Z5673 u106 106),Z1830,Z1830⟩,⟨(R u49 Z2578 49),Z6280,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3489,(R Z7347 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,(R Z7691 u28 28),(R u1 Z90 1)⟩,⟨(R Z1333 u28 28),Z5389,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2035,(R Z5794 u103 103),Z2035,Z2035⟩,⟨Z2893,Z6580,Z2893,Z2893⟩⟩,⟨⟨(R Z352 u103 103),Z4336,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1484 93),(R Z5488 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),(R Z5984 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3051,Z6840,Z3051,Z3051⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4687,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u128 Z1645 128),Z5588,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6142 u44 44),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 (R Z3311 u120 120) 128),(R (R Z7111 u44 44) u88 88),(R u128 (R Z3311 u120 120) 128),(R u128 (R Z3311 u120 120) 128)⟩⟩,⟨⟨Z1035,Z5283,Z1035,Z1035⟩,⟨Z1856,Z5697,Z1856,Z1856⟩,⟨(R Z2649 u56 56),Z6382,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3575,(R Z7507 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3861,(R Z7724 u28 28),(R u12 Z149 12)⟩,⟨Z1356,Z5418,Z1356,Z1356⟩,⟨(R u109 Z2121 109),(R (R (R (R Z5819 u56 56) u103 103) u106 106) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2967,Z6616,Z2967,Z2967⟩⟩,⟨⟨(R u65 Z441 65),Z4465,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1500,Z5508,Z1500,Z1500⟩,⟨(R u109 Z2326 109),Z6014,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3091 128),Z6887,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5201 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1736,(R Z5617 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2511 113),Z6194,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3333,Z7205,Z3333,Z3333⟩⟩,⟨⟨Z1114,(R (R Z5307 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1894,Z5724,Z1894,Z1894⟩,⟨Z2678,(R (R Z6468 u44 44) u88 88),Z2678,Z2678⟩,⟨Z3641,Z7529,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,Z7555,(R u65 Z27 65)⟩,⟨(R u83 Z1191 83),(R (R Z5336 u56 56) u120 120),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1961,(R (R Z5749 u56 56) u120 120),Z1961,Z1961⟩,⟨Z2768,(R Z6514 u28 28),Z2768,Z2768⟩⟩,⟨⟨(R u14 Z256 14),Z4216,(R Z7779 u44 44),(R u14 Z256 14)⟩,⟨(R u83 Z1401 83),Z5453,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2220,(R (R (R Z5848 u56 56) u106 106) u120 120),Z2220,Z2220⟩,⟨Z3007,Z6666,Z3007,Z3007⟩⟩,⟨⟨(R u12 Z518 12),Z4584,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1556 29),(R (R Z5547 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),Z6066,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3179 u64 64),Z6993,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z934 u81 81),(R Z5240 u106 106),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1800,Z5652,Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R Z6252 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3451,(R Z7308 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R Z7654 u88 88),(R u65 Z63 65)⟩,⟨(R u93 Z1281 93),(R Z5374 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1986,Z5780,Z1986,Z1986⟩,⟨Z2807,Z6552,Z2807,Z2807⟩⟩,⟨⟨Z318,(R Z4281 u103 103),Z318,Z318⟩,⟨(R Z1462 u76 76),Z5475,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2241,Z5899,Z2241,Z2241⟩,⟨Z3037,(R (R Z6818 u28 28) u88 88),Z3037,Z3037⟩⟩,⟨⟨(R Z563 u76 76),(R Z4652 u106 106),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1594 93),(R Z5571 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6106,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3245 128),(R Z7084 u28 28),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z1002,Z5259,Z1002,Z1002⟩,⟨(R Z1844 u44 44),Z5678,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2603 113),(R Z6358 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3528,(R Z7363 u44 44),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R Z7699 u28 28),(R u1 Z103 1)⟩,⟨Z1342,(R Z5398 u106 106),Z1342,Z1342⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R (R Z5798 u56 56) u106 106) u120 120),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u113 Z2927 113),Z6588,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4352,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1488 93),(R Z5493 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z5992,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z6848,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z724,Z4700,Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5594 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2494 49),Z6152,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u128 (R Z3315 u120 120) 128),Z7131,(R u128 (R Z3315 u120 120) 128),(R u128 (R Z3315 u120 120) 128)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5289 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1861,(R (R Z5704 u56 56) u120 120),Z1861,Z1861⟩,⟨(R Z2653 u56 56),Z6390,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3595,(R Z7512 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3874,Z7735,(R u72 Z174 72)⟩,⟨Z1360,(R (R Z5427 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2144,(R (R (R Z5824 u56 56) u103 103) u120 120),Z2144,Z2144⟩,⟨Z2976,Z6624,Z2976,Z2976⟩⟩,⟨⟨Z459,Z4520,Z459,Z459⟩,⟨(R u29 Z1504 29),Z5516,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),Z6022,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3095 128),Z6918,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z904,Z5207,Z904,Z904⟩,⟨Z1754,(R (R Z5621 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2516 113),Z6202,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3341,(R (R Z7227 u28 28) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z1140,Z5312,Z1140,Z1140⟩,⟨(R Z1920 u103 103),(R (R (R Z5728 u56 56) u103 103) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2687 49),(R Z6478 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3647,Z7534,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,Z7540,(R u1 Z6 1)⟩,⟨Z1146,(R Z5319 u103 103),Z1146,Z1146⟩,⟨Z1936,(R (R (R Z5734 u56 56) u106 106) u120 120),Z1936,Z1936⟩,⟨(R u113 Z2720 113),(R Z6488 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3880,Z7744,(R Z191 u76 76)⟩,⟨(R (R Z1384 u19 19) u28 28),(R Z5435 u103 103),(R (R Z1384 u19 19) u28 28),(R (R Z1384 u19 19) u28 28)⟩,⟨(R Z2159 u44 44),(R (R (R Z5834 u56 56) u103 103) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2990,(R Z6638 u44 44),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z475 12),Z4548,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1509 29),(R Z5524 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6036,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3105,Z6950,Z3105,Z3105⟩⟩,⟨⟨Z921,(R (R Z5218 u56 56) u120 120),Z921,Z921⟩,⟨(R Z1762 u106 106),(R Z5633 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2524 49),Z6212,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R Z7240 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R (R (R Z7636 u28 28) u44 44) u88 88),Z35⟩,⟨Z1203,Z5353,Z1203,Z1203⟩,⟨Z1967,(R Z5762 u103 103),Z1967,Z1967⟩,⟨Z2779,(R Z6526 u28 28),Z2779,Z2779⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4240 u56 56) u120 120),(R Z7800 u44 44),(R u72 Z276 72)⟩,⟨Z1440,Z5461,Z1440,Z1440⟩,⟨Z2225,(R (R Z5858 u56 56) u120 120),Z2225,Z2225⟩,⟨Z3023,Z6682,Z3023,Z3023⟩⟩,⟨⟨Z550,(R (R Z4608 u56 56) u120 120),Z550,Z550⟩,⟨(R u29 Z1567 29),(R (R Z5559 u103 103) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2396 45),(R Z6076 u44 44),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 Z3198 128),Z7011,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u83 Z971 83),Z5247,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1818,(R (R Z5659 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2556 113),Z6262,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3458,(R Z7313 u44 44),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R (R Z7667 u44 44) u88 88),(R u65 Z68 65)⟩,⟨(R u93 Z1299 93),Z5381,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1996,(R (R Z5785 u56 56) u120 120),Z1996,Z1996⟩,⟨Z2831,Z6562,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z328 72),Z4304,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1469 29),Z5480,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5960,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3044,(R Z6823 u88 88),Z3044,Z3044⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z4664 u106 106),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5578,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6128 u28 28),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3296 128),Z7089,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R u83 Z1019 83),Z5272,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1849,(R Z5686 u103 103),Z1849,Z1849⟩,⟨(R u113 (R u83 Z2614 83) 113),Z6368,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,⟨Z3547,Z7390,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3843,(R (R Z7713 u28 28) u44 44),(R u65 Z125 65)⟩,⟨Z1348,(R (R Z5404 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u72 Z2074 72),Z5805,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2946,(R Z6602 u44 44),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4417,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1493 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),(R Z6002 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3084 128),Z6857,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4720 u56 56) u120 120),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5603,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2501 49),Z6162,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3320,(R Z7154 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R Z1091 u81 81),(R Z5296 u106 106),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1866,(R (R Z5713 u56 56) u120 120),Z1866,Z1866⟩,⟨Z2668,(R Z6454 u88 88),Z2668,Z2668⟩,⟨Z3618,(R Z7517 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,Z7544,(R u1 Z18 1)⟩,⟨Z1164,(R (R Z5323 u56 56) u120 120),Z1164,Z1164⟩,⟨Z1942,(R (R Z5739 u56 56) u120 120),Z1942,Z1942⟩,⟨Z2742,(R Z6500 u28 28),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z221 65),Z3884,(R Z7751 u44 44),(R u65 Z221 65)⟩,⟨(R u83 Z1391 83),Z5441,(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨Z2203,(R Z5841 u106 106),Z2203,Z2203⟩,⟨(R Z2996 u106 106),(R Z6648 u44 44),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4559 u103 103),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1531 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),Z6048,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6957,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z927,Z5229,Z927,Z927⟩,⟨Z1782,(R (R Z5643 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u49 Z2528 49),Z6222,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3378,(R Z7250 u44 44),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R (R Z7641 u28 28) u88 88),(R u1 Z39 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5358,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z1972,(R Z5769 u106 106),Z1972,Z1972⟩,⟨(R Z2783 u120 120),Z6538,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z286 72),Z4255,(R Z7819 u44 44),(R u72 Z286 72)⟩,⟨Z1446,(R Z5465 u103 103),Z1446,Z1446⟩,⟨Z2233,(R (R Z5865 u56 56) u120 120),Z2233,Z2233⟩,⟨Z3029,Z6696,Z3029,Z3029⟩⟩,⟨⟨Z556,(R (R Z4624 u103 103) u106 106),Z556,Z556⟩,⟨(R u93 Z1581 93),(R Z5564 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2411 109),Z6084,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3228,Z7037,Z3228,Z3228⟩⟩,⟨⟨(R u83 (R Z983 u81 81) 83),Z5252,(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨Z1824,(R (R Z5668 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2575,Z6272,Z2575,Z2575⟩,⟨Z3464,(R Z7344 u28 28),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z87,Z3810,(R Z7680 u88 88),Z87⟩,⟨Z1327,(R (R Z5386 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2030,(R Z5790 u103 103),Z2030,Z2030⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6574 u44 44),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z334 72),Z4328,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1476 29),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2297 45),Z5974,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3048,(R Z6833 u28 28),Z3048,Z3048⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4677 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5585,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u128 Z2478 128),Z6136,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨(R u128 Z3303 128),Z7093,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨Z1029,Z5279,Z1029,Z1029⟩,⟨Z1853,(R Z5692 u106 106),Z1853,Z1853⟩,⟨Z2628,(R Z6376 u44 44),Z2628,Z2628⟩,⟨Z3564,(R Z7504 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3855,(R Z7718 u28 28),(R u65 Z129 65)⟩,⟨Z1353,(R (R Z5412 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u45 Z2090 45),(R (R Z5812 u56 56) u120 120),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2959,Z6610,Z2959,Z2959⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4453 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1497 93),(R (R Z5503 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),Z6008,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3088,(R Z6866 u44 44),Z3088,Z3088⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5198,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1733,Z5612,Z1733,Z1733⟩,⟨(R u113 Z2507 113),(R Z6186 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3326,Z7182,Z3326,Z3326⟩⟩,⟨⟨Z1107,Z5302,Z1107,Z1107⟩,⟨Z1870,(R (R Z5721 u56 56) u120 120),Z1870,Z1870⟩,⟨(R Z2675 u120 120),(R Z6462 u88 88),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3633,(R Z7524 u44 44),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3697,(R Z7549 u44 44),(R u65 Z23 65)⟩,⟨(R Z1173 u19 19),Z5330,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z1956,Z5746,Z1956,Z1956⟩,⟨(R Z2755 u56 56),(R (R Z6508 u28 28) u44 44),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z244,(R Z3946 u106 106),Z7771,Z244⟩,⟨(R u83 Z1395 83),(R Z5447 u106 106),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R Z2212 u44 44),(R Z5845 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3004,Z6660,Z3004,Z3004⟩⟩,⟨⟨Z512,Z4572,Z512,Z512⟩,⟨Z1553,Z5537,Z1553,Z1553⟩,⟨Z2382,(R Z6060 u28 28),Z2382,Z2382⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6984 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z931 u81 81),Z5236,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1788,(R (R Z5647 u56 56) u120 120),Z1788,Z1788⟩,⟨(R u49 Z2532 49),(R Z6246 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3432,(R Z7265 u44 44),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R Z7646 u88 88),(R u1 Z44 1)⟩,⟨Z1254,(R (R Z5369 u56 56) u120 120),Z1254,Z1254⟩,⟨Z1976,(R (R Z5775 u56 56) u120 120),Z1976,Z1976⟩,⟨Z2787,Z6546,Z2787,Z2787⟩⟩,⟨⟨Z300,Z4273,Z7835,Z300⟩,⟨Z1454,Z5472,Z1454,Z1454⟩,⟨Z2238,(R (R Z5871 u56 56) u120 120),Z2238,Z2238⟩,⟨Z3033,(R Z6794 u88 88),Z3033,Z3033⟩⟩,⟨⟨(R Z560 u76 76),(R Z4640 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1591 93),(R (R (R Z5568 u56 56) u106 106) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,Z6092,Z2435,Z2435⟩,⟨(R Z3235 u64 64),(R Z7057 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u83 (R Z988 u81 81) 83),Z5256,(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨Z1831,Z5674,Z1831,Z1831⟩,⟨(R u49 Z2587 49),Z6284,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3491,(R Z7348 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R Z7692 u28 28),(R u1 Z92 1)⟩,⟨Z1335,(R Z5391 u103 103),Z1335,Z1335⟩,⟨Z2041,(R Z5795 u103 103),Z2041,Z2041⟩,⟨(R u49 Z2895 49),Z6582,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4340 u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1485 93),(R Z5489 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2304 45),(R Z5986 u28 28),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3052,(R Z6841 u44 44),Z3052,Z3052⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4693 u56 56) u120 120),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5590 u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2490 49),Z6146,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 (R Z3312 u120 120) 128),(R (R Z7121 u28 28) u44 44),(R u128 (R Z3312 u120 120) 128),(R u128 (R Z3312 u120 120) 128)⟩⟩,⟨⟨(R Z1041 u88 88),(R (R Z5285 u103 103) u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1858,(R (R Z5698 u56 56) u120 120),Z1858,Z1858⟩,⟨(R Z2650 u56 56),Z6384,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3578,(R Z7508 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3866,(R Z7725 u28 28),(R u12 Z161 12)⟩,⟨Z1357,Z5419,Z1357,Z1357⟩,⟨(R u109 Z2122 109),(R (R Z5820 u103 103) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2968,Z6618,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4500 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1501 29),(R Z5513 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),Z6016,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3092,(R Z6905 u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5203,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1737,(R Z5618 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2512 113),Z6196,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3335,Z7206,Z3335,Z3335⟩⟩,⟨⟨Z1117,(R (R Z5308 u56 56) u120 120),Z1117,Z1117⟩,⟨(R u109 Z1905 109),(R (R Z5725 u103 103) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2679 u120 120),(R Z6470 u88 88),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3642,Z7531,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,Z7559,(R u65 Z28 65)⟩,⟨(R u83 Z1192 83),Z5339,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z1962,Z5751,Z1962,Z1962⟩,⟨Z2769,(R Z6516 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u14 Z264 14),Z4220,Z7789,(R u14 Z264 14)⟩,⟨(R u83 Z1403 83),Z5455,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2221,(R (R (R Z5849 u56 56) u106 106) u120 120),Z2221,Z2221⟩,⟨Z3009,Z6674,Z3009,Z3009⟩⟩,⟨⟨(R u12 Z519 12),(R Z4592 u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1557 29),(R Z5551 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),Z6068,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3181 u64 64),(R Z6994 u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u83 Z967 83),Z5241,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R Z1813 u103 103),Z5653,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2552 113),Z6254,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3452,(R Z7309 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R (R Z7660 u44 44) u88 88),(R u65 Z64 65)⟩,⟨(R u93 Z1286 93),(R Z5375 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1987,Z5781,Z1987,Z1987⟩,⟨(R Z2808 u56 56),Z6554,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z320,(R Z4284 u103 103),Z320,Z320⟩,⟨(R Z1463 u76 76),Z5476,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2273,Z5919,Z2273,Z2273⟩,⟨Z3038,(R Z6819 u88 88),Z3038,Z3038⟩⟩,⟨⟨Z564,(R Z4656 u106 106),Z564,Z564⟩,⟨(R u93 Z1595 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6114,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3263,Z7085,Z3263,Z3263⟩⟩,⟨⟨Z1005,Z5262,Z1005,Z1005⟩,⟨Z1845,(R (R Z5680 u103 103) u106 106),Z1845,Z1845⟩,⟨(R u113 Z2604 113),(R Z6360 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3536,(R Z7370 u44 44),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3824,(R (R Z7705 u28 28) u44 44),(R u65 Z115 65)⟩,⟨Z1344,(R (R (R Z5399 u56 56) u106 106) u120 120),Z1344,Z1344⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5800 u106 106),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u113 Z2933 113),Z6590,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4356 u56 56) u120 120),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1489 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z5994,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3079 128),(R Z6849 u44 44),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4709 u56 56) u120 120),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5597,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2495 49),Z6154,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u128 (R Z3316 u120 120) 128),(R Z7138 u44 44),(R u128 (R Z3316 u120 120) 128),(R u128 (R Z3316 u120 120) 128)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5290 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1862,Z5707,Z1862,Z1862⟩,⟨(R Z2654 u56 56),Z6394,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3613,(R Z7513 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3875,Z7736,(R u72 Z179 72)⟩,⟨Z1376,Z5428,Z1376,Z1376⟩,⟨Z2145,(R Z5827 u103 103),Z2145,Z2145⟩,⟨Z2979,(R Z6630 u44 44),Z2979,Z2979⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4528 u106 106),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1505 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),Z6024,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3096 128),(R Z6925 u44 44),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z906,Z5209,Z906,Z906⟩,⟨Z1757,(R (R Z5625 u103 103) u106 106),Z1757,Z1757⟩,⟨(R u113 Z2518 113),Z6204,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3351,(R (R Z7231 u44 44) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z1142 u88 88),Z5313,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1924,(R Z5729 u103 103),Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z6480 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3649,Z7535,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,Z7541,(R u1 Z8 1)⟩,⟨(R Z1147 u88 88),(R Z5320 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1937,(R Z5735 u106 106),Z1937,Z1937⟩,⟨(R u113 Z2726 113),(R Z6494 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z194,Z3881,Z7745,Z194⟩,⟨(R (R Z1385 u19 19) u28 28),(R Z5436 u106 106),(R (R Z1385 u19 19) u28 28),(R (R Z1385 u19 19) u28 28)⟩,⟨(R Z2160 u44 44),(R Z5837 u103 103),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2993 u106 106),(R Z6640 u44 44),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u14 Z478 14),Z4553,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5525 u106 106),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2337 45),Z6038,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6951,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z923,Z5221,Z923,Z923⟩,⟨(R Z1763 u106 106),(R (R (R Z5634 u56 56) u106 106) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2525 49),Z6214,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3372,(R (R Z7241 u28 28) u44 44),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R (R Z7637 u28 28) u88 88),(R u1 Z36 1)⟩,⟨Z1206,Z5354,Z1206,Z1206⟩,⟨Z1968,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1968,Z1968⟩,⟨Z2780,(R Z6528 u28 28),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z277 72),Z4247,(R Z7801 u44 44),(R u72 Z277 72)⟩,⟨Z1441,Z5462,Z1441,Z1441⟩,⟨Z2229,(R (R Z5859 u56 56) u120 120),Z2229,Z2229⟩,⟨Z3025,Z6684,Z3025,Z3025⟩⟩,⟨⟨Z551,Z4612,Z551,Z551⟩,⟨(R u29 Z1568 29),(R Z5560 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2397 45),Z6078,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3202,(R Z7016 u44 44),Z3202,Z3202⟩⟩,⟨⟨(R u83 Z972 83),Z5248,(R u83 Z972 83),(R u83 Z972 83)⟩,⟨Z1819,Z5662,Z1819,Z1819⟩,⟨(R u113 Z2557 113),Z6264,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3460,Z7314,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R (R Z7668 u44 44) u88 88),(R u65 Z69 65)⟩,⟨(R Z1304 u81 81),(R Z5383 u106 106),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1998,Z5786,Z1998,Z1998⟩,⟨(R (R Z2834 u103 103) u120 120),Z6564,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z329 72),Z4308,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1472 29),(R (R Z5481 u103 103) u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5962,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3045,(R Z6830 u28 28),Z3045,Z3045⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z4668 u106 106),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5581 u56 56) u120 120),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u128 Z2473 128),Z6130,(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨(R u128 Z3297 128),Z7090,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨(R u83 Z1023 83),(R (R Z5273 u56 56) u120 120),(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1850,(R Z5688 u106 106),Z1850,Z1850⟩,⟨(R u113 Z2615 113),Z6370,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3550,(R (R Z7501 u28 28) u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3848,(R (R Z7714 u28 28) u44 44),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1349,(R (R Z5408 u56 56) u120 120),Z1349,Z1349⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5807 u56 56) u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2947,(R Z6604 u44 44),Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4432,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1494 93),Z5500,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),(R Z6003 u44 44),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3085 128),(R Z6863 u44 44),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z776,Z4731,Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5604 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2503 49),Z6170,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3321,Z7165,Z3321,Z3321⟩⟩,⟨⟨Z1095,(R Z5297 u106 106),Z1095,Z1095⟩,⟨Z1867,(R Z5718 u106 106),Z1867,Z1867⟩,⟨Z2669,(R Z6456 u88 88),Z2669,Z2669⟩,⟨Z3619,(R Z7519 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R Z7546 u44 44),(R u65 Z19 65)⟩,⟨(R Z1169 u19 19),Z5324,(R Z1169 u19 19),(R Z1169 u19 19)⟩,⟨Z1943,Z5742,Z1943,Z1943⟩,⟨Z2743,(R Z6502 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z227 65),Z3885,Z7761,(R u65 Z227 65)⟩,⟨Z1392,Z5444,Z1392,Z1392⟩,⟨Z2206,(R Z5842 u106 106),Z2206,Z2206⟩,⟨(R Z2997 u106 106),Z6654,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4560 u103 103),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1533 93),Z5530,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),(R Z6054 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6974 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z928,(R (R Z5231 u56 56) u120 120),Z928,Z928⟩,⟨Z1783,Z5644,Z1783,Z1783⟩,⟨(R u49 Z2529 49),Z6224,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3382,Z7251,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R Z7643 u88 88),(R u1 Z40 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z5359 u56 56) u120 120),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z1973,(R (R (R Z5770 u56 56) u106 106) u120 120),Z1973,Z1973⟩,⟨(R Z2784 u120 120),Z6540,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u72 Z289 72),Z4256,(R Z7820 u44 44),(R u72 Z289 72)⟩,⟨Z1448,(R Z5466 u106 106),Z1448,Z1448⟩,⟨Z2235,Z5866,Z2235,Z2235⟩,⟨Z3030,(R Z6753 u28 28),Z3030,Z3030⟩⟩,⟨⟨Z557,(R Z4628 u103 103),Z557,Z557⟩,⟨(R u93 Z1582 93),(R Z5565 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2420 109),Z6086,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3229,Z7039,Z3229,Z3229⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),Z5253,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨Z1825,Z5671,Z1825,Z1825⟩,⟨(R u49 Z2576 49),Z6274,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3465,(R Z7345 u28 28),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3811,(R Z7689 u28 28),Z88⟩,⟨(R Z1328 u28 28),Z5387,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2031,(R (R (R Z5792 u56 56) u103 103) u120 120),Z2031,Z2031⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6576 u44 44),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z340,Z4332,Z340,Z340⟩,⟨(R u29 Z1477 29),(R Z5485 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),Z5976,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3049,(R Z6834 u28 28),Z3049,Z3049⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4680 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u128 Z1639 128),Z5586,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u80 Z2479 80),Z6138,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u128 Z3306 128),(R (R Z7107 u28 28) u88 88),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z1030,(R (R Z5281 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1854,Z5693,Z1854,Z1854⟩,⟨Z2637,Z6378,Z2637,Z2637⟩,⟨Z3566,(R (R Z7505 u44 44) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3856,(R Z7720 u28 28),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1354,(R (R Z5413 u56 56) u120 120),Z1354,Z1354⟩,⟨(R u45 Z2095 45),(R (R Z5813 u56 56) u120 120),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2962,Z6612,Z2962,Z2962⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4456 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1498 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),Z6010,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3089 128),(R Z6867 u44 44),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z5199,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1734,(R (R Z5613 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u113 Z2508 113),(R Z6190 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3328,(R Z7203 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z1108,(R (R Z5303 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1871,Z5722,Z1871,Z1871⟩,⟨(R Z2676 u120 120),(R Z6464 u88 88),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3635,Z7525,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R Z7550 u44 44),(R u65 Z24 65)⟩,⟨(R u83 Z1186 83),Z5331,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z1957,(R (R Z5747 u56 56) u120 120),Z1957,Z1957⟩,⟨(R Z2756 u56 56),(R Z6510 u28 28),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z247,(R (R Z3958 u56 56) u120 120),(R Z7776 u44 44),Z247⟩,⟨Z1396,(R (R Z5450 u56 56) u120 120),Z1396,Z1396⟩,⟨Z2217,(R Z5846 u106 106),Z2217,Z2217⟩,⟨Z3005,Z6662,Z3005,Z3005⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4573 u56 56) u120 120),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1554 29),(R (R Z5538 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),Z6062,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3158,(R Z6987 u28 28),Z3158,Z3158⟩⟩,⟨⟨(R Z932 u81 81),Z5238,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1789,(R (R Z5648 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2549 113),(R Z6248 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3433,Z7266,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R Z7652 u88 88),(R u1 Z45 1)⟩,⟨(R u29 Z1255 29),Z5372,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1983,Z5778,Z1983,Z1983⟩,⟨Z2801,Z6548,Z2801,Z2801⟩⟩,⟨⟨Z314,Z4276,Z7844,Z314⟩,⟨Z1457,(R Z5473 u103 103),Z1457,Z1457⟩,⟨Z2239,Z5875,Z2239,Z2239⟩,⟨Z3034,(R Z6795 u28 28),Z3034,Z3034⟩⟩,⟨⟨(R Z561 u76 76),(R Z4644 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1592 93),(R Z5569 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6094,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3237,(R Z7061 u44 44),Z3237,Z3237⟩⟩,⟨⟨Z989,Z5257,Z989,Z989⟩,⟨Z1834,Z5675,Z1834,Z1834⟩,⟨(R u49 Z2589 49),(R Z6354 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3495,(R Z7355 u44 44),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3818,(R Z7697 u28 28),(R u1 Z99 1)⟩,⟨Z1337,(R Z5392 u103 103),Z1337,Z1337⟩,⟨(R Z2052 u8 8),(R Z5796 u106 106),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u49 Z2901 49),Z6584,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4344 u106 106),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1486 93),(R (R (R Z5490 u56 56) u106 106) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5988 u28 28),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3054,Z6842,Z3054,Z3054⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4695 u56 56) u120 120),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5592,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2491 49),Z6148,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 Z3313 128),Z7129,(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨Z1042,(R Z5286 u103 103),Z1042,Z1042⟩,⟨Z1859,Z5701,Z1859,Z1859⟩,⟨(R Z2651 u56 56),Z6386,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3589,(R Z7509 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3868,Z7733,(R Z164 u8 8)⟩,⟨Z1358,Z5422,Z1358,Z1358⟩,⟨(R u109 Z2128 109),(R (R Z5821 u103 103) u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2970,Z6620,Z2970,Z2970⟩⟩,⟨⟨(R u65 Z447 65),Z4507,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1502 29),(R Z5514 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z6018,Z2329,Z2329⟩,⟨Z3093,(R Z6906 u28 28),Z3093,Z3093⟩⟩,⟨⟨Z883,(R (R Z5204 u56 56) u120 120),Z883,Z883⟩,⟨Z1750,Z5619,Z1750,Z1750⟩,⟨(R u113 Z2513 113),Z6198,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3337,Z7207,Z3337,Z3337⟩⟩,⟨⟨Z1128,(R (R Z5309 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u109 Z1906 109),(R Z5726 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2680 u120 120),(R Z6474 u88 88),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3644,(R Z7532 u44 44),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3716,(R (R Z7633 u28 28) u88 88),(R u65 Z30 65)⟩,⟨(R u83 Z1193 83),Z5343,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z1963,Z5752,Z1963,Z1963⟩,⟨Z2770,(R Z6518 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u14 Z265 14),(R Z4223 u103 103),(R Z7797 u44 44),(R u14 Z265 14)⟩,⟨(R u83 Z1404 83),(R Z5457 u106 106),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2222,(R Z5852 u106 106),Z2222,Z2222⟩,⟨Z3011,Z6676,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z522 12),(R Z4593 u106 106),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1564 29),Z5554,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2393 45),Z6070,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3182 u64 64),(R Z7002 u44 44),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u83 Z968 83),Z5242,(R u83 Z968 83),(R u83 Z968 83)⟩,⟨(R Z1814 u103 103),Z5654,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2553 113),Z6256,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3454,Z7310,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R Z7661 u88 88),(R u65 Z65 65)⟩,⟨(R u93 Z1287 93),Z5376,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1989,Z5782,Z1989,Z1989⟩,⟨(R Z2809 u56 56),Z6556,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z321 u8 8),Z4296,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1464 u76 76),(R (R Z5477 u56 56) u120 120),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2276,Z5954,Z2276,Z2276⟩,⟨Z3041,(R Z6820 u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4657 u56 56) u106 106) u120 120),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1604,Z5575,Z1604,Z1604⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6116,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3291 128),Z7086,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z1008,Z5263,Z1008,Z1008⟩,⟨Z1846,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1846,Z1846⟩,⟨(R u113 (R u83 Z2605 83) 113),Z6362,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3540,(R Z7377 u44 44),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,(R Z7706 u28 28),(R u65 Z116 65)⟩,⟨Z1345,(R Z5400 u106 106),Z1345,Z1345⟩,⟨Z2067,(R Z5801 u106 106),Z2067,Z2067⟩,⟨(R u113 Z2934 113),Z6592,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4364,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1490 93),Z5496,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),Z5996,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3081,Z6850,Z3081,Z3081⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4712 u56 56) u120 120),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5599,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2496 49),Z6156,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3317,Z7139,Z3317,Z3317⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5291 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1863,(R Z5709 u103 103),Z1863,Z1863⟩,⟨Z2662,Z6396,Z2662,Z2662⟩,⟨Z3614,(R Z7514 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3876,(R Z7741 u44 44),(R u72 Z180 72)⟩,⟨(R (R Z1381 u19 19) u28 28),Z5429,(R (R Z1381 u19 19) u28 28),(R (R Z1381 u19 19) u28 28)⟩,⟨Z2153,(R (R (R Z5828 u56 56) u103 103) u120 120),Z2153,Z2153⟩,⟨Z2983,(R Z6632 u44 44),Z2983,Z2983⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4539 u56 56) u120 120),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5518,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6030,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u128 Z3097 128),(R Z6947 u88 88),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z907,Z5213,Z907,Z907⟩,⟨(R Z1759 u106 106),(R Z5626 u103 103),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6206 u44 44),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3352,(R Z7233 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z1143 u88 88),Z5315,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1930,(R Z5730 u103 103),Z1930,Z1930⟩,⟨(R u113 Z2713 113),(R Z6482 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3651,Z7536,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35895 ok35895)
