import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s27104 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 702645109250031640) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 8264898036627138740254) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 127552476479496) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 128108407095464)) (node (node (lf 110511187370117) (lf 783720904101576748) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906218155) (lf 9297978760649094119464) (lf 15906218155) (lf 15906218155)) (node (lf 22414966854) (lf 127552879132686) (lf 22414966854) (lf 22414966854)) (lf 135805928128694)) (node (node (lf 7748434236364146507923) (lf 6198817661073102192664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 7896161322331974303790) (lf 1499191) (lf 1499191)) (node (lf 15101239497) (lf 13960003622) (lf 15101239497) (lf 15101239497)) (lf 3375389)) (node (node (lf 13745439023113) (lf 7526983236581629083676) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466523) (lf 1130537656418992142) (lf 1466523) (lf 1466523)) (node (lf 106994141370981130044981282) (lf 140751448358950) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457359))) (node (node (node (lf 1089541) (lf 756690501989851164) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 7895990176750040891422) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 8560117987306438590472) (lf 14027399367) (lf 14027399367)) (lf 139104127639725)) (node (node (lf 7453250302387237781643) (lf 1008901984982138926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 7527055302971760164908) (lf 16040452267) (lf 16040452267)) (node (lf 8929188018558074372242) (lf 1153055654555844622) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1711436585663037532)) (node (node (lf 86321931657349) (lf 7822176175558769311768) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968418967) (lf 9298077846437966217268) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810635) (lf 127556503011396) (lf 1810635) (lf 1810635)) (lf 3326245)) (node (node (lf 237595) (lf 6715389547731715719196) (lf 237595) (lf 237595)) (node (lf 16980091061) (lf 16846225512) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 1153055657374416952) (lf 1876069) (lf 1876069)) (lf 3473755))) (node (node (node (lf 11074183301) (lf 1134996726765027356) (lf 11074183301) (lf 11074183301)) (node (lf 11342766217) (lf 7822320294045380313118) (lf 11342766217) (lf 11342766217)) (node (lf 630859) (lf 140753461379080) (lf 630859) (lf 630859)) (lf 3014760)) (node (node (lf 112711552966797) (lf 954873077803057219) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308953267) (lf 8264961094718503436332) (lf 16308953267) (lf 16308953267)) (node (lf 16443416773) (lf 1098992668220751892) (lf 16443416773) (lf 16443416773)) (lf 3129406)) (node (node (lf 30238247673875) (lf 7895990173451506008088) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339638497305) (lf 9298113876334496874550) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369941) (lf 129757942218856) (lf 8389369941) (lf 8389369941)) (lf 3375413)) (node (node (lf 990895282651873420) (lf 7527082315773431414812) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 828753601303609382) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 140753059315816) (lf 16443547845) (lf 16443547845)) (lf 3375473))) (node (node (node (lf 11208351879) (lf 1008893184392585246) (lf 11208351879) (lf 11208351879)) (node (lf 11745468587) (lf 7822194198753371848744) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 936849886958518284) (lf 114912724082829) (lf 114912724082829)) (lf 139104664461525)) (node (node (lf 95667109314694) (lf 1008923970718318659) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025331) (lf 7896017207143898185774) (lf 134702591025331) (lf 134702591025331)) (node (lf 16577650899) (lf 17181098006) (lf 16577650899) (lf 16577650899)) (lf 3547567)) (node (node (lf 118207768879239) (lf 9298059816646293913624) (lf 118207768879239) (lf 118207768879239)) (node (lf 499763) (lf 9298167936022699835476) (lf 499763) (lf 499763)) (node (lf 15101321375) (lf 1153012775078117412) (lf 15101321375) (lf 15101321375)) (lf 3293509)) (node (node (lf 1368227) (lf 8265060165114212745244) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 78074452492296) (lf 1613893) (lf 1613893)) (lf 16577781959) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 918817891968114712) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 6715389548831227346974) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 135249057988616) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15772246187)) (node (node (lf 900803497552822404) (lf 900814488306475052) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12684992653) (lf 7896125290236420390952) (lf 12684992653) (lf 12684992653)) (node (lf 123709085556937) (lf 17181032462) (lf 123709085556937) (lf 123709085556937)) (lf 7986913337)) (node (node (lf 46732801122323) (lf 6715326495137909162008) (lf 46732801122323) (lf 46732801122323)) (node (lf 30239992635415) (lf 9298122879135705120814) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159665344712) (lf 17181229094) (lf 123159665344712) (lf 123159665344712)) (lf 3490077)) (node (node (lf 1261038683667218452) (lf 9297870667660967264284) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4094074925) (lf 11007123492) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 936856486981173304) (lf 1876163) (lf 1876163)) (lf 3391829))) (node (node (node (lf 1409392645) (lf 878296495806578716) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174537) (lf 7379508364282998194206) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027399365) (lf 1153022668803866632) (lf 14027399365) (lf 14027399365)) (lf 1135037413930598604)) (node (node (lf 24740957888523) (lf 918841538447507508) (lf 24740957888523) (lf 24740957888523)) (node (lf 16040452239) (lf 9297942734051098345516) (lf 16040452239) (lf 16040452239)) (node (lf 64327135043605) (lf 13959856148) (lf 64327135043605) (lf 64327135043605)) (lf 14020088509751603462204)) (node (node (lf 117110136316053) (lf 6641602569237720039448) (lf 117110136316053) (lf 117110136316053)) (node (lf 7010591510958326464662) (lf 8265105214304626065460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 17181474884) (lf 1827019) (lf 1827019)) (lf 3309863)) (node (node (lf 1302683) (lf 7895981168451274506268) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 1949851) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 1107999870696734788) (lf 7315693637) (lf 7315693637)) (lf 3375457))) (node (node (node (lf 1006706695) (lf 878294296917508126) (lf 1006706695) (lf 1006706695)) (node (lf 15637749925) (lf 7822338308443889827870) (lf 15637749925) (lf 15637749925)) (node (lf 1053954476615417994) (lf 8707538819708075819020) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16443662547)) (node (node (lf 918828892453707914) (lf 1008916280780783688) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 29140480991253) (lf 8265042159511796252716) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 1153055654958497812) (lf 134704470204565) (lf 134704470204565)) (lf 3162371)) (node (node (lf 47832447000599) (lf 7527082313574408159256) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 9298077857433082495048) (lf 12416639157) (lf 12416639157)) (node (lf 8389369885) (lf 17181769832) (lf 8389369885) (lf 8389369885)) (lf 3359031)) (node (node (lf 1288063580369010710) (lf 9297969746852769595420) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 2105533) (lf 1044936279022436408) (lf 2105533) (lf 2105533)) (node (lf 7047274567) (lf 140753998839926) (lf 7047274567) (lf 7047274567)) (lf 3482023))) (node (node (node (lf 13356032135) (lf 878296496611885096) (lf 13356032135) (lf 13356032135)) (node (lf 15772016811) (lf 6641611585233067819048) (lf 15772016811) (lf 15772016811)) (node (lf 121510062301381) (lf 1062963870664851468) (lf 121510062301381) (lf 121510062301381)) (lf 1135041812513980596)) (node (node (lf 1006739465) (lf 1135030264486920288) (lf 1006739465) (lf 1006739465)) (node (lf 103916265447589) (lf 7822239238048180518958) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038103) (lf 1044949472826425366) (lf 14967038103) (lf 14967038103)) (lf 3358987)) (node (node (lf 118209782145171) (lf 7896161310237346398232) (lf 118209782145171) (lf 118209782145171)) (node (lf 516139) (lf 738675560167014408) (lf 516139) (lf 516139)) (node (lf 23623114844) (lf 9076843009546522525732) (lf 23623114844) (lf 23623114844)) (lf 3293511)) (node (node (lf 29140078370853) (lf 9298113862040845713436) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943859833552900) (lf 1153002877594271752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 860263) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 963877532842246168) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 7895981169550786134046) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 8560027915313891016712) (lf 57729259986953) (lf 57729259986953)) (lf 7315742765)) (node (node (lf 900812294652502148) (lf 1008913530458210348) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1433647) (lf 8265096200508301541416) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 936857583674245134) (lf 1728595) (lf 1728595)) (lf 1693418338862825528)) (node (node (lf 46732801187861) (lf 7895918115857467949080) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104703966975552176150) (lf 9297978767246163886132) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159531028632) (lf 127555697705016) (lf 123159531028632) (lf 123159531028632)) (lf 3440927)) (node (node (lf 101715094462613) (lf 7379454319987958022172) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107757) (lf 12349300792) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 130855843856440) (lf 1892547) (lf 1892547)) (lf 3359063))) (node (node (node (lf 4630814725) (lf 878301993364799516) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999397) (lf 8264952079822667284510) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490495625) (lf 1153030365385375752) (lf 13490495625) (lf 13490495625)) (lf 1135037413527748780)) (node (node (lf 5167751181) (lf 1008905279020490804) (lf 5167751181) (lf 5167751181)) (node (lf 1417385) (lf 7822230229749414133804) (lf 1417385) (lf 1417385)) (node (lf 12544308434414017740820) (lf 134150351650836) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 9445872513900345131228)) (node (node (lf 117110136283269) (lf 7822194189957278826520) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 7822320307239519846454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663131) (lf 135253218738246) (lf 1663131) (lf 1663131)) (lf 3375405)) (node (node (lf 10478020865789331144716) (lf 6715398554930970476572) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228243487) (lf 16846340214) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 1098992671576195142) (lf 6778560549) (lf 6778560549)) (lf 3490145))) (node (node (node (lf 1543626759) (lf 810734798842003486) (lf 1543626759) (lf 1543626759)) (node (lf 15637881001) (lf 7896161313535881281566) (lf 15637881001) (lf 15637881001)) (node (lf 59928551661581) (lf 127552744914956) (lf 59928551661581) (lf 59928551661581)) (lf 2007157)) (node (node (lf 3154370575) (lf 963882483530252364) (lf 3154370575) (lf 3154370575)) (node (lf 64324987297813) (lf 8265060173910305767468) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003799) (lf 107762206408726) (lf 65426781003799) (lf 65426781003799)) (lf 3260675)) (node (node (lf 84023517546408279848181766) (lf 7379517368183718068248) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416639129) (lf 9298167929425630068808) (lf 12416639129) (lf 12416639129)) (node (lf 15101304989) (lf 17181802604) (lf 15101304989) (lf 15101304989)) (lf 3391803)) (node (node (lf 855771350710796430) (lf 8264961085922410414108) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 127557308735592) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1153056760107286632) (lf 6912794663) (lf 6912794663)) (lf 3375481))) (node (node (node (lf 2751668233) (lf 918841537642201128) (lf 2751668233) (lf 2751668233)) (node (lf 59926403915789) (lf 7527082322370501181480) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 140753461411852) (lf 121509793800333) (lf 121509793800333)) (lf 2023543)) (node (node (lf 18253725704) (lf 6420169582758764707864) (lf 18253725704) (lf 18253725704)) (node (lf 103915996881045) (lf 7527172397661583638574) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 101166076067876) (lf 135804116066455) (lf 135804116066455)) (lf 3457297)) (node (node (lf 118209782145159) (lf 9298122867041077215256) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564861) (lf 1044920334828765192) (lf 1564861) (lf 1564861)) (node (lf 2883681) (lf 936849888703348774) (lf 2883681) (lf 2883681)) (lf 3490121)) (node (node (lf 99517413531813) (lf 6346436652957855711262) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840311429) (lf 9076473698983914684424) (lf 125907840311429) (lf 125907840311429)) (lf 7047028777) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 1134990677303123992) (lf 1335435) (lf 1335435)) (node (lf 8486322024707362447522) (lf 6715398556030482104350) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12101532526851584983048) (lf 8560036922513145774088) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 7315497005)) (node (node (lf 11476770955) (lf 819750793317302307) (lf 11476770955) (lf 11476770955)) (node (lf 1360121175480811534) (lf 9298167911833444024360) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 14430150867) (lf 9003074035555431710734) (lf 14430150867) (lf 14430150867)) (lf 2072827)) (node (node (lf 117108257235091) (lf 6420223625954293252120) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091751) (lf 9298059832039456702516) (lf 105015777091751) (lf 105015777091751)) (node (lf 680011) (lf 135252279214136) (lf 680011) (lf 680011)) (lf 3178789)) (node (node (lf 10268876937) (lf 8264898035527627112476) (lf 10268876937) (lf 10268876937)) (node (lf 1548445) (lf 16845946950) (lf 1548445) (lf 1548445)) (node (lf 1925283) (lf 9003056044246666379320) (lf 1925283) (lf 1925283)) (lf 3490135))) (node (node (node (lf 13221568645) (lf 954848888547205148) (lf 13221568645) (lf 13221568645)) (node (lf 11342766245) (lf 7896026205547059920926) (lf 11342766245) (lf 11342766245)) (node (lf 128107132035209) (lf 1107999866670202888) (lf 128107132035209) (lf 128107132035209)) (lf 16040902830)) (node (node (lf 112711552835723) (lf 963877534855512118) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282405043) (lf 7379517379178834346028) (lf 12282405043) (lf 12282405043)) (node (lf 14295916693) (lf 9002839851673342902292) (lf 14295916693) (lf 14295916693)) (lf 9335178535360133824700)) (node (node (lf 7822230218758660702340) (lf 6641611576436974796824) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825655861) (lf 7896125297933001785398) (lf 3825655861) (lf 3825655861)) (node (lf 6510321741) (lf 1949904) (lf 6510321741) (lf 6510321741)) (lf 3359023)) (node (node (lf 85837127663780156267462668) (lf 7895990175650529263644) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564847) (lf 828752501791981604) (lf 1564847) (lf 1564847)) (node (lf 15638241445) (lf 140753461887046) (lf 15638241445) (lf 15638241445)) (lf 3228003))) (node (node (node (lf 10134560903) (lf 918821190502998046) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 9298122870339612098590) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601153036) (lf 135249326424076) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 7852433461)) (node (node (lf 96217938911371) (lf 963886874261880899) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025196665124454420) (lf 8265105209906579554348) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1540295949585891350) (lf 129752439291926) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3416479)) (node (node (lf 87421443301511) (lf 8264961083723387158552) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973658265) (lf 8265105227498765598796) (lf 101716973658265) (lf 101716973658265)) (node (lf 16980353229) (lf 17181868148) (lf 16980353229) (lf 16980353229)) (lf 3547567)) (node (node (lf 8191210140077751713934) (lf 8265042150715703230492) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 130857454231656) (lf 1614019) (lf 1614019)) (lf 15638257831) (lf 3506553))) (node (node (node (lf 79791760605869319544422404) (lf 1134999473395925027) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532865973856059404) (lf 9297969753449839362088) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707800064226900869260) (lf 101164599672846) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986667575)) (node (node (lf 12013707411) (lf 7822122132363240767512) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 7822338317239982850094) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150809) (lf 135250937036836) (lf 14430150809) (lf 14430150809)) (lf 3375385)) (node (node (lf 7896026202252887867526) (lf 6420178592157042720796) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564851) (lf 114359612309516) (lf 1564851) (lf 1564851)) (node (lf 15101305041) (lf 936857585284857894) (lf 15101305041) (lf 15101305041)) (lf 3457357)) (node (node (lf 6641602578041397330052) (lf 7379454321087469649950) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670170696942895236) (lf 101164197019656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 128108541542568) (lf 3506559))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 711652308504789016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 9297915704756752678942) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 129751499767816) (lf 963880284776317062) (lf 963880284776317062)) (lf 16040960235)) (node (node (lf 110512261111941) (lf 878297596391964716) (lf 110512261111941) (lf 110512261111941)) (node (lf 12684992677) (lf 7527172394363048755240) (lf 12684992677) (lf 12684992677)) (node (lf 183623408467982) (lf 129751902421006) (lf 183623408467982) (lf 183623408467982)) (lf 1112522164304265398)) (node (node (lf 1220629) (lf 6346391613663047041048) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 8265096203806836424750) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101239449) (lf 127554489745446) (lf 15101239449) (lf 15101239449)) (lf 3391773)) (node (node (lf 31337759301653) (lf 7822131141761518780444) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056371) (lf 140747891392526) (lf 2056371) (lf 2056371)) (node (lf 1892581) (lf 8707908129171172032550) (lf 1892581) (lf 1892581)) (lf 3490127))) (node (node (node (lf 1409359877) (lf 756694358065217564) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174565) (lf 8264925058224903012382) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614601) (lf 8707691939896383438856) (lf 114912455614601) (lf 114912455614601)) (lf 139104127590605)) (node (node (lf 1155085) (lf 1008901980485607470) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 7822203208151649861676) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 1153003977911222292) (lf 1744981) (lf 1744981)) (lf 1711436585663037500)) (node (node (lf 99516339658901) (lf 8264898033328603856920) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642742935) (lf 7896161325630509187124) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 15973515332) (lf 2056413) (lf 2056413)) (lf 3162407)) (node (node (lf 253979) (lf 7379472334386467536924) (lf 253979) (lf 253979)) (node (lf 12684992669) (lf 15838961772) (lf 12684992669) (lf 12684992669)) (node (lf 7315726437) (lf 1153056756886061112) (lf 7315726437) (lf 7315726437)) (lf 3490139))) (node (node (node (lf 13221666949) (lf 1134992876326379548) (lf 13221666949) (lf 13221666949)) (node (lf 15637749927) (lf 7896107270340352737310) (lf 15637749927) (lf 15637749927)) (node (lf 614411) (lf 1153055654153191432) (lf 614411) (lf 614411)) (lf 24696946792)) (node (node (lf 774704907278172292) (lf 954873085252239432) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8929043885775664726162) (lf 7527172396562072010796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295802005) (lf 140751448211476) (lf 14295802005) (lf 14295802005)) (lf 25636552766)) (node (node (lf 30238650343447) (lf 8264925054926368129048) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825639465) (lf 8265105215404137693238) (lf 3825639465) (lf 3825639465)) (node (lf 6241820701) (lf 15973810280) (lf 6241820701) (lf 6241820701)) (lf 3391797)) (node (node (lf 8117414155484147122316) (lf 7822230220953321111580) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564857) (lf 1044926383417786406) (lf 1564857) (lf 1564857)) (node (lf 16443547813) (lf 134156392202356) (lf 16443547813) (lf 16443547813)) (lf 3408241))) (node (node (node (lf 13355835527) (lf 1008913529518686238) (lf 13355835527) (lf 13355835527)) (node (lf 11611234443) (lf 7895981175048344272936) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 8560117989505461846028) (lf 130305886871749) (lf 130305886871749)) (lf 139104664461493)) (node (node (lf 95668115988618) (lf 1008923977362178134) (lf 95668115988618) (lf 95668115988618)) (node (lf 99517816152213) (lf 8264952088618760306734) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134423) (lf 936849887629606934) (lf 14430134423) (lf 14430134423)) (lf 3383707)) (node (node (lf 118209782161559) (lf 7896125281440327368728) (lf 118209782161559) (lf 118209782161559)) (node (lf 499755) (lf 9298167937122211463254) (lf 499755) (lf 499755)) (node (lf 14967038111) (lf 8560118002699601379364) (lf 14967038111) (lf 14967038111)) (lf 3342661)) (node (node (lf 1400995) (lf 9298077833243826683932) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 81372987424776) (lf 46734412161093) (lf 46734412161093)) (lf 16577781927) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 918841536568459288) (lf 1335429) (lf 1335429)) (node (lf 100616656707719) (lf 7379472335485979164702) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 17180983304) (lf 1646665) (lf 1646665)) (lf 9224444023324234301610)) (node (node (lf 900812293645844612) (lf 918841537910636588) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15906218125) (lf 8265060171711282511912) (lf 15906218125) (lf 15906218125)) (node (lf 14027423944) (lf 936849887092736014) (lf 14027423944) (lf 14027423944)) (lf 7986815033)) (node (node (lf 29139004497941) (lf 7379409281792660979736) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633159703) (lf 9298167915131978907694) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159665344664) (lf 107764488110136) (lf 123159665344664) (lf 123159665344664)) (lf 3522845)) (node (node (lf 1261038683667218440) (lf 6346436651858344083484) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4094074909) (lf 11141341222) (lf 4094074909) (lf 4094074909)) (node (lf 1876131) (lf 936857586492817464) (lf 1876131) (lf 1876131)) (lf 3424597))) (node (node (node (lf 4630618117) (lf 783715955829489692) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 7527082316872943042590) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035269) (lf 936856483759947784) (lf 128107132035269) (lf 128107132035269)) (lf 1135037413930598572)) (node (node (lf 1946263557) (lf 954862082686738484) (lf 1946263557) (lf 1946263557)) (node (lf 8781505959233624260750) (lf 6715425585324827770924) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308438262509879364) (lf 127553281785876) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 141304224719085)) (node (node (lf 99516339626117) (lf 6715389545532692463640) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 9298122882434240004148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 13960265798) (lf 2056415) (lf 2056415)) (lf 3326247)) (node (node (lf 1269907) (lf 8264916049926136627228) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 2056430) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 140751448604740) (lf 7315693605) (lf 7315693605)) (lf 3408225))) (node (node (node (lf 1543577607) (lf 774708756708950046) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160357) (lf 7896125284738862252062) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 101164465455116) (lf 1679437) (lf 1679437)) (lf 16443662515)) (node (node (lf 918828892453707908) (lf 1135017065582231619) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339638464533) (lf 9298059827641410191404) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 1153056754470141972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3187075)) (node (node (lf 47832447049751) (lf 7822230218754297856024) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107974313) (lf 9298113886230101524552) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101305045) (lf 15973843052) (lf 15101305045) (lf 15101305045)) (lf 3424567)) (node (node (lf 1288063580369010702) (lf 7379517370382741323804) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 2105529) (lf 130854232195099) (lf 2105529) (lf 2105529)) (node (lf 7047274535) (lf 140753462165608) (lf 7047274535) (lf 7047274535)) (lf 3539313))) (node (node (node (lf 1122313) (lf 878297596123529256) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 7895990182247599030312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323589) (lf 140751448145932) (lf 130306155323589) (lf 130306155323589)) (lf 1135041812513849524)) (node (node (lf 149534520999944) (lf 5829873772398985314328) (lf 149534520999944) (lf 149534520999944)) (node (lf 101716973625493) (lf 7896026214343152943150) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577650887) (lf 1107999867609726998) (lf 16577650887) (lf 16577650887)) (lf 3375377)) (node (node (lf 100615985488007) (lf 8265096191712208519192) (lf 100615985488007) (lf 100615985488007)) (node (lf 516123) (lf 747682759421771784) (lf 516123) (lf 516123)) (node (lf 23623114844) (lf 1153049058962374692) (lf 23623114844) (lf 23623114844)) (lf 3408201)) (node (node (lf 88255274378863047984037892) (lf 8265105201110486532124) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747322053) (lf 82472499068936) (lf 117111747322053) (lf 117111747322053)) (lf 860261) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 1008889885857439768) (lf 1335431) (lf 1335431)) (node (lf 127005338427527) (lf 8264916051025648255006) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259970569) (lf 1153011673687425032) (lf 57729259970569) (lf 57729259970569)) (lf 7315693613)) (node (node (lf 1006739467) (lf 1135001675037114412) (lf 1006739467) (lf 1006739467)) (node (lf 11142112669538808283150) (lf 9298113868637915480104) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5839167571) (lf 1044949472289554446) (lf 5839167571) (lf 5839167571)) (lf 206716105818168)) (node (node (lf 83418980840614172431630340) (lf 8264852997332330070040) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407757334) (lf 7822320306140008218676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761939) (lf 129754720993336) (lf 761939) (lf 761939)) (lf 3473695)) (node (node (lf 10268893333) (lf 7527028272577902870556) (lf 10268893333) (lf 10268893333)) (node (lf 8389107741) (lf 16845832248) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 140751448506424) (lf 1892515) (lf 1892515)) (lf 3408215))) (node (node (node (lf 9463472261) (lf 900805692213452828) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 9297969747952281223198) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 1044949471886901256) (lf 128106595131529) (lf 128106595131529)) (lf 16040935654)) (node (node (lf 42334217805837) (lf 1008913530995081268) (lf 42334217805837) (lf 42334217805837)) (node (lf 11678351528) (lf 7896017206044386557996) (lf 11678351528) (lf 11678351528)) (node (lf 12544308438262509764628) (lf 135249863294996) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 9445872513900345131196)) (node (node (lf 6641530511650192507012) (lf 7895981166252251250712) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653868811560468630) (lf 7896107283534492270646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 17181491270) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391789)) (node (node (lf 10478164980977407000588) (lf 7379481341585722294300) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516143) (lf 2097307) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 1107999870830952518) (lf 15906709733) (lf 15906709733)) (lf 3514795))) (node (node (node (lf 2617434119) (lf 819741998096760862) (lf 2617434119) (lf 2617434119)) (node (lf 15637749897) (lf 8265096195010743402526) (lf 15637749897) (lf 15637749897)) (node (lf 12249124504285601153092) (lf 129751768203276) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 8389566579)) (node (node (lf 253967) (lf 1008918477656555596) (lf 253967) (lf 253967)) (node (lf 93089501971846011145191444) (lf 7896161321232462676012) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426780905495) (lf 108861718052886) (lf 65426780905495) (lf 65426780905495)) (lf 3293443)) (node (node (lf 87421443301523) (lf 7527091320773662916632) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107875993) (lf 7896161338824648720460) (lf 101717107875993) (lf 101717107875993)) (node (lf 14832804045) (lf 16510730358) (lf 14832804045) (lf 14832804045)) (lf 3506491)) (node (node (lf 999886538786652302) (lf 7527172387765978988572) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 15973613723) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 140753462198380) (lf 16040927463) (lf 16040927463)) (lf 3408249))) (node (node (node (lf 4899151881) (lf 963862685005930536) (lf 4899151881) (lf 4899151881)) (node (lf 11068316684945203691532) (lf 7822230227550390878248) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130305886822541) (lf 82472901722126) (lf 130305886822541) (lf 130305886822541)) (lf 974935)) (node (node (lf 18253709320) (lf 6715317487938654404632) (lf 18253709320) (lf 18253709320)) (node (lf 134702322458773) (lf 7896107279136445759534) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 13959987236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522833)) (node (node (lf 6715326495144419672198) (lf 9298167903037351002136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548467) (lf 1130537656016338952) (lf 1548467) (lf 1548467)) (node (lf 15101321425) (lf 8560118003799113007142) (lf 15101321425) (lf 15101321425)) (lf 3375437)) (node (node (lf 99517145063557) (lf 6420223629252828135454) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670172896167502018) (lf 1153003977105915912) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 128108608430249) (lf 3408255)))) (node (node (node (node (lf 1597579) (lf 734173611149213724) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 7379481342685233922078) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1477237857281671176) (lf 8707610875103090622472) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 68726792233005)) (node (node (lf 13624254603) (lf 819750800632234030) (lf 13624254603) (lf 13624254603)) (node (lf 1360121175480778766) (lf 6641611587432091074604) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 16309199059) (lf 1099009160492515342) (lf 16309199059) (lf 16309199059)) (lf 2056435)) (node (node (lf 99516339626131) (lf 6641584554839210524696) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 7822338320538517733428) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558296054108602394) (lf 17181376568) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3195173)) (node (node (lf 12416393365) (lf 9297915703657241051164) (lf 12416393365) (lf 12416393365)) (node (lf 2072765) (lf 1704091) (lf 2072765) (lf 2072765)) (node (lf 1990851) (lf 1153049060304551992) (lf 1990851) (lf 1990851)) (lf 3359067))) (node (node (node (lf 10000375941) (lf 963856087936163868) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 8264961087021922041886) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638012041) (lf 140751448113160) (lf 15638012041) (lf 15638012041)) (lf 131407344877742)) (node (node (lf 95118293049477) (lf 1135014320695902262) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170899) (lf 7527091331768779194412) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 1153022669609173012) (lf 117112149942421) (lf 117112149942421)) (lf 3129462)) (node (node (lf 7822230220957683957892) (lf 6715398552731947221016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772715033) (lf 8265060179407863906358) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389402717) (lf 16376266868) (lf 8389402717) (lf 8389402717)) (lf 3408175)) (node (node (lf 846763051944411276) (lf 8264925057125391384604) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564831) (lf 1044925283906158628) (lf 1564831) (lf 1564831)) (node (lf 16443613413) (lf 9076897071433748742214) (lf 16443613413) (lf 16443613413)) (lf 3244397))) (node (node (node (lf 11208302727) (lf 954849988058832926) (lf 11208302727) (lf 11208302727)) (node (lf 3154485291) (lf 9298167906335885885470) (lf 3154485291) (lf 3154485291)) (node (lf 12249124504285601103884) (lf 17181016076) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 68727329169461)) (node (node (lf 96217938911367) (lf 1008922871206674499) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593222676) (lf 9298122878036193493036) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1540295949585793046) (lf 15973138454) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3449251)) (node (node (lf 100615985504407) (lf 9297978751853001097240) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416524441) (lf 9298122895628379537484) (lf 12416524441) (lf 12416524441)) (node (lf 14832738461) (lf 17181884534) (lf 14832738461) (lf 14832738461)) (lf 3178821)) (node (node (lf 303139) (lf 9298059818845317169180) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 5460866824533992112136) (lf 1630403) (lf 1630403)) (lf 16577847527) (lf 3539321))) (node (node (node (lf 92919001325703) (lf 1134999476013858856) (lf 92919001325703) (lf 92919001325703)) (node (lf 11068532865973856010252) (lf 7822239234749645635624) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707854109071898132620) (lf 107761669537806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 135805189939383)) (node (node (lf 14161191059) (lf 7895909108658213191704) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 7896125293534955274286) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101255881) (lf 17181212708) (lf 15101255881) (lf 15101255881)) (lf 3408153)) (node (node (lf 7896026205551489900678) (lf 6641539521041959993372) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564843) (lf 1044920335097200652) (lf 1564843) (lf 1564843)) (node (lf 17248821469) (lf 1044949473900167206) (lf 17248821469) (lf 17248821469)) (lf 3359055)) (node (node (lf 8412526040113757855906) (lf 7527028273677414498334) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670172895966150788) (lf 107761266884616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1049465172316979368) (lf 3539327))))) (node (node (node (node (node (lf 1106053) (lf 878301993096364056) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 6420241643651337650206) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 15973023752) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15906726091)) (node (node (lf 110512261243017) (lf 810742501865848876) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611185293) (lf 8265042157312772997160) (lf 11611185293) (lf 11611185293)) (node (lf 22414966798) (lf 15973072910) (lf 22414966798) (lf 22414966798)) (lf 135805122822326)) (node (node (lf 15944596496403) (lf 6420178589958019465240) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424767508519) (lf 9298113871936450363438) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295834777) (lf 15973269542) (lf 14295834777) (lf 14295834777)) (lf 3440925)) (node (node (lf 31337759301641) (lf 7895918118056491204636) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150015983770) (lf 140747891441684) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925349) (lf 1153049059096592422) (lf 1925349) (lf 1925349)) (lf 3539279))) (node (node (node (lf 2483101701) (lf 878294296783290396) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 9297942726354516951070) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012103) (lf 1071957875511197704) (lf 15638012103) (lf 15638012103)) (lf 139104127590573)) (node (node (lf 1946263563) (lf 1008913530592428078) (lf 1946263563) (lf 1946263563)) (node (lf 11745419407) (lf 7895990184446622285868) (lf 11745419407) (lf 11745419407)) (node (lf 46734814781461) (lf 101165002326036) (lf 46734814781461) (lf 46734814781461)) (lf 1711436585662906428)) (node (node (lf 117108525703317) (lf 9297915701458217795608) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802505322663) (lf 8265096207105371308084) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810587) (lf 134153572876356) (lf 1810587) (lf 1810587)) (lf 3211559)) (node (node (lf 221195) (lf 7527046286976412385308) (lf 221195) (lf 221195)) (node (lf 16980091053) (lf 16846258284) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 1153030369411907652) (lf 7047258181) (lf 7047258181)) (lf 3539291))) (node (node (node (lf 13221798021) (lf 1135014318951071772) (lf 13221798021) (lf 13221798021)) (node (lf 12416524453) (lf 8265042151815214858270) (lf 12416524453) (lf 12416524453)) (node (lf 15772262603) (lf 6789068428839538032652) (lf 15772262603) (lf 15772262603)) (lf 13651122103080490516530)) (node (node (lf 918820095354028164) (lf 963880277192015939) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1482805) (lf 7822320301741961707564) (lf 1482805) (lf 1482805)) (node (lf 16443416725) (lf 9003056024455457079316) (lf 16443416725) (lf 16443416725)) (lf 17249050849)) (node (node (lf 47830836387863) (lf 9297942723055982067736) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639449) (lf 9298122883533751631926) (lf 3825639449) (lf 3825639449)) (node (lf 8389369933) (lf 134155988795496) (lf 8389369933) (lf 8389369933)) (lf 3424565)) (node (node (lf 1302559) (lf 7896017197248293535772) (lf 1302559) (lf 1302559)) (node (lf 2105535) (lf 130853025046566) (lf 2105535) (lf 2105535)) (node (lf 15369543845) (lf 135255903830134) (lf 15369543845) (lf 15369543845)) (lf 3441009))) (node (node (node (lf 11208417415) (lf 1134993975838007326) (lf 11208417415) (lf 11208417415)) (node (lf 15772000427) (lf 8264916056523206393896) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 8707691942095406694412) (lf 112713566560397) (lf 112713566560397)) (lf 139104664330421)) (node (node (lf 95668115988614) (lf 1135024762163740739) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702322573477) (lf 9297969756748374245422) (lf 134702322573477) (lf 134702322573477)) (node (lf 14967038151) (lf 1153022669743390742) (lf 14967038151) (lf 14967038151)) (lf 3211529)) (node (node (lf 100615985488019) (lf 8265060162915189489688) (lf 100615985488019) (lf 100615985488019)) (node (lf 499739) (lf 10402988040) (lf 499739) (lf 499739)) (node (lf 123160269340830) (lf 1071957877390245924) (lf 123160269340830) (lf 123160269340830)) (lf 3162439)) (node (node (lf 1466531) (lf 7896161312436369653788) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 8559955857719852957704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15503777959) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 954846689523949592) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 7527046288075924013086) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259987013) (lf 6125057697579801018376) (lf 57729259987013) (lf 57729259987013)) (lf 1941613)) (node (node (lf 7379454317793297612932) (lf 954857684640227372) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739076749) (lf 9298077839840896450600) (lf 130303739076749) (lf 130303739076749)) (node (lf 15034097868) (lf 1071957875913850894) (lf 15034097868) (lf 15034097868)) (lf 7852597305)) (node (node (lf 46731190542357) (lf 7526983234382605828120) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 7896026217641687826484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117661972889752) (lf 108863999754296) (lf 117661972889752) (lf 117661972889752)) (lf 3359007)) (node (node (lf 1261038683667202056) (lf 6641584557038233780252) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8389107765) (lf 16845684774) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 1153030368606601272) (lf 1925351) (lf 1925351)) (lf 3473749))) (node (node (node (lf 2483200005) (lf 878297595318222876) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 7822230222052832739358) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 1153029265873731592) (lf 114912455598217) (lf 114912455598217)) (lf 1067481769849749676)) (node (node (lf 3020136461) (lf 963869282075697204) (lf 3020136461) (lf 3020136461)) (node (lf 1433773) (lf 7379508371979579588652) (lf 1433773) (lf 1433773)) (node (lf 12544200348022960848916) (lf 129752305074196) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 141304224719069)) (node (node (lf 117108525670533) (lf 7379472332187444281368) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 9298167918430513791028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 127556637229126) (lf 1728715) (lf 1728715)) (lf 3408169)) (node (node (lf 1269899) (lf 9297933718055750565916) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 16375832692) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 1153049061109858372) (lf 7852564549) (lf 7852564549)) (lf 3440993))) (node (node (node (lf 2617319431) (lf 783715955963707422) (lf 2617319431) (lf 2617319431)) (node (lf 128104447385737) (lf 8265060166213724373022) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710789) (lf 108861046964236) (lf 59928551710789) (lf 59928551710789)) (lf 16577880275)) (node (node (lf 1171471) (lf 954875276826345539) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 7822338316140471222316) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 91269531746326) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 84023517546408279848181778) (lf 8264952076524132401176) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 101717107974297) (lf 8265105225299742343240) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305037) (lf 134156257230956) (lf 15101305037) (lf 15101305037)) (lf 3522871)) (node (node (lf 10551816850382935736334) (lf 7822239228152575868956) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 140750240579768) (lf 130854233006136) (lf 140750240579768) (lf 140750240579768)) (node (lf 7986798663) (lf 9076897090125446414440) (lf 7986798663) (lf 7986798663)) (lf 3424627))) (node (node (node (lf 1677795335) (lf 819747502097350696) (lf 1677795335) (lf 1677795335)) (node (lf 1417261) (lf 8264925063722461151272) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 1153049057351761932) (lf 114912724033677) (lf 114912724033677)) (lf 1103514964915290292)) (node (node (lf 149534520999944) (lf 6198808653873847435288) (lf 149534520999944) (lf 149534520999944)) (node (lf 134702591025317) (lf 8264961095818015064110) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430036119) (lf 140751448227862) (lf 14430036119) (lf 14430036119)) (lf 3408145)) (node (node (lf 118208171532423) (lf 9298113859841822457880) (lf 118208171532423) (lf 118208171532423)) (node (lf 417835) (lf 828747552714588168) (lf 417835) (lf 417835)) (node (lf 23623114844) (lf 140753461608484) (lf 23623114844) (lf 23623114844)) (lf 3424585)) (node (node (lf 88255274414891845003001860) (lf 9298122869240100470812) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713432342661) (lf 936831194992132104) (lf 112713432342661) (lf 112713432342661)) (lf 860233) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 1008889885857701912) (lf 1597575) (lf 1597575)) (node (lf 127005875298439) (lf 9297933719155262193694) (lf 127005875298439) (lf 127005875298439)) (node (lf 1477237857281687620) (lf 6789149491433807593480) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 8389501005)) (node (node (lf 80396297311661228071944203) (lf 1135014320024813612) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1360121175480811558) (lf 8265105207707556298792) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 7718215763) (lf 130855843512334) (lf 7718215763) (lf 7718215763)) (lf 206716105719864)) (node (node (lf 86321931657363) (lf 9297870665461944008728) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957927) (lf 7896107282434980642868) (lf 101717107957927) (lf 101717107957927)) (node (lf 761931) (lf 15973417016) (lf 761931) (lf 761931)) (lf 3490079)) (node (node (lf 10268893321) (lf 7822176177757792567324) (lf 10268893321) (lf 10268893321)) (node (lf 1548469) (lf 13154607172) (lf 1548469) (lf 1548469)) (node (lf 1990891) (lf 8707908139066776682552) (lf 1990891) (lf 1990891)) (lf 3424599))) (node (node (node (lf 10000343173) (lf 918820090991370268) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 7379517371482252951582) (lf 57728185999369) (lf 57728185999369)) (node (lf 15638077641) (lf 130855843463176) (lf 15638077641) (lf 15638077641)) (lf 131407344877742)) (node (node (lf 95118293049483) (lf 954870335600754742) (lf 95118293049483) (lf 95118293049483)) (node (lf 1466419) (lf 8264952087519248678956) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 17181081620) (lf 14295916741) (lf 14295916741)) (lf 9445872513900345000124)) (node (node (lf 7822122132367603810436) (lf 8264916047727113371672) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515577) (lf 8265042165009354391606) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 15570960488) (lf 1810525) (lf 1810525)) (lf 3457325)) (node (node (lf 10478164998020038606868) (lf 7527055294175667142684) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516127) (lf 2097403) (lf 516127) (lf 516127)) (node (lf 16443580645) (lf 140751448621126) (lf 16443580645) (lf 16443580645)) (lf 3539297))) (node (node (node (lf 4765048839) (lf 878301993499017246) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160329) (lf 9298113863140357341214) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249052438445024641036) (lf 15973056524) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 8389566549)) (node (node (lf 385039) (lf 1008918479804039244) (lf 385039) (lf 385039)) (node (lf 93091568025198314593337380) (lf 8265096202707324796972) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1540295949585891398) (lf 13959872534) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3326211)) (node (node (lf 100615582834835) (lf 7822239225953552613400) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622761) (lf 8265096220299510841420) (lf 12416622761) (lf 12416622761)) (node (lf 16980353237) (lf 2097390) (lf 16980353237) (lf 16980353237)) (lf 3522875)) (node (node (lf 999903581552459926) (lf 7822320292945868685340) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 614467) (lf 16846274768) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 140753999085686) (lf 16577798375) (lf 16577798375)) (lf 3424633))) (node (node (node (lf 4899282953) (lf 1008898681950724136) (lf 4899282953) (lf 4899282953)) (node (lf 11068532865973856059428) (lf 7896017203845363302440) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8707854109071898132676) (lf 6789077437138304417806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974903)) (node (node (lf 1543675923) (lf 7379400274593406222360) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 8265042160611307880494) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101255893) (lf 127554355527716) (lf 15101255893) (lf 15101255893)) (lf 3277077)) (node (node (lf 7895918115861830975622) (lf 6198817663272125448220) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548459) (lf 10403020812) (lf 1548459) (lf 1548459)) (node (lf 17248821471) (lf 8707691956389057855526) (lf 17248821471) (lf 17248821471)) (lf 3391821)) (node (node (lf 99517413499013) (lf 6641584558137745408030) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 90169080578056) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 128108474212521) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 711654507528044572) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 7527055295275178770462) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490512069) (lf 1153012773199069192) (lf 13490512069) (lf 13490512069)) (lf 110016824868412175078228012)) (node (node (lf 11476787339) (lf 878301994572759086) (lf 11476787339) (lf 11476787339)) (node (lf 11745452199) (lf 6715398563727063498796) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 140753461428238) (lf 14295916691) (lf 14295916691)) (lf 2056427)) (node (node (lf 117108525670547) (lf 7379454317788934766616) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 7896125296833490157620) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 108864805060676) (lf 1827037) (lf 1827037)) (lf 3260709)) (node (node (lf 12416393353) (lf 6420241642551826022428) (lf 12416393353) (lf 12416393353)) (node (lf 12685058221) (lf 2056400) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 9003074058645175894072) (lf 1990819) (lf 1990819)) (lf 3391835))) (node (node (node (lf 11074117765) (lf 963877533110681628) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 9297978755151535980574) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560226109437932765320) (lf 8707908112678497615880) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 24696946792)) (node (node (lf 112710479093893) (lf 918844280247222339) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308936883) (lf 7822239236948668891180) (lf 16308936883) (lf 16308936883)) (node (lf 16443482325) (lf 936856484565254164) (lf 16443482325) (lf 16443482325)) (lf 25636552766)) (node (node (lf 7822230220957885309060) (lf 7527055291976643887128) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825655849) (lf 9298077847537477845046) (lf 3825655849) (lf 3825655849)) (node (lf 6510321693) (lf 16510484598) (lf 6510321693) (lf 6510321693)) (lf 3457327)) (node (node (lf 990878240020267148) (lf 9297942725255005323292) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292335) (lf 130852890828836) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 1153055658313941062) (lf 15906676933) (lf 15906676933)) (lf 3342701))) (node (node (node (lf 13355786375) (lf 963857187447791646) (lf 13355786375) (lf 13355786375)) (node (lf 3020251147) (lf 6641602578033813061672) (lf 3020251147) (lf 3020251147)) (node (lf 114912724082885) (lf 6789140486433576091660) (lf 114912724082885) (lf 114912724082885)) (lf 139104664576213)) (node (node (lf 783713206178758790) (lf 1008922877850550356) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740197) (lf 9298167914032467279916) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104419007622332438) (lf 134150485868566) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3482023)) (node (node (lf 118208171548823) (lf 7822320290746845429784) (lf 118208171548823) (lf 118208171548823)) (node (lf 833265998702641304) (lf 9298167931624653324364) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16980353181) (lf 6789149506826970382372) (lf 16980353181) (lf 16980353181)) (lf 3195205)) (node (node (lf 319523) (lf 7822338307344378200092) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 8707493781512778776584) (lf 1663171) (lf 1663171)) (lf 16040911047) (lf 3187075))) (node (node (node (lf 110511187370119) (lf 1135014319756378152) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234469) (lf 7896026211044618059816) (lf 11611234469) (lf 11611234469)) (node (lf 8707854107422429315212) (lf 108861181181966) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 135805928259798)) (node (node (lf 12013723795) (lf 8264843990133075312664) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 8265060175009817395246) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101255833) (lf 101166210285606) (lf 15101255833) (lf 15101255833)) (lf 3424537)) (node (node (lf 7896026205551422750854) (lf 6715326497336932417564) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 140747891376140) (lf 1564827) (lf 1564827)) (node (lf 17248821457) (lf 1098992669428711462) (lf 17248821457) (lf 17248821457)) (lf 3408207)) (node (node (lf 8412490009117514285188) (lf 7822176178857304195102) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5839069255) (lf 108860778528776) (lf 5839069255) (lf 5839069255)) (lf 1049465172316979368) (lf 112163272884259))))) (node (node (node (node (node (lf 1138821) (lf 900803493190197272) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 6641602572536254922782) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 134149546344456) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906726059)) (node (node (lf 756688309476966532) (lf 878301994438541356) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15906218149) (lf 9298059825442386935848) (lf 15906218149) (lf 15906218149)) (node (lf 22414934030) (lf 135249460641806) (lf 22414934030) (lf 22414934030)) (lf 7986913385)) (node (node (lf 46731190509587) (lf 6641539518842936737816) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424767508503) (lf 8265105211006091182126) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101141145) (lf 135251071254566) (lf 15101141145) (lf 15101141145)) (lf 3473693)) (node (node (lf 31337759285257) (lf 8264852999531353325596) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 10403102742) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 140753461624870) (lf 1990885) (lf 1990885)) (lf 3375445))) (node (node (node (lf 4630585349) (lf 774708756574732316) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 6715425577628246376478) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512009) (lf 9076626821371245559816) (lf 13490512009) (lf 13490512009)) (lf 139104127393965)) (node (node (lf 3020005387) (lf 878301994975412276) (lf 3020005387) (lf 3020005387)) (node (lf 16040452263) (lf 8264925065921484406828) (lf 16040452263) (lf 16040452263)) (node (lf 51132995510293) (lf 107762072190996) (lf 51132995510293) (lf 51132995510293)) (lf 1711436585126035516)) (node (node (lf 99516071190661) (lf 6420241640352802766872) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968320663) (lf 9298113875234985246772) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 135253084520516) (lf 1827027) (lf 1827027)) (lf 3260711)) (node (node (lf 1286299) (lf 7822194192156302082076) (lf 1286299) (lf 1286299)) (node (lf 16980091037) (lf 1949723) (lf 16980091037) (lf 16980091037)) (node (lf 7047258149) (lf 1098992671441977412) (lf 7047258149) (lf 7047258149)) (lf 3318163))) (node (node (node (lf 1105927) (lf 756694358199435294) (lf 1105927) (lf 1105927)) (node (lf 11342749833) (lf 9298059819944828796958) (lf 11342749833) (lf 11342749833)) (node (lf 13758980235) (lf 8559955859918876213260) (lf 13758980235) (lf 13758980235)) (lf 16577896691)) (node (node (lf 918828891447050372) (lf 1008916274136809539) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638579237) (lf 7896107278036934131756) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 140753461477396) (lf 121510330671253) (lf 121510330671253)) (lf 17249042656)) (node (node (lf 47830433718279) (lf 7379508360984463310872) (lf 47830433718279) (lf 47830433718279)) (node (lf 3825541145) (lf 9298167919530025418806) (lf 3825541145) (lf 3825541145)) (node (lf 6241755165) (lf 135255500439656) (lf 6241755165) (lf 6241755165)) (lf 3522869)) (node (node (lf 1288046537603203086) (lf 8264952078723155656732) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1548473) (lf 140748629696550) (lf 1548473) (lf 1548473)) (node (lf 7986815079) (lf 140753864622196) (lf 7986815079) (lf 7986815079)) (lf 3457393))) (node (node (node (lf 13355901063) (lf 774711505823563816) (lf 13355901063) (lf 13355901063)) (node (lf 11745452171) (lf 9297933724652820332584) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871693) (lf 1071957875779633164) (lf 130305886871693) (lf 130305886871693)) (lf 1135041812513980628)) (node (node (lf 783713206178758790) (lf 1135030259721961539) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573461) (lf 7379517380278345973806) (lf 134702322573461) (lf 134702322573461)) (node (lf 16577716439) (lf 936856484699471894) (lf 16577716439) (lf 16577716439)) (lf 3293449)) (node (node (lf 118208171532435) (lf 9298077831044803428376) (lf 118208171532435) (lf 118208171532435)) (node (lf 516147) (lf 16845438984) (lf 516147) (lf 516147)) (node (lf 1843297) (lf 9002839860469435924516) (lf 1843297) (lf 1843297)) (lf 3211591)) (node (node (lf 1351717) (lf 8265096193911231774748) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 9002677715489687502856) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1908841) (lf 3441021)))) (node (node (node (node (lf 1138823) (lf 963853888912908312) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 7822194193255813709854) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 6789140484234552836104) (lf 40136939708425) (lf 40136939708425)) (lf 8389501035)) (node (node (lf 900812294652502150) (lf 963864884029186092) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8707709974640019669132) (lf 7896161319033439420456) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15034097864) (lf 9002839848374808018958) (lf 15034097864) (lf 15034097864)) (lf 206716105818216)) (node (node (lf 46732801155093) (lf 7822131139562495524888) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 8264961099116549947444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159665246360) (lf 13960151096) (lf 123159665246360) (lf 123159665246360)) (lf 3408159)) (node (node (lf 84122774184073) (lf 6715371533333206204444) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094009373) (lf 12348489755) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 1044949475108126776) (lf 1990887) (lf 1990887)) (lf 3539285))) (node (node (node (lf 4630683653) (lf 819740898585133084) (lf 4630683653) (lf 4630683653)) (node (lf 31338833158153) (lf 7896017198347805163550) (lf 31338833158153) (lf 31338833158153)) (node (lf 15638012101) (lf 936857583271591944) (lf 15638012101) (lf 15638012101)) (lf 1135037413930401964)) (node (node (lf 5167620109) (lf 1008905279020367907) (lf 5167620109) (lf 5167620109)) (node (lf 1433769) (lf 7527082324569524437036) (lf 1433769) (lf 1433769)) (node (lf 12544308438262509879316) (lf 15973122068) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 141304224653533)) (node (node (lf 117110136348821) (lf 7527046284777389129752) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 7527172402059630149686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 134153707094086) (lf 2056395) (lf 2056395)) (lf 3457321)) (node (node (lf 1286173) (lf 6641611578635998052380) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 16510050422) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 130855843971142) (lf 7852564517) (lf 7852564517)) (lf 3473761))) (node (node (node (lf 4764803079) (lf 878297595452440606) (lf 4764803079) (lf 4764803079)) (node (lf 12416524425) (lf 9298077834343338311710) (lf 12416524425) (lf 12416524425)) (node (lf 59928551710733) (lf 13959790604) (lf 59928551710733) (lf 59928551710733)) (lf 16577880243)) (node (node (lf 2080497675) (lf 954875284275494988) (lf 2080497675) (lf 2080497675)) (node (lf 64325255864341) (lf 7896125292435443646508) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003847) (lf 101165136543766) (lf 65426781003847) (lf 65426781003847)) (lf 3219847)) (node (node (lf 84023517546404981246148614) (lf 9297969744653746339864) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639145) (lf 9298122893429356281928) (lf 12416639145) (lf 12416639145)) (node (lf 16980386013) (lf 135255768875116) (lf 16980386013) (lf 16980386013)) (lf 3359035)) (node (node (lf 105014031999119) (lf 7896026204447548293148) (lf 105014031999119) (lf 105014031999119)) (node (lf 1597507) (lf 114362363895876) (lf 1597507) (lf 1597507)) (node (lf 7986798631) (lf 1153055660595642472) (lf 7986798631) (lf 7986798631)) (lf 3252619))) (node (node (node (lf 1677795333) (lf 878301994170105896) (lf 1677795333) (lf 1677795333)) (node (lf 59926403964965) (lf 7379508369780556333096) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323533) (lf 1153051256375050252) (lf 130306155323533) (lf 130306155323533)) (lf 1135041811574325428)) (node (node (lf 18253725708) (lf 6346382606463792283672) (lf 18253725708) (lf 18253725708)) (node (lf 134702591025301) (lf 9297978763947629002798) (lf 134702591025301) (lf 134702591025301)) (node (lf 16577650839) (lf 91270471270436) (lf 16577650839) (lf 16577650839)) (lf 3440913)) (node (node (lf 118209782210711) (lf 8265105198911463276568) (lf 118209782210711) (lf 118209782210711)) (node (lf 11584834534455200006170) (lf 114359612276744) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 23623114844) (lf 1153055656032239652) (lf 23623114844) (lf 23623114844)) (lf 3457353)) (node (node (lf 88255274414894044026257412) (lf 9298167905236374257692) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747289221) (lf 9002686722688942260232) (lf 117111747289221) (lf 117111747289221)) (lf 860201) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 1008913529116033048) (lf 1204363) (lf 1204363)) (node (lf 6715398561535624495238) (lf 6641611579735509680158) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1477220814650114056) (lf 936839991085285384) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 8389500973)) (node (node (lf 9597722763) (lf 878300895061114926) (lf 9597722763) (lf 9597722763)) (node (lf 1360112928808026126) (lf 9298122875837170237480) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 5704933395) (lf 140751448162318) (lf 5704933395) (lf 5704933395)) (lf 206715971502136)) (node (node (lf 99516071190675) (lf 6346436649659320827928) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 8265042163909842763828) (lf 101717107957911) (lf 101717107957911)) (node (lf 761883) (lf 134152767569976) (lf 761883) (lf 761883)) (lf 3522847)) (node (node (lf 12416393367) (lf 7895963154052764991516) (lf 12416393367) (lf 12416393367)) (node (lf 1548461) (lf 13288824902) (lf 1548461) (lf 1548461)) (node (lf 1925315) (lf 1071984267011883064) (lf 1925315) (lf 1925315)) (lf 3473751))) (node (node (node (lf 11074084997) (lf 918841536836894748) (lf 11074084997) (lf 11074084997)) (node (lf 10920940896786378424328) (lf 7822239229252087496734) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14027399305) (lf 1098992667415445512) (lf 14027399305) (lf 14027399305)) (lf 16040935598)) (node (node (lf 112710479093899) (lf 963870381587324982) (lf 112710479093899) (lf 112710479093899)) (node (lf 3691421747) (lf 9297969755648862617644) (lf 3691421747) (lf 3691421747)) (node (lf 16443416787) (lf 936849887495389204) (lf 16443416787) (lf 16443416787)) (lf 9445872513899808129212)) (node (node (lf 7822230220957885309074) (lf 9297933715856727310360) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772813337) (lf 9298059833138968330294) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321749) (lf 15839395948) (lf 6510321749) (lf 6510321749)) (lf 3522861)) (node (node (lf 10478164998020038606860) (lf 7822203199355556839452) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564855) (lf 747687708499165220) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 1153049061244076102) (lf 15638241477) (lf 15638241477)) (lf 3162467))) (node (node (node (lf 9597689991) (lf 900806791725080606) (lf 9597689991) (lf 9597689991)) (node (lf 8560118005452542083208) (lf 8265105202209998159902) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249124496039062568972) (lf 134149814779916) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8389566517)) (node (node (lf 3154370575) (lf 1135019264605519939) (lf 3154370575) (lf 3154370575)) (node (lf 93091568025198314593337364) (lf 9298113870836938735660) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1540278906820018198) (lf 127553416003606) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3350935)) (node (node (lf 118207768879251) (lf 7896026202248525037592) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622745) (lf 9298113888429124780108) (lf 12416622745) (lf 12416622745)) (node (lf 14832803997) (lf 135256305746036) (lf 14832803997) (lf 14832803997)) (lf 3350935)) (node (node (lf 999903581552459918) (lf 7896107269240841109532) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 680003) (lf 17181573275) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 1153056760912593012) (lf 15638257863) (lf 15638257863)) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 1008913530189774888) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532857727317475340) (lf 8264952085320225423400) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8117504253868195217548) (lf 8559964868217642598414) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986667575)) (node (node (lf 10134659219) (lf 7526974227183351070744) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 9298059828740921819182) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150857) (lf 15973253156) (lf 14430150857) (lf 14430150857)) (lf 3277079)) (node (node (lf 7896026205551489900690) (lf 6346391615862070296604) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548443) (lf 16845471756) (lf 1548443) (lf 1548443)) (node (lf 141302345490641) (lf 936856485773213734) (lf 141302345490641) (lf 141302345490641)) (lf 3440973)) (node (node (lf 125906229502117) (lf 6715371534432717832222) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 91268592222216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 128108541542600) (lf 3473791)))) (node (node (node (node (lf 7158066364012550996100) (lf 878288799225069596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 7822203200455068467230) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514274869385) (lf 936849886690082824) (lf 110514274869385) (lf 110514274869385)) (lf 139104127639757)) (node (node (lf 13624270987) (lf 1008901980485435427) (lf 13624270987) (lf 13624270987)) (node (lf 11745452175) (lf 7379481350381815316524) (lf 11745452175) (lf 11745452175)) (node (lf 16309215443) (lf 9076897040647423164430) (lf 16309215443) (lf 16309215443)) (lf 2072701)) (node (node (lf 117110136283283) (lf 7527028270378879615000) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968418983) (lf 8265060178308352278580) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 13960249412) (lf 1810643) (lf 1810643)) (lf 3309861)) (node (node (lf 828746454143238280) (lf 6641602571436743295004) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058205) (lf 15570526312) (lf 12685058205) (lf 12685058205)) (node (lf 8929278100447367282850) (lf 140753461772344) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440987))) (node (node (node (lf 13221601413) (lf 1008913529384468508) (lf 13221601413) (lf 13221601413)) (node (lf 12416524455) (lf 7527172388865490616350) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 1153049057083326472) (lf 1663051) (lf 1663051)) (lf 3014764)) (node (node (lf 112711552835717) (lf 918844288233209928) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 7896026213243641315372) (lf 12282388627) (lf 12282388627)) (node (lf 14832803989) (lf 1044949472692207636) (lf 14832803989) (lf 14832803989)) (lf 25636552766)) (node (node (lf 1237015) (lf 7822203197156533583896) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 8265096208204882935862) (lf 3825655833) (lf 3825655833)) (node (lf 6241820749) (lf 2097360) (lf 6241820749) (lf 6241820749)) (lf 3506479)) (node (node (lf 990895282651873428) (lf 7379508363183486566428) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292319) (lf 140748495478820) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 1108013065641574504) (lf 15906676901) (lf 15906676901)) (lf 3285391))) (node (node (node (lf 10134610055) (lf 1008895937332641822) (lf 10134610055) (lf 10134610055)) (node (lf 7181033515) (lf 6715389554328785485864) (lf 7181033515) (lf 7181033515)) (node (lf 130306155323595) (lf 1071946880663191564) (lf 130306155323595) (lf 130306155323595)) (lf 139104664576181)) (node (node (lf 86871016292486) (lf 1135023662652096579) (lf 86871016292486) (lf 86871016292486)) (node (lf 101716973740181) (lf 7822230230848925761582) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134471) (lf 135249997512726) (lf 14430134471) (lf 14430134471)) (lf 3514795)) (node (node (lf 100615582834823) (lf 7896107267041817853976) (lf 100615582834823) (lf 100615582834823)) (node (lf 516157) (lf 9298122900026426048596) (lf 516157) (lf 516157)) (node (lf 15101321431) (lf 8560036937906308562980) (lf 15101321431) (lf 15101321431)) (lf 3260741)) (node (node (lf 1351843) (lf 7896125283639350624284) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 5534662808028219293704) (lf 1728707) (lf 1728707)) (lf 16040911015) (lf 3219847))) (node (node (node (lf 110512261111943) (lf 783720896249823267) (lf 110512261111943) (lf 110512261111943)) (node (lf 11611234445) (lf 8264961092519480180776) (lf 11611234445) (lf 11611234445)) (node (lf 8707854109071898083468) (lf 13959806990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 135805928259766)) (node (node (lf 14161207443) (lf 9297861658262689251352) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 9298077843139431333934) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430052505) (lf 108862791794726) (lf 14430052505) (lf 14430052505)) (lf 3522841)) (node (node (lf 1253401) (lf 7379409283991684235292) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 10403037198) (lf 1466539) (lf 1466539)) (node (lf 1153045214564942032) (lf 1107999868683468838) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440975)) (node (node (lf 8412526037914533249156) (lf 7895963155152276619294) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 13959757832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 128108541313192) (lf 116561319460899))))))
set_option maxRecDepth 524288 in
private def p27104 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ec04742ff80c6101217dc2ff06e60bea275c4eb08013c7e21585b70bed05ee0198087001e031a0bbc17b002205da78dcf1b1e3a33d41178d109e3b08cc11a8cf09e3730045fc823117e93c660ef803d03f119be07b81328cd719bc2c3866a8c63005c05b8e168c5f18c42c2862e9e2f10dc2bf4f158912153423f4f138fd21cd63e487348e6f1d6439b4f1184b60a62787c5c5040112ee25d85329e1b180c31a4f0b812e030a784c3bd06513c1e07b81749e0b160c781c5850c693c0606a8c949def02c44f047339dee1cca77fc6470fc53bf607b81389df704bc17c4ef9812e0382342c097018d1a06340858f0d093bde3f287f29c6306a47188532823b0474779421f8bc6087a3fdc0e104c6025c14747558ff60dbc3ac87549deb1fd43a5c7d70e953bce2ab8dd88383069c0e04ef1877218d2777c09701893bb604b80de85bf0b7c0994eeb83c6098c00f4ee9860a0822773c0130b3d3b961e9805507fd3b8e15486369dc30ae41c24cff832a33fa76fc043026903fe07f84e309411f7e3ef86e48fdf1fbc3f887869dbb004400b80de9db712ac3f3878b8fae1e2a76cc3d9086200e41fc4ed7885e17da76ac5d30bf13b4e0ed8e7d03dd3b463d5856c8fab1f9c34986db8db61f52767c53b0d410f961e883e48ecb1f743b241eb83b607aa766c05901113b2e1c686a29d93174c2fb46498d36192429945a78596169c01681ec9d8f098404e80dc9d8b199435a40cb81ee04d2064c0c9000e032a708c3bf1c213b0e0d183ad02860722760c1a30762035c0e5465d8cc219742cf4ebf8ce61aea22dc3910c361a9a0eac1a903a9115e22b851508b53af62a286151be91ade7418710827b156435b41378d321ad435b86470b76167a048c137001204f2047c091000a023a67fc059011d334e02183f498e7005c008856301bd1b3e37286cd80061b3c36646fd8ade1b04204cde90f51100e3d6831b8fae1bf2072c5b707e5012e025804d009e012402380e518fa334c67f82a503c23ae469684030bc634c43458d0d047e0c6c10b44039d7234b40f08ebd043e3434193868b1a610396025804d0092011c1ed8403170e31cc66682a50bca03942048e970ac60efc0ea4403809a0124023840318fe340415285e51d723a5c75e8d35064e343c3458d3c9d7b078411f831b04393aee262850a9d7307842ec824304353ade2da85f89d6b0b041c24eb385720caa758c01702e93abe07b81788807011c1ed84029d5b11ac2464eab893214ca754c5c5008a0fda3b0c7a70ec11c6e3ef871a880713b421084029d4f175c74f472181f20e1236bc6d70e4102860d680a085470a8c14e83849d4b027c06f4ea387b6100a74fc3db080938061ed8ea28dc31c5c2b786e10f691c3674f870c8f0338043c04ea38bca1012750c0fd02e5377e2a88dde9d3f1fc43d4412d825a047400f4e9d8b2a19a2092c55702493a6e742856e9d330f6c2f284089d03069c7404e9783c2179410f4e7f8a9a122423b47cf834e39fa3bdc7f10ef51d7e089875f0deb1efc37a47bb8f9e1eea74ac54f0aa2278a749c6470ccd3a462a684768e8f1b843a34e8f8a9e0e84746c6990d6d3a2e3ef875c8f231fc43c84e898e061eaa36ec6dd0f013a1e3f287329d0b37c43d547998f661e62741c6db0f2939d60d38e749d03156c73fc399038139f63b087a70e3d39ee2ac847c9bc3156c6f04e798e8a1f5c3824e758aba39d273bc1a9035a037a73ac3a7038139ce32b838d0d4939c633a8e6a9cdf397c31f4e6d8e8a1f5c3f346018baa17da2ffc5ff0b061802735c5ef1cc539a61a181e919e1396e1a18d151cb63442733c5830b0a18ca732c6df0fd51f8e2ed867e8dc71fbc2f786e30f82190236cc7e30c2e1b643e186429cc71aec730c6411cbf1fbc3f887c09cbb1b8c3f786c09cb7174c2ff4e59876a28d272bc2ad1415395671186171ca71fa431f87c78dba1f1a711c38f1c4539461d783391c29393e6f487e09c9b37c471ac38b1c69392e1998e4986fe0aaa723ce0712fd391605e81c09c87078c0f283848e471c8c3ee875a9c83111c2994e3f8d320e9431386b89c7b17bc3204e3b844e33e271cc05f01bd38de3718749061d38d62a486570d4938ce36e86f101dd1c0e3f287029c6303fc0ea47438fca1d0a717c3dd07be14ca716c2b705ad38ae24984ae9c53124c26c4e279be6190a712c61704f1388e2a486170d4d388615c8e1f84c20e741c24e1d834215240da4de58722185c31f87c10f861b8c36c877b0fc6379270dc39f0246376270cc6e30f22136270bc1c1037a0e7c09c4e15856e0c3a709c5490d4938460d4815b03a9383e2da85f69c1b17041fc4e0b8fba1c8a31cc0a301dd18de31b858d0c71382606a8c849c0f034c6f640e381c6003c0724e058dc61fbc3db4e038cea1af23dbc6750d751b2e36587b70b0138063e487f69bff1b046fec2991bf71fdc39ec7c90e7937e614c87c10e731fc439c4df781ee007a0ebc1a903ad37d631f86a71be71f0c6f8c7e50fc537be3f8870c9bdb068c1da86c1039637ae3fc87158f661c526f4c7f10fdd379e3f787f70dc61b743f087811bcb1a9c6f1c515090937860d380c11bbf0e8c0e046df8dbe1c226eec1a1015a06dc6edc0ef0ddb1c0c3f286ec837f16542c283a70aba376409286b9024619b2092c1a7024a06fa6ecc1a7037d) (ReplayFast.packedGroup 6 0x3e6607b819300763e626fbc05f1bed081e2e88206864f19b433382b9064d3f6607c82c29ec3017c7b0817c9faf16e476a4fd58b2a19b27e9c2511f653f463a7873104f13f3e01e81fc9f7f0f141c245c58b8a3efa125c04104953f362b181d69f97192c1614fc98afa12327e3c0410b860bcc0ff4fc5807e0fd27e1c5c5008a0fea7e0c5950b0a19b27dfc04507f13ef627284df0a651bd637a81ec9c97130c66942eb8086392a125c24b0b720bac0ff4fb9859a3ee27ddc5b107c93ee62d781ec9f6f11143054fb585720cb237ac6f502253ece21a85fe85d30a0c17481f89f63179410d4faf84fa0e12766c1951d993eb601782cb03d90c0e029830304113eae2be848e9f5316e40fe4fa78ec61b5c0f64fa58b8a07fa7d1c7550d793e862e281fc9f3f0a140fe4f9d806e07e238ec44b09151bd637a871c9f3700e4219808a9f33131409c44bf82460e7c2ad8dd888ff172c116820688f311e4290847e897312fc25c4f978c0e3e327cac2b905e93e4e2f1821a9f230e5417b44c989920fea7c7c58d0c513e3604c826a9f17399c76a4f898ba63e127c3c29105653e162d985f89f07153c3584f81862e05e27bfc033010d3d761dc83cc9e87153423a4f358a5215fa794c3991bb13b5e1dd81d09d9317547a34101857e0402762cf3707fd0906120805b0fad392e2648e0c9c8b01747514e25888e0282394c3bd1c951b4e36987288ed31da47a04e178b6617da6eece671d911fc62ba85328fcb0efc3eec56103ad1f5e15385df04351f3637a80028f931794203423f835a3ca210ec23f04391ee60d38e168f670e3c6ee44c78bb6131a0dfc69d037d1ec61c88e248f4f066c79a47a58b663d0a3d1c0551eb90b7e07c82de8f431a64762479f8b6e3b5a0dac1a10369072e0d181ca8eb3156c72241ef83b607ba0f6c1db03d906de0d081b6837306840dc41b1834206c20d9c1a103650fa61e883e8839b068c0e641c9834607220e3c1a3038d0ffe1e983fe840f0774103474d8eb21d3238bc7590e2d1c2e3ac870a8dff1d6437f46f38eb21bca374c7b30dd11e0e3d987b08ee31ecc3c147578f661dc236ac7570da91b4e3d386d28ef31f243bc476f8f921dba397c7c90e5d1bc63e486f08c8b1f5c322476d8fae1db23a2c7d70e891b463f286d086df1f941b747758fca1dd23a8c7f10ea102563f880948e931fc43a446c98fba1b22322c7cd0c8916063dc85808a371e9428d479d8f3e146a3cdc7a10a351d463cd851a8dd31e8c28d46d18f3a146a1b7c75106dd0256374809480071b4400146c98d92000a369c6d300051b5636a80029e5b1aac2dd8f2c9efb16543154255833a09527a0c0551e810bfe1ed82fe9e1f077c78740ff87be03fa09ec6990279169e11885a699a70f6466940e587b203926efc1a71bbd3a562a68e94820306ac080426b83c609aa10dc1e1043508660f0821888930f7422441bb834e06ea0dec1a70379070e0d381c28403077c10041ff83be07fa0fdc1df03f507f60ef81fc842f078410b43f587b20fd21fdc3d907f5182e34e860a8d6b1a6435a46b38d321aca358c6990d61101e1ed84068587079416144a187be12820fcc1df03f1074e0d481d283b306a40ec41d18352074235cc6990d71384e1c98e1287ef0f641fb43f387b20fca278c5e109e13d4e0f18f529d2f01a474b4ea987b23aa271fc5591c7d3dee1bf837b06553de600f859104353dde0a9801e9eeb04cc7b9c0170185177602e85dd1d3d3d5602d8241010d38862de8f548ea70ef471047098e120dbc3d987528e571d5c3954f71888e11ea18ac31507093da602b8f689edf176c33e4f6d80b23db2198c03908620cc27b6c1790012021a7b5c09f01c13da6043800701c108760f0821d04360c5415146318ab618c2275c5e109d53d9e2558f658f561e263f287889d330a9477c463b80d23a62263c63b0cf912ee26384ba87cf0f441f3420983ba08227a9c6071ea50c9e1d08384843f01940f08327043d1e5628d87950fae1e7a7b1c5e30cf91d763ae8078897312e429944f187b6019c27884069e43014c790440587b6017420247bf809e060407a87be9ec3005c07347bf8616134c3df8f40811b066401a808c9e7f16dc2618f3e8e9f1fc43a7836e9ebf16342fc4f5d86063d027adc199006a02227acc035010d0fe61ec83f89eab0f6401f8f549e670a7c1c245cf83ba173a3b4cf330ed13d5e00b800901853d5623983f688e311c423285329ea70a7c140809d04d50c9618f832507093d462ea85f89e9f078410e4f4d8132007a774c1dd009a173e2e78ee89e97180c3164eaf87a2009c1f3419183223aba79fc3d91e7d1f7e13483848ebb1f7c3ae4f4983ba173c18582089e8f191c33e4f3f80863cfa7a2c5d91e87090c2fc4f4183ba17441044f3f885e0fe279ec19d049e023a79dc005002a170426083f89e73130c09a4289851209fc1c24f379d161d9a79ac4c505de04e2799c7a70e513cc629484749e5f176c3f1863b8b2a18ea274c4e909c614ca796c62b0b2a199a700c0691c013cae2e084c11db138361ec8e0c9e5300ec00b809905be0e12373c0790f4e1b9a198c19500b20232197c32f06f20cc22d3c1db0b4d3c9e33382bd0cd53c96004800502e53c8e002817488030f6c2004f2183ba03d40c1830304121efe0a787270def1efc37b425584aa)) (q (ReplayFast.packedGroup 6 0x2dc674d86a696df00f4892423d847a2e8a5b5c28b08de03225b4cb69177644ba5b4cb6d22562dc211ed11b044214c42928bc1177e2da42df86f5050e00f402284771e7208f45dc8b7116d608ac5b6423d97822da411086f5000a2efc88d87d7047a2dbc5e6823517b108f62df823c96d32efc88d822116d22f1c5b6912b176e2dc25e3c22122362efc5b48bc7176e44ba5e3c22122362efc5b48bbb176f16cc8854b69976e2da45b5822316d92efe5e0911b04422f445e385b30bf217641e58bbf16dd2f46110853106ee14942df86f5050e00f487d804508ee0f2c35a862e978f2dbc679823317a12efe5df8225178d3ce67af91209787010c79c4bc1a2362d9488f82211f662e4411a8b9e97732f0c8964bb7977208bc1148bb697732f041128bb8a25f2f241198bb8977708d45dd512d979208b45e04bc3846a08a45e1512b846208d45b44bbb96e208bc5dd5129831e021a893cf89055544962df828d03f9446e893911b0f4a2e2a88dd11b172208841119124a24f446c1108b91173e08c4892511b833a446a3d2c5d90f4944965c480370de9448e21d85fea24316cc316511f87962eca880c1ab035a440288dd11b173544765c58227173d446e1108437011d1bd614390a28b5f16bc16886f48bf716e412485faa23300ec061511784a617fa88ac0330115444e29881a70a4a06b406480c3007e11d2887c2a5221d444628384fd0801443e0d681a900c2039a886c54907261a9a7d8c0691f613ce60d581a71e711f363db8deb1d85044e3e681129e43174479051018b12162c00f442d8b7a00e42169100a1fb43f45ca510b8bb217e274ece9d0c5544262b79107a0b21ea211ec5d904790bce02082f2847b08f42fc5105885211ac26083f287ff013c1ff51038356069c0208134a20311ac1fb50ff934602bc56150fd972e10345cf4f1f8ba63c7a5e7c5d904352de65bc8451179d071e0a281c68f4315541d087a0a1f70bb40fd40b3816606da87cc53d203905b673a803b1e4d059e0b3816d003d144627984990a210bce17990d2a1ef0f641ee8474a1eb197c331859ea1e71edc204856ca1e301c407950ef84b6035487250ed877e158c0b781d4a1d7163c2c1866ca1d314f486b50e7877e056c0e8415d8ac605740ea50e5876637fa871c3bf02d60742870c53d21bf435c86ece890add1c3606981cb0e1a15c286dc57101de1ed637987b4a1b301d4079427b8dc2072a13bc27b06c609da86bc38f015a06da86ac20b065d431e1d386b4a0fb157483e4f278aba431a736cf2705e90b6e73682daa1a7170c10041238aba048a22dc5391d36116a868c6171bcd433e338832aa19b19cc71450cb8aa2386a091c123218d432632c853f20c1431e1d38dd8a18b0e9c73a846f0279423632b83910c2e1a8c3f387e90e8a1cd48464b4b8cae19645a547418e921d0284fc54f213d37f66fe86c2a187178c10c50c18762096c06890b0a17f0ee415950bd83d20d0c2f783cb1ac5379e1da80d31bcd42ee1cd86c51fc942e61cd8e8ca16f17bc54350b185321cf48585099876a19e484c50b5872a0d5c1e650b380c2085a858c7f720ad42be2f78dcaa15b195c34950ab89e21f24195506fa0de1f9a854c127003d429e3a38696a14b0e240f4834305b5379e6f386c0a14716fc0fe503d820640f2850c6c50d6a3a347eac5bb1faa18b284fc6c51d1942762a286a69f4719d47d1464d8c9a12823eac7d51c25426e34990050d7d42660a586c31bd6073284bc0a30a6a070284ac065042d424e2df81faa1231c5439f508f9c9e405a779c3991de542360f4827505ab0db416a508b87320f32844c5db0c69421e29b8568a10b07ec841c5c30b7e1ae2840c2af13f141fe12d8278a0fb0e9c746507b8a8a116a83cc3a7024941de1b382d6a0eb157c2bf50738b763d2a838cde920891d1e3a387daa0df1e2c257506d841e3c22835c7ed201d41a6194832b02c6131a833c2b113f1419670287a8a0c719d4349506189261fbe33984af0fde1afa82fcde920bb0ed4822505b8fc241666f49057876a1b0282ac5bd07f1414e37487eaa0a3082c1944ffb8a821a4c7fd86a49deb19e41878ef50d7d413e2f78694a09b1d2c388504b8bbe0862824c6750d7e401434850478e161e3a822c6730d7d410e3f386a4a08317bc321503f9cea15741458e8ca07b194417c503b840a0c32599c6730cea2cca81cc441090940de09482f8a06b17bc3484ff38b0e3fca819c3430cb217bc6cc50318cea40be80387b6a05b0cfc33a87b70caa401a815c9db2053150473950278c2a39be73786c0a04b158470850238cf23e8e15b8fa2a0430ecc1da8a1a8f0b0ed435f8deb0395134606b84850efa1e1436e86d10e2e1fdc0e684d10d85407e2209018a03b042c0da501b9be239ca80cc6c10f02121280bc5410caa1a9280ac7e920271de4808c44108b1403e32a8e12a01b04bc6ec500b8cea3752804ce4f0d49401e34990058db61fd2801ce4f0f6d40063c584aa896f12dc2994fff8aa23ca27fec6790d7d06e608881b89ff71b6c3f347998f321fe27fcc6710d7d3fde2e181fa9feb1f9c36d86969fe716543144ff1808207e27f7c13f0ce20cb27f6c5b903f53fae2a887ce9fd315440e04fe780ce3a8a7f2c3b706a20f327f1c6f10e253f861de831505553f7e0c78f069fbb16e47edc03703f9) (ReplayFast.packedGroup 6 0xf2c8f34ba183ee16d417b433b85720cec19681d116cf178c030821a867706a415c839d02b605ac8fa8eb91e3609f41c28b67172608d45d04307860e250c576807106762fe2183d225060e0344489833b1a290c1e5ef91a5060e321a8ffca6d240e2802750cea115da28ec4ac80d100e20d1c63c8bf900ae48dc0434ea1867a47fc67e8205128601c40a18bf9199e016475091f4a0d70e4c70e870b20d548de00380dca3ff47fc511523580ae3be2919c5ed0c8148a69149231a44a2bb2914d2291286288c038922f8676050c6678bf91e4a01640435229a4520eac67e833b1bd6244a916c4a10a6548ae1128cf0a45308149125227876a3eec0a591bea44b481c51d5223a44209f41c28b6704522e32910d221045e08a4677522197ee088c5fa521fa43e08ac1148c00a43f340c11a8bf6a43b29b453f8a01075637aa90dc3b3208948662c385f8a3ff08148ff5217873a485636383cca42718dc68a42e385c60e1263bc2bb070931d67b481d097bf2f7c63a823518ed484638a87f90d8547d61ce805923ea021a905c3b32415483e1188ceea41b0e747aa91f583ea47d2905c6bd0fee1cf48fb520980b205e2188c74b06211bce07886410de61f2a903c3b11bd546c61ce83852362049c7754ec7972231e41c2805f1d8d48163c486faa40700240bc520180b63e4a8ffc33d19f947f61dd839d079937ae8b58deb20ad41460b59050a3f705bc19651f980e606328a7c557229d304e6098227187d47de06a829aa3eb00d417a51f382f247c615d80f705e947be509916b154d447e33a8aec9eef0ae488f913722d63ddc8f6ca132236294a8f5d0ef135547a60db85430d7e19d459f51e78c6e35528f2cde90f8e1af48f1c68b0c814786298860aa30701ac8c151dfa292034c8d7430981a20c228eec1f305e9476e30686ab04ea079c17b51d9891a343a8e8c39d23a1475e560911b167d44de1d08aa7015a446c0d88b030206199435c82fb0c1a44da8eac0851591452e8a580eea3a7097c14c51d1851e1aac17d51cf824e0bd28e6c19703a9472e5098e55130d47266f79148a38f17b432151c59caa27428e1c267070947063db8ac0a37f37ac0e451bda24a3fbc0e451bb8a3e14b423e51b983ce0bea8dbc6a71cca3ce27fcc6511c261edc4e842658d3a09941c24f77877e056c7fc832c8613068c6f7873906121d3a0acc1591eed46d65538e55137545f6060917ca367261c06889baa3630e741c282f503ea3baa8d7ce330e2546b6509913d130d46ae553913d1375467e8cf8ac0a3530ff42414e1f83560aec70f51a78a920e4c8d181b4a31b036c8c64ffb8caa3fea8d2cc79216633f28d1ce651c25468639a8706a33f44f44e8519d83ae025c8b1519ba07a1c3a8ccc0650435465e33382f88257046c095801e9df70e7c77d519582ce07528c9c44722c546466f78ec0a31f09641c2518d81b2007a718c1d51c6205e28c5c2f705f2462602081fca30f185c568518588fa10a423d517f8576007a184c2930612073230dc5450c3645fa8c1c0cd01d546061c88549227a3994353517f8162405483d517d8ab6070a8bdcb6f05f945e608d801ea2ef1114223826aa2271494298911308f545c66ec9171038145d60698a3a9f5300f47d45173807a3c2a8b8c03b018d1a160e08dd900761a128b7c0d318fd45b615e8384a2d703440e551698b0e160c3415139a2720bf28b3c0d501a6288a8b2ca8b062626628b1c1d503ae017c0704faf873a0b747d75161807e0fea8afc01702f145762ad8d3f08de07028adc48d1a7d4566237848ca2af016c10b515586da0a528a9c09d04d545466948bb919f5453e09781c2a29b0b74147512b8aae44aa8a5c0cd03ad452606981caa28f0efc1c24f9f807a3e7a174c39f05d145160a581c8a2871854713909ca2830e7409780c10385427630a909ca27f17bc6a4513d8a92435a89dc6171aa144e61bf828ea26f079c13b5135873e3762863c0b121e142361d98e6ea0930ebc824503f8a6e12ba318c0070c6140761d986c0a01b0d0c8464ffd874a40fa7c0c38b2039069607e8f80812b069404a40b3871e02ca7ddc3af1ff93ce61c98f389d33018474c4bc78b862f1a786c0311f75176e2ed8f0c840f01541034fdf80b23f7a174c5572019091612282e889d70f6c275509f87761f723acc1a70eb104961cc8124851b16fc1464e9f85ce3a7a264c5c109913e860228fa09fbb0e6c84f47c98aba431a126c24d1fb901a603487c89e1f0114787513387760572898c5390add0b5616a82728167151c059512f8a7a0e2c2b68e8921f144b60e0816d018d44ae6ec81c1012e04b2892c3b50d7d40f61c985490e0637c40da903d1c2544862a0810d072606d288fc3a10252199417c511b8a86435a189c5470625441629e856ca1f7072c7f180f08227024c01481129f5b05140e44e59875e39627afc56d08121afa79dc15b077e0ca279cc549036d3b9e313813c862702bc0db428d807a0a34100431186260d9c1884e9f81f23f2a23fc04d08fd132602184c887cf00c42d883e69cfb016407b818f02f12f662be86c696ff2dd40748b7e97a316f48824bc7848a43ea5e0cf3b1d3d2efe12282f881cf017c0734bb98b6200c45dc41eb806216c40f54bbb802a3b9a5dcc3e51cfa07aa373cbb9030e1b9c38f4bb98b623eb25dbc5a507c9))) (q (q (ReplayFast.packedGroup 6 0x3874380906b9bd2407272ec25b015a44f438387350f6137fe8d081b0983b040c8dc4b9180ae021a356c395012a07dc5858aa723560e4405687010e0e37a439a909107761edc57682b905ee079c1398369208a1afc583867123f507662b181d88cc707dc3638663183a0eec85a4663a36a2c2a184c0051e1502560fb8095135626ec12d83b31bfe03544dd40958d5a199418481f7012a0354331889f84b6439214cc3b30531198e49a8ad50766198c79783631bfd1af63fb901c8cc7397438040958d5a1af41dd81a90cc6197c3328699061219440fb82c5113e228c4a18aa71606150c086911b0e021c146f4831b0f162e442b1906b03b2033404a825906d20c9c88f86bea0d704fc0b78189067e2bb27bbc3bb03ad3a862a98474812b02b41c78543021a446c38387050de21cd43c580eb04f209cc257802500e201b430981ed0a32125c38c80950d91394e15c8b468fdf0434835418b868e062a356c65103ee1ab44f789ab0722185c72986a28d5b4744356825b015a0ecc3f782990e72459a3f7c0d523a11cee2b1816f03b11ab60fb8add076619447098e5d0fc10c261ca865103ee0c243328ea1077644cc1e686ad05661fbc8cd825b01aa0ecc39d873f93d60a646fd8ebe8e7702b41c7825b03ee0a6439d873f0e7a1c0c74387150fee3ddc8f4519b93762c0c583911b219f1c046f48ebe8fdf26ac5538ad515b2150c249867324360ecc3f787f502063a0c36d84d90d1e04fc2f691d5033d3a8618486bda33646b412d866503ee0ecc75082b9076e481c4c391ed0e0237a439c82950d7a080c8674ea1a40e261c8f68ea1147546b68cd8665160626ec88d87011bde288c1da91b0a33707dc8c8ca13240e2a9a8b5c6770926052c26c4309872a0c241dd9214a2cf1bac07746cf8d9e01e260ec1f7240e472a60cd20714250c261ca865123a20ecc8b3830905720edc60e825b22d63fe460c8a5aa2d70ecc4c38c19a37e45ac1018c189ff3468c89e4c1d83ee2b744d5919b23dd0c268e8865103ee0ecc8c891672382307418491ad130d0c261c8825b061245ac3f087150ff23fe260ecc1d14b546868d08272a38347bc38a87f92381474632881f723a147168e28ac0a397472c52d51d1961626ec8d191aa96cf2d9c19651ada34646b2848c1f723a130668488292982b2b7405689ee981b30546068231183147f650980ad130d474651183b523a146465a3919f1476464438051f5a43e2fe467e822d1a2147465858a2323561c046f791b1a2ce072a8d2c13f0311443e1778f26a027404c383445988b2146425750c38de2035407750698bce095a376c6ed01e53cbe2a18f2ea097157473a828b0d713d161d690fa9e5f04340da4ec7844e33f210ad0f5003e08540b5924097bf028429086b89743057c83641f785620ab40fb83cb174229b40fb834914fe0d5c4918bdf073a1e847738a91151614fc7fe8999021a02bc0d98ea18e0237ae6f48c758756380a5d0c1f706922f7c1e58f451742412c88585ef1a852e860fb83c323492e464a18b0313762c1c0868e2a83ef0ab40fb451f8b22165c31942658f0a19d46f641f784ca2f7c34c839d03ee29b449183b31bd628040d483bb17220ae48768289070a147c54a8e7504fa040c822899905ee1fcc32886650f122a442a18e2a972329fc33a833f16ff34647978d1486770eec1e641f784ca2f7c34c839d03ee06a41dd8b7f17422e4415c833b070a488c67e827d24562fe25c8c30717222fe40388959040a497467e4ba198ea47d402c837f1efe021c0fa803523a12e4692c8aec96ff47f40fb451f873a0e1413e82f4860f0cf41a3895883ef09945ef8699073a147c1e28307057207dc9068ba11e3609f41428385221e2dfc5b241f785720e74195924123ea07dc5c88ec717f20a240748c4a83ef48840fb921e9d2f46fc5114307a452080c10c904b218642cc10b91570bb20194183451f873a0f345ef82650f420de41db8ea11d2e430c10b9157244a019478d82872172147c28e84f30a15099613283bb02ba41a45368a9524360ecc33987f70e7a18dc6a986810572439c79d80cd04060a6a834c15d20d246c45a186810ce618dc6a951b185720cec79d506982ba0c043408675067a34627a2c39d0cc618943594265a43a497c1e2923123fe0ae45ef8699073a381c4318f450bde2e846a18b9f0bbe099431a4f4585724904834815f02aa2ea48d84ba197423d1292fd21d073a3f9491852258bb2489292ed04b1a29496e1bc83cca43b0c0490e925986020cf490cc6750bde346468885d5243219fa926c0af03652f7e5ef83b9249947268e48700a4af14a405a80a0a4ab0e4c189523da47a1c42929c6730f0949461c98e1ca49b2f7c1e1924ca49f288c3e68942a49b2f7c1db83bb24620ac490e83c5067a346a925c52b03b149263719056a48f1b8c36051bfa48204fc1da91bf20ad491606980f0a48719cc5a151759c0e28026f6ca3b22ea37b2617c40d185d2f7e1568bdea4830ae4194523f9402248c3e68a7ea47b0c6c0c551b7872615248db523b83aa017c0eb5239810e3dfc01a81baa46f3be40e852258bf22e861ce8ba0a42f0ad41b74c1d8cea1e120fbc1f71ea1304e6098c1ca34b0f2c5d983cb1a122ed47d78cfb044e08946a48c0b0bfe10e469f51418aae4502643c6751aaa3cbc6ad4bdfa42e) (ReplayFast.packedGroup 6 0x470c92e8bf91e9a343c237846d091e1ae46898d0b08160b94309802719e20f943b1908f0dae3c740f64307855e0c1a867c09511aa09941e081f702ba0d5c1578681219e380c68c911b8cea490a701d22f1c0648f2867c665025249cc9364e039c06475c8678b429ce337a435d4e03875e380c3f9870322360cf45484ded891a313a173c3a10d320b9c1c282a11a2909967388ded04ca0f2c176c1f711aa39d41d086b50ab237fa132ce711bda0b840fb88d5012a09941aa8e7507960bb4328833507421a648e28bb3236233ec15180ad1a1248fc4e88227209137b646a8e711cea025413281f7055e0c1c8fd8c4b23fa02b41da89d111fa4704908426583ee235404a82af06ae39c40918ded04ca312c8d7833d140139c604a82af014637b48d78e711401470e8e19274977f2efc17e5203a4e2480c0635281800a04d293fc35f0d7d49f61d08fad0d7149ee40b834710ed49e6065920ca4ef0e8400690f505f2010417b5275a2323f3a939cb6f05f549c60078005018d09968fe80d304c9474600d800d0185473e8e880c3035a0e120f9c1f3239d49be1da81c8a4d748f4056926aa4db0e8433285550d7149ae560833d14c949a62f79048a4b30ed40e5523d93320cf44e851c594262b0449a90271d86050c91e48d591aa49641a48355168e39c454c508f8cea398a6ffc0c9237246c246ad259012a37fc1e081f7072a0d241ab83550d8e48bc1c891c505d2488c8478c0b00e2185c46a51c5a45e471433a8d5b0d02158c0eb80cd1bc948be5608e7114c9488e1e0922ea11f488c847896aa4cf154c23e852d099549961c282a11aa9498e87382a51e75498630b8e6ea4bf00e423c4ef79dee44f292eca65204e48e62f78bf91a22023c21c8d0ea45f48e406d922e91ab2354548522f80b207428e5c18f1e8b483401b82f49bff0e5404a83b91bfe0d2490a4dffa396296c5a3922f06ae0d546ff8f44a45f472c5a3809503ee2b741578a99245e0cf492e84bf16ba18bc30c8d12a4bb472c5a38a5b03ee30548d7522f95322d1c52d89731bfe48ba912c40b1e19472e1ca91cb069202541de9214a39749641e5925903ee472c91283950c2e35448ae862ea44b07dc1aa8357204e489292cc095249f0e541dc9214a39707dc70391caa49706a41de815b1e760a9492582a2a463144c26c522b875e39ba914c267016e389290ec0a3243943461c890d0a44b284c7a28ac0a4471edc4ac4f4581a63d1290ec10303851aa630b86a88e9b1d343ed5211a4223b0a789c3910c2e1ec478986a2860f0c1c53f833f1245483617a913703f947ee49a8a130f9a2b028eec5bf0c551f7e34e87de8f971cdc3e551af81a646bc8ee51ef8b6617e48f6c58d0c5547ae0b58165003d47a621a848ea3bb0eb48a4516d8d3645b28eac03b007a0bea8e8c37f04ce030c01d91dca38319d44e851a3a3463ce260ccc1915313aae2a98eaa97ef30045fb822717e946f600280e086130c2477c51b99d2e26ac0578ad0a36b001c043510fa21e1f228d8c3cb18b537fe6ff8972a35b3dfc019800f018502560fb809506aa0aca813c93500e229927a6c95900e229fa77bce050e013a5e0568ef698333fe44cc42758c1a09d23ccc79909a9025660c8095204e157434c839f034e07dc70d83bb1e4e0ba473a816d02360acc8d690ef1c86224449a8e971e9a2b028d6ce43114a250c74b8aed1e9b0ae48288f4d07093a5e19f86751a32142c27784e703a930660fb8e9721de30628d5c61921193a5e04a90270aba386c34c839f034e07dc45088a5249e2bb415c83b71d2e0e147938e7502da046c04c82b30416007a77dc6651df545e6388913586360622861c2e9073e069c2ad84bf0eb218c48615027812a46ac8779026a18745e489a502783ee2b741d9902715a23a0405186c121861fda8d5c09505d207dc5858aa716060e4430b88d58a8237d2469c8d311aa007a7e7d1371f9e0bd28cdcd1922661a028a3c3b5228d463e3f09016a28f37bc6f491bca26f0bd42e182f88d530e4413c8f130d5141461df9050a1630ae48a3427585ee0e140f3825904e942462a286150d513f8e1d9825b21613eb617b85bf23153e5e1c890169cbb028c7404dff80e22a62398d17707091abe06887848d5b3e5c1c24663876a4522075cfe301d5025635681a10cc60e8404a86af1cba0e3c056825b0e62466c6ff4e5d8cc607dc35783a1012a397435c860d2119176e33a833f1a32176c68a4e5d8ab2032456880af0c6e3152357c66303ee2a9c72e8095074202b484891ab0d5e44dc3f986991f5a06a41dd918f05721edc576513783ee2a9c1c787031d0e44da8c7d18f1bfd3eb67038a228e2b1fe438a8faca3571ae42ac91a18192314a848c60d0c321ae42ac8afc9cbb07dc55380ad0cc60e8404a87a10d661ad4581860d0a6a156488d901315f9394e101832a983b26ac4f787e3a0d6185c3a7c7c10c7d198e33186ad937607dc8f54663834202540fb83950d5a1d3c3568e5d0d5a0e5404a909103ee198c49a86ad238a0cfc60e82bd0fc5367e02f81728fc71b1c33a8d9f0fc6368a60ec395207a1fcc63a474f95ba30541c7825b1bfe0ad43988e5315ba096c1d5874e8e630e3c3808731036230741394dff871e0bdc17c81e7020637fa8cdc2b507661d3a848c2b921220be288fc34700e20632848c3930206)) (q (ReplayFast.packedGroup 6 0xb5615f832c842b152410a423f85aa08fc1578a64840f0f4c10341c781a6071a16ac23f05aa2dfa39dc60d18390b565c782d522e91b4e066878485ab1b4c5c7809514ee02b41c781a107361cec2ac8bcb14fe1edc19c83af1f461fcc737826f1d0e1d0c30682d5183b194435c4bcb812a29dc8768a951d7e1fcc3fb87030de206c4077810b019a439c4914b8f855e08fa5bfc2af13311cee056838f151645942a38619202508fe11f9191047e3f8c11f80950e7628c48608ae28e771cec11f8a23015a1cfa4f0c65905ad1cfe1da91de8e77096c1d98e1c86130efc39d423f8da608fc532830907960d3c6438ac08613025455a830915820ce433a8b7e86132a9c1d989ab012a2ad41c590ed15b219cc80e87f30e060c4c7358ad115aa15642ed8345126a384487385290c6e0c2469c8e6f091e18341f5847c8bb73b2468a42c98c8e43ac33f423f847e2664369839b0bb60d3c1e591c10592356c6a88dff1aaa187c84445db847e26ec12d8095138e0e24369873f13a20adc19c89e11d2e176c8998b8f183a27aa2edc55913a20e6c47e91c10bb63bfa4f0c9bb07660e6c5e5860d0c3227842ac91c11dff345435c8eff1a312f2e12d8fd10c6e2f2a39fc23f1376096c04a89c70e7e408c47e473f93760ecc89980d50e7d408e876834513d63cee68a86731d93131c68c42c98c1a186409e89e0847f0254056823f14ee29b412d83b3059108fe3699023047e0ecc1d78aec847f02b41cd83bb0d3240bc79d835b07963b244a1810b18b608fc65a502f812a40ba79dc0ad012a3b245768f3b0cea0ce48cd5023869e02b404a902321520ecc57150a987663cec87386370612315279dc94302160d1479d5023812a408c817d0ef15c5408e876834f015a0e3c7648b07208a1fcc3fb87030de206c4081810b1286056c8739183033d3b2612d8e1d815a0b2616487f3203930663068619027a2c7a384c39b07990b261c781a10e063a1c1b781b1059209ca369cec90e12296c60a8c191ff23872103c0550da6081a7fcc0d12152459a764cc190e123b2415789ab1fc7261c4dd91b31fc53b2660c82af1d922a9c3848a13012a2ad4726870f1d813b26384913d1d923fe27bad1350e0908fe11f91189e77312c6528ec780763dd23eac3931d8d127624e849b05851c2660c87d51e762d1c4f78c150e113cee1a78c150d8e0eec79d8fe521ce056c1b983291d32316a79dc095165a25cc1a28d1a8e131c2470ec2af16151c2656e8095165a0e2c0d0825b0e1244cc5b18c1d8756408a384c3ab15ba096c59682b7071606844b9810b0e1206c23eacc190faa38741578c1d1375387670e913d0e161fb471a8fa49def0db416382729c3b433c04a89ab156a15241c58e730fc21fac3bd87910dbe3874701810321ce44cc0ad819f019a2b640428ac923520ff4339851909a91f563ea8c188fbf123c69d47d58fbe025455a8ac11356195c19c8f3b22662b6433b87d49deb0ebc77a47df812a3bdc86787df13a20ce481791c1233540be817834506722562867c33506b60d3c79d8095219e3bde4e38ef7161d433e19a835b069e40bc79d4e9d8b763a72817c7df2382274432b902e9e7702544d58ac1156a24d41c58e0302160adc32b8264983330645324b67a1ce056c5b38f3a9ef70a747bd50a99bde4962826c34315693fe604a8ab5146244f414dc3b523910a5e14d8369052d3e9604a89c71caa2ad27a6c5b50bf2163c3344f1d8c1a11e2764c70b0fda38d210ac2151c693b1e3818df11c3a0b3c7094e038a92380a60cca99012a29dc32b8c189cd70e2c2a181110369380e7c0913d1269316601a813298af4954732909c91ab0eb48a247df8cae3fe2022c0451f490c1e0a5830f209a0722132ce7905ad08563f586df1f0107de0048011010d02561328349012a0abc0fb88d5060e025410a826485cf3b1c68842159e4e0ae42ae927d07420ef434c81a7070a099c08d87df1c8605b409182a305ce490415c832b24f643d400f82150baa016490f91bf14010c1e1328349012a0abc62c81f7012a235434c83a104ca0ae41de8307079a315c2ac927d0cca1aac70181ab0a6211f47d08edf05e9380e15c855924fa199434c83a1077a0c1c72187df070a0a8c14f832b248249e4004800524ee19ec0ba81d70a5211ec23e83ed091d316604a82af03ee025446a86990742099415c83bd060e3f949258c570ab249f43558c59035a06ac2988b7508fa47f41ec8fa1237e0bd40f0820f2151316646a81f704ca0ae42ac927d012a0e8492583bd0d320a8c195924102c6472c76491f522e9315e13281f7012a235434c83a105720ef418391b916ea0e141508c54860f0c1c06191cf035a470a183c03d00760bd2176c0c918b5099646a82ed012a09941e086130796235404a826507820bb41d08123060e39d4793855d03524764687846f05ce1ae2309c3a1221e0f32176cc570796025446a8c5704ca0f0430981a907421a6417682e124c9315e04a8c57060e184c0fb8c4b055e497405691c11cd6266262bc09504ca0f0430981f702ba0d5c157922f0d02315c6258d19015a470262bc8d5012a09941e0815d0d020abc30981f724d6380c62c86650d12315a309c613079607dc46a80c9074204f42378d3e8c27025446a83a104ca0f04867830703ee03242ac844b03521a6416282af235a) (ReplayFast.packedGroup 6 0xd3481b444d8caa151424990870f521eac3c48df109561a943508365089a1d42917c56f245b18fc90fc7c70f5d3ede2eb84008c3f187c7db46618c46198435c521d8bde34423aac25b0eaa4072837d0290cb641ba26dc67309b5484e0fc81fb000a160c7a7504b874a412a908c547249918c60d38630839b0eb40e650f9871643e2012c02519e542862a790a089a30ed42684b718a762dc2855c0672155101e2768406a3ff0bdc17582f4a3fb005c09a51fb8a7614f442251e5871e06da7bcc1e11ef147062db91c0a32303448c851d780ca3c1a8e7c4b9096e0be2203c067080d31fe0078005018511ce2398c7ea397005c00480c6a39303ec09a51c58aba1ae215dc09d0709047e00482bb023e48328a7c39f229d42c60d490b0a38704ac6ec51c1807e0fe28dfc5390a6e2be28decd0f1a6a08d45ff4cd39d520fcc66985c105f546e62ae8e75012e44b28dace9305ed46ce8c5858f0ccd46c62da85b905ed46be2db83f8a33f19d44e751618a7a14dc4ca4fdb874243d435c4383a2da199a15ec2bb07060af49164d73815e25da2dfc5bf1fb512f669a8d3b0d1a343a173c2e719e112de25e84b68993132417b4d5f99e209c46894d5d8b7a0fca63fc5bd22c10dc61bc837105f9313e63f8c4f01d22ffa608c05d006e022a370c6e10391303e05880ad130130366088d5d181e089c1198c0c9abb304411a822b1819303e607822d1ab930466088d5f044608bc6064d5f9ae608946104c119ac6357c1148c10a337163c250519780be01849205195873e069c8bfce4322fe0e128c9c58f0b06199a8c8c3b104f5461e29d85390a6e2d5a8c1c2f90c8e44de89b9196a2fb01cc20b515f801e457a8bac3911ff5459e0088005027507360a581cca0ff166c2c4866c8e6741fc399901c8e831d0416b5165a46239ca839c7c920e641f28aac65920913c0e7d090931e3211e276aced50ba63c0a77fc6591dfd45160af820f065d37ae78c8ff103750c7e18f82a28b87170c3344333866637ac59643338cae0cca373c0270dcd409e76490270b3d367e02f817481bb03746cf51438cb604445f3513580ae46d406f511980663bba85fc007237942a6003800501bd413601b808681bb005c00880dca077088c67950279776006c06e50059fee424c3584fd18bde0d0c6b14c69891a31a2183c2b7075a0c1a7e5c0d5207106e61c581b89f4b0ed47374f899e4e045485490e68373150c0dc4f5d840a0cf48aa903a9ea3033487341bd8ab604840de47b19d0e1ec2726d0050d2937ee6fd82969c0719cc7314dff8ac64652639c3a322f931be2ff8d48983317bc8a147099bc22c7a09ec13d055a479a359c10b18e505367fb90931e323c3c7f89266827b3f2c04a814d14ee04f42f78709012a29dc2f78ab5165a185c6a891ef1a910cce32a8b24827b025455a8fa5138e2cb4056839b183204f462d8b6b1a7d04f609e80c918dd05360a68fcb066629942f786b30e1341f46a48f891aa91ace1998fcb14ca17bc04a8add0cae35647a68d4886673f2c3598335066641f430687c90ca215741cc8fd08d6702547e5839906661acc3848c1583d233ea384c39906763f2c7ae91188667025419981e9226a028c0588e81201a2d72199ca990cae185c6ac8e9d1aa10b7e85f83cc829b05347e58c150bde380c1cd82df158219d41998dff1a92356c09e86231ea10cce04a814d1f9630548268d1a85bf3f2c60a8e03073605342f789ab012a0edc3848351204e24d40858dff1a92302c65a813d0c4600d43d28f5105be19bc19947099f9630543848e03812a053482689ab15ba195c7268e350fa61fac81a86df0cea467c70183511a3530560a6809503d230541cd8cfb0d673fdc84986b2982b05340f4809519f644d4849913b182944d662d8f1919f5446653690c11401433e78c8cf08d47185c351425d8c1a39ba053c25d014e09e20dec0bd037942a60b6918ca11314a48c9502f821e38aa351c6570d45408e21b8f5a8e2b0ed438a9044a02715942994fe39e4e05b409c4fd1871239bc31f836906ce1f0c743874304f2487416b46ada0fa1f241d38699034e0eec19d8e751e4e0d3c74f82af05621ab2729cdf121391c4e1db834f07990a4e387871306de1cf415a8e5305253f2e15791e69f473cec5ae861915b93cee30a91869dcf0e947734e1d8aa611f470e847a9dff0e2c1328e6a9d93006400980dc9d2f17a43204e798cee1a4a24ec49d07091ef600b801101c11cae39587bc9c3b0fac2474deb8cb22d8262bce791f0108fe1c98c56829b0534156823e990f0b041954b5996b202bc4f54c1d82ba1a0212cc5930b3218ca0a8c0170189053612c8c1d23fd00060a88001029931ce08789e697970e3484e45db9cd639948144259983a2f2c53f8c87153219d404a8a7706720adc34c8a6d076626641c581a1077608fc1cb81a918ea37ac3f987f50e020dbc3a5916504b20c3c71f8ee7070a04fc1e58fcb03a2075463985da9797307453683b3012a29dc4cc8e1d1d2e18dc68a8bcb1a7239ac247850515213a5e04a8c1d14ee248c1a290ed1e762a52643c095183a29dc6438a7f133229b45c78e34990f30746438e1d879643b46aa8a95098e19cc6ad4c87983a29b44cc809514ee40743f987d524253076158823e84cb04441324bcb8e0247943834b8f9bd61f825bfc1491de9)))) (q (q (q (ReplayFast.packedGroup 6 0x3c9a46ed22d0ae1234e1b4835f04f122e633a88b8914f0d7c84e48878bde31b2414c82924e62112437c8a710de07a444348d181a6324244ad0e91129225e41690f9112d23262b4901b0f5522ce0d3855b1c5d22961a483cc90d7042c0c448378a7a14e441b484990d6481c424489184b63c4a431c6591c5520fe00d912c8cd339ac82384ae858f19a416388e9071a2322163c2c711c6147c5be86731aa50b1e163883f1152158c70388628cd304f446488b3112219a4163883f074e1a64162800d0b1208040d385970b22006c1e583c511a60abc452826b0c6a0ecc80e825b070a2e9c90b87f28cd3224416285970b12166c334862b11d2185c32b8d4c91670b1c41f851f10ef3784319c48d1a710b1e16383cb02790b1e31988d11166165c2c885890c6a0b1c15888770bf20d0c2f78d96858f18cc45285890b22165c1d9863511a222cc1c581af03420034448820123a202b46338c5f058e1d52469c5890b2221dc2fc81e91fa118ce31982af10ed18ce46982210b2e16442c485f90bde18cc6e548d391a20abc45988770686162400681ff0b2217e42f783cb055a358c0f4889091a30b1446448cf82063ca2461c3a70385222e1ca888a917f0e8417c48a98d32069c2ae8e2e91170ae41a482f890e30ae41a483b70651205e744857090170ecc37e47ff85fa066c17b47fd98160894684475fa44233f2329c61918a518a66028c5501d23212307c0d31909134622084d08bb702c462945ad88820ed4069901889530eec7e6415d87820572228c51d1bb10fa60188ed287cb11bc73a43cf8d8e34fa13dcec5176d051e2cb85910c6634e2017c5970b2218cc5d5402b820a00bc20583db07b209ec0158d1d1a4210445fd81470ae21eac6f88e13079e06743468d0a879f00540068088828f232401583d907b63474017827b1a4210445fd81af0d3e0b141e78ca70216051c40b819d1a150f3e00e800d033204ca0a3c2c50b12166c1ec82cf0cd23492015c02f04f6102c00a83cf081e103460083e51a2200ac0518f391eb61c0c3858cab0f561fb42b88e13059e2322015c02f079e103413d840b081e30041f28d110d3e007400a800d0036314401584511eb63b340448cab19ae05fc07a83e90f5615c446488d3058a176c0a388dc87d312a43ea875f1be212a470985ad07d111462cb8589089611443148d4087cb005400683e4879f00bc13d840b07b600540068d2d08262ff41e78d0d07cb067404443cf805e0f6c13d8d2d17320f6487e869f0b120f742cd83cf0cce12dc3458d3109ce2df21e7c02f07b609ec696868d1a5d09ee20585910b1217da0c5c413185d051e34f85890b3619a41ee83d907be154c265847d0206183445f9250818b0ec413d402f805e04140628b7711b904164618b9b173a2de469f40c5818a140401780c51192141410a881680970e5415c8349207900be2a4856f009600bc74283d90f561ebc3818df109521f1c9288f391c26443408180a307ca19442d6860d0eb6499c30787ff079e194c74b86ca80973a1402587ab0e0637c479c84512219012e2a4856e805f15242b78e85018a15243d587ad0e0637c4254831b24a23ce4709910d119e00bc1f286510c1a1d6c28284f71ce6202c46888a924a2041479c80a302061ff41e7913d014a222c36491390096051c0c588709d0b3a1494a869f0d8d3a1694b8e849e3b1b7c08192509d0b0f6468f4b7d8b22166c33e4b798af615d47174b778bb6232604a88b2917f399488644a98e0637c492884a91c2514963288103234d03161c981af001a0f6400d8525117e031405783130e061c2c3d587ed220a44344648b7d0afa15ec2ba8b7916ee38ba5becb7d253231aa461c57d17664a62292c5491e3a43dc2929299119215b474291b70f56154c38188c30952494294cc57d0ae615e45da8e2e8a4b14948db88c90afa2eca8dbc54907b20f7c2b68e850f5619443819251020612a426588c2a1ef46dc78ec54907b243dc2a688c91e3a15b28dbd1b711924a5e2be9294a36f0f642b88e850f5619443818df124a23ce48868103014618349338655118543de1ee83d921ee11dc30680a3236d4a561ec8d28863310e42ff431586320c52949c5830b1a18b2948c10f02162652947ca73131a043448d50378cca40da946c3910c2e14ec3534c1d873244aa2d4d02518390f962d483e4950b17bc2f68a84a47b153c91e512980b244a2945c42318214a265ec8b9c87cb00ac1f24023809e008c0c3807897b32f645da528783ee04e2774c2291dd1081e34c86c683bb077410352858d363d8a757c5a508263aba3b4c7690ba14a0e07b819302f11d763ae8eaea503019c276841d1d452f6634c8bd887cb11441f2527b8ce62baa45cc673117149e62768fe6a4eb160c33e523d873648f25b8c61516e106ee1cc81ba99df2fdc119822d19dd09ee068827aa4e70e4430b8b7084f714ec13d526b8ac20eec0ea4ed38b623b4a932c05701113b961248ee4a4bb0a147d04ee5850a3ea22e8c5d11dc933f66788cfd044a2fe20f7c03103dd459e2b7840922493e4615c8f90811b459c046524d98fe4452769ced307d1492e00892809bff0eec6ff5243828648fe1d686e0a47b1b1435a5139873a07c489c514d873a0dfc8a64e858a9215a47428e129e3b1eac3818df11e7244340518f1ca4630adc5bf50378572) (ReplayFast.packedGroup 6 0x217a40dcbf71dd60ea44158b8d103520ae5fb8eeb076e20ac76480d1078a3222415c84d1056226c29e887c9dd70e6c34c85990b26390c31a8ba886270e2c1894ed38a6612d407f425984b21b146aa4bf783521a645fb4ec58bda423a0c5cd1f031634d25c6c53d0df92e2e0f081e303ca2e2c6848b8d1f7d39c60f181e517522eac1c24525892619a217ac2f70a4a0bd2677c13f09ad230e2ae88c297ef0eec1cd8e42844b33bc5fb8d03044a33d2165ccfb1a360b2c7384eb38c2e212a413c8410c2e209a742c0d301dd39c616691a689a314fc2684e2f84b20aaa715c1a70d320e9c7214e1581aa034c4264dff8d12346a6fbc0e91815219e1388cf49047219c056882288571234247842b08f903c607887b50add375e7ba9250916b0eec2b0923b24d6427c0d4869907363f7436283cd1ea622d26e8c14b067219dc1d68e1485f30ae41a682f89b4715043684da188aa146425647dd87821f726cbc3fd090d09a6134861e8dc305143704d638cb24182692c537221133f63da80f089a3068c2684ccf873215447f48cab1bb122560eb923b112932ae9358c67213d329e29b8e9b20513246249856b1eca12ba643c5610fba00340ea41c9a2f20722334c543022219a2327c5d50c9e167a636c08100fa007a633c097007600322dfcfa10b7e11e262fc2fb1f42499a2efc0631d45044e92881131e7111ce2ef82a7062a08621fdc03f08e60fec2e086b8985f181404d8448801b00346fb4c1d801a30725d3c00d1bfd2de600691c2956f00347ed48bb801a45fa45cc00d232904ae006812a916700348f54159801a0562454c00d1f11227600690c2912f00348c64895801a44aa0b3c00d02cd21de00690f4825b00340964869801a3baa32ec00d0cb904de00681368b3f00342cf401f801a007a42ac6c70279213e261850c9093091c9454845a0aa11ec1fa483f8a8241ba41bc03907e920c67c9832d042d20a67098e4f2249207e7858e1c900b201430b8615155d20165908619156d1b9e0698a048c7b175433e418f806a01640c78088836704340d9459b86fe0dd417a45978c5e16f423b459183d209da2c4cccf17f20604652451fa5224a3a1ecc0091e450b1e3238c8684371e2c3bb41478ce6041629b801c810f19542a09060805f08bc373402b8a4614ac2bf4015a39a0cea006c00d0a3e00bc0828876801b003408282c7002a15c200ec56f002b39c43d4400d802a003408282c7174e051c2b6401b876e021a006c00d003619d400e401b820a0b1c00a801b0ce20eec0d4821b07b622e401585630d3238bc29a83d907bb15c483587a887b70d24759421b820a0b1c2b887a90f5637a4381901d112d0076338867307b50056156802e801b00bc15683dd003a164400a821b0b2e16242fc86711092166c45c800d079644fa006c8490b22162400a821b0bf200348fa84ff0115166e1a8832f032a47d22cbc671226621a445c401d856200ba00dc02f003a0054006801b05623de21eecb7907ba16442cd91330cf90f7601782ad0b2e16442c4859b204e201428f8c8487b343cc44e41478f5237bc6f4802f055a198c80e884e805747ec8798831005622ea017c02f106e04141638147005e18f48e883dd07b212342ac847d0c1a48ba31ec105058e00bc41444e78ad210262048ebe87cb183431e4327871e3cba043c3491f6900be1cc88950aba20fc1cc88950aba0f9435c808720fe22a408281a7103e00bc2cb801b108a0d24193826b0a16139c7bd4845912a15741f283990d7222a40828087103e211442a43278b12166c1db832687cb051c1f28895810e207c0a3802f020a16242cd8667112a22cc363848f0a1610d427388e8912b04142468146810f021c2ab8399003645c2161c07121f5021e44a800d0586162417482010aae021a41ecc13044a08cc6c24087828e1f3c237839905be3a3400a881f001a021c0d3802f020a0b1c2c8821d107a1ff63fe8cfa916b06941c242c3828e155c17481a7005e38bc1cc801d0b36225438982c3185e041445a848e985f0e640d3802f0b2e006c1dd8385055e09aa45ac10509ee159244ac3990aae37640a387cf08de041436384c50d71215616385710f5237a444a85370f6e442442a48958f6e22d2422c3990ac63aec6ec4837820a0b1c29e853b07ba0f648e88837108a39ec441c60d11b921be832857090d30d440ad832e907b20f4434482d8a764422412c0ad18b5207e40f8147020a0b1c416886f110621a48708824910716442c485f9001a07f400a8f1b011610dc78d487d8cea459a437c81f06a20d5c1e585910b3619fc006858903fa33ec6ad867510dd20f6939887c90532254414481f903e20b641681050d8e147c6aa482d824a0e640a3800d003639d42ae8123018e11bc83f86b8903f0abc08282c70b22166c40f91330cfa220c41e882c910714f4441483d8a3e0ecc37e853d1aa619cc41e475587661d5240fcba7103d225629e802b21ba225240fc81f110715bc3d487ab1bd21c0c874901d11052e9e29e881f905a481c40f4b9b8fd61e0c843470d876a1c325ccc53b0add2df61d980d520312de628f8d529023034c929480581aa034c42743df9c9e41ea1edc3db07be2014408856302de13ca5bbcb7716f237443448d9a96f31a1c3468da296ef36846eb868b1b9d23a66ad8d490d0e3562471c7c9098a)) (q (ReplayFast.packedGroup 6 0x2e0a5c5ce0717162074739901710a20ba442d4b8b8c6a140480b883897070f4c1ea84808e9f3f7430683d307aa12043bd874e96f31b141cd83bb24d60f340cb84fb11692c5e280883889bb0f5c1e9867309b921de0d183d707aa368c3c988769153415c45487f6956f0f441eb83d50a8a1d443b988bf8c2a114a459c3d707aa15043a8918e8f37068c1eb83d50f3622a636e848387a60f540698482913b1854886489783461e7244ac1a30f3a2362449d0010e0922064408826910b068c412c3d707a60f5436888248f3b15043ce48819d061fd482e487b8caa1504255479d87a20f5c1ea865520021e7243bc3d707a6051426b48258f26209242fc07106820632259c3951dc112c62588513096521363288696909715c43da90f0909349b4332917a908f0ae445f484195121864531483da2623a24189482b87aa0f5c36848278a26209633984d49047190472f905682a300ec0a8813488d711ac6ae4473806211ca40dc7c70e5e1bc42f7807121e20d1c8208271046d205e40b91208faf0e9c8dc47658c3248ba3b0c095162d1c7e1d181c086f30de4724471d9cc21b0238cc7190e3a23d4088895c8e3b042c08789d48e3326fc4a3810d1625002e0058c668dcb002c63646c98016321a33fc00b1955197600588948c6b002c667400d80160032315c00b1839174e0058ba68b97002c5bc45af80162ada095c00b0255169e00588b282b3002c0ac459f801622a22cec00b11391666005889682cf002c0b34593801621da096c00b0259162e005865c826f002c09b45858016167a00fc00b003d11ce1f385b11f4d11460298f48864714740ea402d805a16ba18ec53b11910c5633b800e860719fc00742dd874219b214cc25b0531096641e8c131ac208b46b5423d876614ec37e41e18cea003a0efc673001d0066804905c80270ce4818400b8016069c1cc801307720c0a009c5990b2618d440d8e708017004c12c81df17662ed4005839705620c54721400b9082002c00c8893018620920efc5990b260f2c1e483c51716077c157832283bf164c2c581e103be21ec2fc85ef05ce088c67a41e381fe14ca009c25900260e5c1cc839507920f1c2c585990c56077c6a88617104e0b2c4424013863a0c0c00982590b32162c0d481e3174608f431582b1108d078e2ce858b0b32078c2c981a9204e004c18e861710960ac416e83cb1c2a2e0a16ec1a905ba211a0f1c01304b216642c582ad0c56078c0d48eb31745078e18e83028027114418e81c50026006406f81e103c638ba228c31d0b32164c191c6351ce10c762ce858b0b320eec2c983b9204e217c1e28259062a0ac4315831d1096185c6e9431d863a4344440431d81a2327218ac59d0b260ee41db885f078a21344154303a512390a16ec5990b2607840ef86352512390c5e68bc504462ef215dcc891bee316a0fcc5590d7101e63398e4d208900be191831d0709008e07a80510d91003e7bd8d27005e351c007840b081a104c6988d3d1812008c70088491045008e0178d471ef6349c0078413181234f42068d310046212467c40239eba3464007840b1ef6349c0178d47081a34c415d8413181201747008d071eb632cc2d387191c160c0c66f400f9a7a356c00783cb1a31003e0fc8c0905ba34c4027800f1ef6349c013847300f205fc0178d470b9211443ad876507fe13347bc83150912142c011868d196613146ab4451805e351c0fc8c091ef6349c013845088e700bc6a38f7b03f2349c60480270dca3a2c228cbb708960c567e48d5a85bb10847bc424588a207520fccd3d086e3de2007cf79005e351c0078d07045a302421b8d3c801f00bc6a3800f19f208cc77b8c08801f08843eb8221005e351c5d78bb1001e001402d8c09046a34641228473048a07e40fe82dd0b061614151821904d60c5215dc02f1a8e172c15d41cf8b2a18b2017c02f18120c6469e40dd85160aca017c02f1a323f4c69e402f805e33e469e8d53086a174a026c05f039e0372017cf891a0e01347bd8d271f5e00bc6598229004e34f47bd8d270b6210d438e81ed1f720b146ab8e0f098a43aa38ec71f0ec21c747864faf88163de67bc8d3c9f13090c2ff84351a79337e93c8cde88e709f42398d528faf1f5c6a94f7b9a7a10a47bccfab1ab53d761e58d5a8577380468341cf81c2073c15d4f23885e17fa2d7c0f50b5d3bde1208d529deb00147514ea189123a823aec3450cae3fd435144b5874e47121fbc3f707f211a6234845d096a14ca327c0270eb917ee004800502f1174e2e985fa8367150c0d94337866e48c20f2c1e50c9d30be01a912887b70edc1ed4661874240da18cc253063117762ac866083df16c40f7446788ce30ba211c4230bb93bc619c90069c6348ec71843ab87563d72775c39b21413b268af920296f30e7c5bc42bd87020af2351c3890d4538ee00592769c570d8477b4dfda5123eba5fbc3b323ed0d661d98dfc83e70d640f94b8d8146477a5c4c3a722ba41f25bac5711143417c3d4489ba1c60d7243ec2bf02aa3c22436c339056e3bd242fc5990b263bc2426c2210b32164c31a858b0bf242ba415c86d0cfe402a411ce3b1a0d096612c8e2b103716642c983b90c6a0f146aa425984b21a6415682af00160064061839b0772390c2c9858b03c2077c5c48b75104617e488e425997ee096440d88a1240e) (ReplayFast.packedGroup 6 0x21521e9c4990aae13dc332926d025e453c71084ca833706841ea88610346069c1cc83d7102a049424188e70aba3c9c73a869907a20f4c0cd8d0d1a16137c272847107f5120e0d0879d11b50f5e0d083d510c2120c46d83d7021e1352241cef30342040c1ea8861076a06848a492070e22228c18d82af223e21d21ebc1a107a20f5c04a821b11610f5e0d087870f1e37bc37f818d1d8201c445182af10e90f560d085630906040c25591330776239c1ea881503aa236c09f83d7240a06221ebc3d107ae150425644838342120c46d8f2711ce15045d884d5812a22c2255c56309520eec73a8f270017002c0ea44838ac60f5222ac4db10761e045c186dd076a1fdc22a881d21da19d441744558d7e44941d7881d21da20ba229c3c10b32074220cc3bb0732069c83e86ad1ffa3d4c159838501f216621f2c6730e9d0f561cc83bb0cb90d962d38e7c86470eec1918f288437043c60441a18dde068410d83e5110a0d9441983d5103a120c84f8797019a1b748d443e587ca153410d81a109ba10641b283d107ae18d4794810308a6215c26a84ad10062ef43c6445384361e6a1f2c21b0342137420c845307ca115441a85510c6a135442c88771011115610d81a108320f441eb8ab7034611543b987770f221e2c24185511e52040c256448387ae0f4c40e8cef24d511561e883d5117d0f961e883d511ae210c7f586350146219422a81a307ca1dca229c1a1247a19447ee860d08320f441eb83d307aa12ac3c3878d0f220f943bc84d70346114c09f926b10b1086e1e983d504361e5c36e8480843706841e988268343106410d83d1034220ec2a886351e52217408187510a82239491e84830ca21df43c484b08ea3086c31a879b10b9137620c821b0d8a1d5c26e87570d8a10643a8875d10851d4620c85430ea11d5e31a876b0eae1064251821b112a21723b5c4190eae1d762a087508eaf1b1410d876d11c91d46412836b0f29135620c83d107ae0f4c794839902063f9425687870f220f9426a81a30cf2214a26ec83b1056239220cc21b06ca1dac26e88c511b20494174880f115a0d143a888e50cae106443982b10bda1d74447441987a20f4c03b85f108321d5c34b47518d8a238a26ec76b09ba1e4c3a8885a8f270494174879307ae0f4c339879509aa0ed43c8880310a21f441a290ac8f273fac1b283d10eda1b147ee8e211a511db63a888648ed71374377821b107620743a8c3b50f291376377821b213e49ac31a80cd027e20ec26e87970dba086c41d836510660f548d4474f868a1a4a377c4db03411ba62f6868e89b719cc1eb83d309aa115e74187f50d75068610d88a910ba068481287988343086c454885d116a23944078215115a15240d083d707aa1b44374851b0fe61fac38587b71c26494445b86510206222a20bc1a107cb0f5c1f244158d8a3b9a1f2c3d50ea1086e27e84f507a20f9420a821b119a20245d7876b0f121f6446b88191d2a48f441a8f290ca2040c258421b882a13f427a83d107aa086c4068baf0ed61dd420b88391fd6028c22a84570a8a18347ee88de882f0f441ea80af0a8e115210dc3d107ae086c29f84170f1a12b40818fff0dde136c40c46ef8fb2210a20bc41509fa0f441ea876f0ef22ebc22a80a3015e3fac400441587ca13f427a836507a20f5445e8807118214fc10d88cb0e9e1f64419878d18263faa10dc53f07a20f5c1ea8fdd247a1834328821a87cb13d427e8415101a0d944608baf0eda1f142f6841711be0f947ee441789ea0d9420a88c109fa20345d7876b1be21c0c03986ef10723fac05184168ddf1a7c46085ed101a01cc3c98f8124a23ce486b8e13221a22ac08180a3111a19443069139011e17fc60044158dde20ac37788190f1a1dbc27e8365183a1e3c385878d0ede1bbc27e83650d8a3b9c20a8327175e222220ac3d107a6105440348198a8613f41e883d7095a12ac0868651247a2062377c6ef09fa0d944008833175e1dac3b687890f8a1f644218fdd0c1a471a3ecc3d107ae21ea377c7d90a9a3ca40818feb014613f41b283d1112e12c4328923d11961bbc40c489789fa0d943c3878d0ef61dbc44b86c5183b232c5d78818912f18d42a6855f0afe431424188648fb3153479481030c6a13f41e883d70a8212b43c6876f183a225c3ec4c1d8a820d943cd88568fb32ebc40147578eae1f62609c77901461152604c65909612f3601f8e0c978b4a242994bbd8ede2eba5d8c3d107ae40a432d8eda975f0f441e9917c862b0c0418a4b8b8d02003a377c073082f0f441e980f3082e1db43774b1780720174044421b88a6086c25544158bda1052459cef507e9224e2a883a31bbe002c6ec46698cb219a218ac68106291e6634081e1116d1e561eb83d30ce61e6482247818d821e045c147938a92150c46f474f8a920f441eb889289b715241e883d70caa12aa1b2ce070e9e0d94432863524d6210c09f85010342237c2a183d707a60f5427d88e50f2a136a1b2c36503420e4c4598792912719544499120905715241e883d7201e195476d4793962e49ac09f8549034214041e984fb11b2136c4158792962f15240d08e0707ae0f5458b885b20a6403a58bce0707ae0f5427a885d0dd219cc3fc86ba86cb381c1b28541162e140442d4b178c6a2c5a1b2c36510561df45c1436586ca2e2c3f08ba78ef6))) (q (q (ReplayFast.packedGroup 6 0x1fdc3a5873d07560a644cb82b113511e6609290cb0cd6432c092871101c61f6431b8c9a8f2f292c30d8a108edb117c15e47118cae1954591410188a6149c08a810080031bdc00046a786b60aca352c0bd1d01136e1ad825688371e6420d82ad0ed9106e15687110a76012c3cb856f101243843d583930e0637c435286a709b639cc79c92510ca2183420d8ab30146040c1ab82af18bd1c46156880f102a3a04051853b0e2215bc3d786f11d0920561568796901f012c4038796901b2b4c8148ab2901349cc4d448078ab63a040de8f29016e04540ac84528f2f12343cb48038cea2afa400c681233e003a3fdc5ef06861a5a3ecc0d301aa2882141c27d05060e123e2c67524f51eee33a8b388f630e4426d479d8f3a02c405789a88f3b2b3c05689de8f331b1c8f347978c5e34dc387c6150c2e2b3a379c48d0f35135e4f5880b137106ee09080bb0375012e26b804b0f2e1c3c3cc909f019a25c43798b4f09120aa469c470f89ae1c3c025879709ae25c484f80cd0ac215343ce857f09121bcc5a7479d8afa1e6e31b8d388f2f135c3cb87999c0e2962329c0c90c5e194a3cbc4d716b6012c31a909f13da03342a387b315b603141568b088efb023c60647738d363ad22c0ce3d132d066e3dd85808047066c01141138336044a367c19b0d9d000e0cd80028dab066c36a458183361602365c19b0d951b360cd86cc8c1f0ae45df44d78096135c30787730efa23ec1568e5512651df631a89111bc24344499477389ae258c2a286150ee623ec057901522191dce26b804b12c61bae7f580a30ee5183e26b804b1282183c47d83b30dd614044b4900f20d61f82375c95f0bda1c72307c0c512c63784877893289af1bac26b45db9ee605d226bc04b0efa176c26b860e8f0317b434a44d789ae39541568e071421135e3c084890a0249ac09f909f01b2036c0d483b91caa2e7426b91a71952375c32886c92506024402083351f21135e085810d1646135c5694781a13e033472a82ad0de62b1a307c5db00961e0407186370f32140430787968f3318dc3078a211486035437947978fde29423c0c1a90ac20eec84f926b019a458c003809d22be18dc5d584b30cde32bc085810d164614043798b148efb176c3be823f1caa0ab4567477d8bb6012c3ca92070efa06a42b083bb213e49ac8ce863722c62eac62a809d22be02bc25987808f2b08fc57d477d847e292a2edc04b0bb61df43c9ce0713091df6025854d0ac2427c93580cd1bca26a4156839700be0eec0d489b922c64674846809f013a457c30687fb08fa4a2415884b30089176e4ef86150efa26143c989df135218bc06485da8f27481c15689b88efb427c0668441207240643be835f1ca50d8e30a8ebd0c7e0d8c1af8df88de701cc2f686f28ef3376c79c46eb8dd6012c3bc8e071bc23fac0518a110c2e39bc31f83690f621f0a3bcce070ef11e1e03885ef18011de60258feb0146292c3b9c6150a8a40443b987791bd21fa445386c08eaf15f469446eb8c6a012a2a4c5491f01135e70f875302f1012e025885487a3135c5a140c587a23f2a025c7870eae1bac3c38757018a012c1cc86c7055a0abc9118c0b00e249cc531404b855a49cc29d89a90ae2085487987ab1566012c55f478f9d021d6408e80b70b4e114a20dd0e115a50f861f080730bda106a3c6d16d0cf91e1e3ab853b24e61ddc2b787af0f8e202c71e82b114d51e0610a8b1c8eff15bc3d58703101626e487c8ae08eef202c552475792e20f745848777055a15c41578adb0f5e2a5c37887568eef0ab43a740c5818a21523b6cb63012a2ca456c900d0ed70abc54a4751879633c211ec76d160d0316062823d12e21bae93982ad126508f606282ad018a08f43a8882d15b60abc54b875720b21baa3abd0f1218e028c7408b5a8ea30ab4416874f93da438456d423d818a29641568710818b1d4411e874f1bc21c3c0628b990f5237bc6f48ec124de1d5c8928afb027e19c45b8801b071a2b8211eca59047a28823a8c7770e1e1dac29d92071372459c2b786710f521eac6f7870324de1d5c7c0813f0ea11dde4c28a590a921d72062c0c512810b0e06883b105851db69038a568ed7481c4a0475d901628823abcec11d862baa3a8c01b15c11d3e387871124e6481c5524711a4e62842387ca59240e2c22149c3b503463b04068825b0f0a19c414946ff8cea28e2377c2a5065d1af615c92628cbb0ae45b34613a166085c0328ed68b6717bc8528343214d150e914801e89cb006c8eb83da85eb400c80b41f1873a07c415c82f4802b15841dd839b0d8a005445a44df9be21a8a26dcb9b202d135e34081e089ab1b14309441786f6451a1eac70f0fe644949378671027e006a0d0c5c107e5066e1ea81a1082e236c0cd84d5102a0254458810b068a2e0c3bf86dd06361fdc8fc8ebf118e13dc47044d58342136c470913309ad105e0d0819b0a86105c3808e6b09a9105e20b819a89bb042c1a28e2c89af22a443044838146040c461400b8776158c00584a888ab17541fdc3d70bf105860b083fa80fb01f41fdce75017b02dc05e801e87af16d42d984b48337066c1eac571174e1ea20cdc45509b6066a1e8c6dd0d79066e0d088e103360f541e88815068a13521e8c1250342025446d83d11e4e040c1eb84b1174e1e1a1ebc1a11162196446d43d58342) (ReplayFast.packedGroup 6 0x6fc0cc83b706a21d24157816d02f63c9c08a80a307ae11bc05e845916522a547348ad888df057c8369145041e0dfc16086711ede1b4c15544599e4e040c2c0856f0f561ebc3ba87890de203cc03584590ebe3c6c10883fa88b3160453a8a8f1082196422c43d793fe28447348a2e833306fc00b855d0bba1f3c0518e1b025a0e6c39d83b903320f5a20cc3390bde45520ccc55d1c361f3c051873b02da05ec1e58681001e3c9c2ae87cf07360abc0d3869908323a7c15181d703321d7a20cc4b508de343c3448d3a87af3c9c2ae81a70d3245c404c81cf870a3a7c7ec84b50b0e073a0dfc0170bba3c9c08a816d0aba1f3c70d8125025a069c34c80b5003e1d3c1db8351055a0ac40af904b05160a2414290eb037e192c5dd867d07ae0cbc02d8f1b08311d3e00b855d0f9e028c09686ad855a1cea2eec74f0bba1ab400b839b05be443c1ae82b30aba42e43e485bb0f9e069c34c8b890fae45c47a580991fc11d3e00b86ad0bba04b41cd8713055e1a0400788030d02003c37f90c10f891ab62ee80171e4e1b143a786ad12de2a5456c8347012a3fc43a88b288d5b04b43a785dd1c0e1ab23b2c3430ea307a43a8474f855e1d2600b86c5025a08f470383dd14411cee340800f0dfe3fe43e245dd802e3ff415880170aba1f3c09686c5055a177411e446788ce404a39cc011000a04e2075cec101a203aa2eec0a30832177406086ad1ff2212c4a045dd8ae217743d78ff90de243c44a047118fb2038c64b470f830232ea37bc035250d11665448a63151e02c422c46ad922228444ff857110361eba201c40310bd177652585390eb910664ff920714d50bce8a387a882f7434c14684b4825b005c2ae83bb1e5205b43e7863507361b7c096804b02f6201c05b80bd0f360564247846f1dae0acc03e84b500c20bcc21a90c50796095a0bdc017025a157479486df0fae064c76b412d802e1a642ae83bb1e5205b43e7839b02f602dc18b82e9025a177435683cd0832226a2eec31705d2005c0b686df02f60e6c2ee82010aba1f3c05b8f29025a047437b83cb1a1e1e6c2cc8453055e438c02c80650d0234f43af8d01060a29f237bc01702f615743e78f290c6a11bc75d84b4862f18d4285417b8dbe005c34c855d07761f3c31a81a707361f5c8b8848d1dae0264764802f070a12cc18b879b055e05ec6f5875f152a210446e46df8c6a378434bc48d055a1e6a348c6590d2d15de2bb8ad88c4b3a1c715462187ba26e2302c7b71619160629b853916a515de8778b06817702ec00f414f8bde410439d86908007053c37b800287471964087903e862302c430c827884c314f429c89de848b18943108584840b0adc19c8efe83af19d453e4153878209841d181bb0096114c2cc815924ae075a025c153022a091200bc311002e081456d804b0aee27b405685810e7e29622c0d025168a423c2f68507169d15de00b8311040a2b6c02590cb1656049431a839916be29648608b09055e2a5c6f5866b03d20d0c32c8d6708370f2c6b74311802e0af65b182050e9e005c025820515b62d8c8778b09024a2d7c29b856f0f5237bc15e866314b10af60928b5f0a6e201c3b28b5a840b0ab400b804b057a2c24102920714b108169359025056204fc5a28a9718ea19d4102833d06221fd20dbc38b036d0af6156801716c60af46f089ed0a7a202c58442bd855a005c5ad80c51611005e39c82bd0b02106c38787110096140c15780171c0e28444ff900d145d12762c38f7c802f0abc1dc804b072a0d5c85a86050146005c32891a2802f15340d791d50186005c0d68267088e45b425086df0aee11d492e82fb02064944732849c8aef15342bb8bc48dbf18345b7910d05f63c743f546058c0a19447968e130fd61b7c92881030afa11e47d085c11cd91816302849d0fd61b7c928810305f63e842be84788c0b15343068fad221a1fac36f874924a2040c17d8fa123ba181423b47498a9a15dc3b6470f8b0206bc38880c90c5e06bc3ce870f18a51ce620d82bd0096160415683b90b52409472a8803001d1c4615682bd857a038c31b87d919090af620d85810096427c81280cd057a141c281849d0fc21f9c6f487390db61c4458087c515e61954374471198ea0a6455f449da01e388c56942bd8096106c3ca928924d604fc812909f077616041cb82b1057a1c448128561035215348b1809f013a127429947118e22384c3f087e90e921f1c3dd8aeb15c21f1472847bb9c7a1eea15ec5610a9a427c2818397077606a48b1809f013a0af41c247bb951e29f45c7900e8f3303243cbc79d18b51e562c0879508360eec02585a9204a1e5c317870f1a9e42343e247978836012c2c0909f019a40941c982b10f2e3af457d8b390f760814905479794d60d8c544479587261e5c90387948f2f3af452545818836012c2c088090f2e20344c280d30f31203609290cb1fd637840518711101e284482d880c901f185c78983691cdd1e5e2c08797101e277a40ac2af132d203e15682af1352265c1c88c188f2f106c2c0804b1012154486583990f2e0ab43424797855e04943358711055a1e5c069862f194232641e5880510820d0c64748098c6a427c06687999bca0ab44d445818836012c4048799137240743fb87c721de26a415885808f331e6402548098c6a427c81289b9019a273c8cf8c750fea)) (q (ReplayFast.packedGroup 6 0x1e5641287930f29209e02686f31006209c3868a0d24e6293c2b887d9055e27ea413c04d10061c344c090e114191e563ca89a485eb0e4417a4825a1e62aea40ec441075e4062401c803103212ac0268567019220740588dec903b01343798803078244c43d787c7103a38f4157898a903b44c43d786f10ac602bc8a548198ace2056363915a901f0cfc1c482b7021e2782406d0f3131d20263558d3a900744c43d587750a72200c05886192021200e379804d0f5e1f1c88382af100338f44f847d98f5a1b6c3d787c7208217bc1a3860d0fb11fae1de8ee08fb3213425a47bb8f6e27da3dac7c720811e7630c90408f373c9c34c8399034e0edc25985cd1fc507260a1833f03911e567c08aae8f2705bc00d46a984b61aa23bfc0b11ae51dde174893e8ee710d478d476d8c2a186449b476b8c2a186450a4769a0ae25e23aec34510d51c8630c80b111a51bce2b386f289bb0ecc48242f187422122171c38b09b9058617882e282af055c0b044b3876e12ca18ac4cd06291c3e1f58ea082f701340bd441f883e2c5a383c0571efd174e29b8c908a3f05fc28f458b8caa252a288c7b7125508061008041007a230a265c665099513ce6788f0f1a1511be1e5872087db0edc45242e5812232d2119c091196108be29c880a809b0ab402640b9987633b40c08cc2809b013411780b9086e34fa026c22f09fe08bc15880b905ca01340718d3f0816112c1368c0b05760a142368cfb1a522ee41198fb31a910136117840b056202e4172844b072e159c1dd84a91a7e01341e642e78e1e3392026c3bb0ac606a41cb826d233a2ed40ea90ed216601341ae914d1bfa3ab43fe9150845f159c247822e85cb159c246822f817234fa10fc6871b8d08661db877281730ab405c421784220b9a05fc65914a902e605c84ff0b1502e6117858b0562159c1e583c50ba602e40718563247643b410b875c8173123410383cb072e0864363875d1f6202e421b85590c4e10d42148f1b04fa0a1473d85290a620c9428840b98c4e019405c821f1d7202fc1f691bb1cf614a42794219891a0f2c36386271c7e15643ae821922ae13dc21a90eb1e360b94142846f0a6246122e9c22f0ace123410382b10e0e038c85f86c70ab2174a279c531086e13ca3aec437086a47d23a8c8ed124a403c4904305a1e629ea117c58b08160ac411780e30ac60eec8998f6903aa43b485983cb0e2213346878d0109da13bc695800f060a1da2117c2b1045e1d72120c51d1e6108be1e58d0f045e34e41208750845f313c5ff8285045d1d76158870789521c1c33d8de10a72381c4fd47518e423f5c3a7cd012076343a33dc53d0c17381c4ba458b8ace123c3cd42e78cf60cba122c555048a1ae4305858a84470b9c111822b241d088e67a82231a051d2667987490462088c6bd47499b1e089c6b8473ba17e174e1dd8563035207542e9809f09d11c8669a8d0f0456340238fc5831f1d1c466878bff04523402117c22f19e51c1e88482628b9b06ac390456b8a7614e44b34263901627ca050c263014113ce8fa8f1b1f624a2413e802f09e511be944839704fa3efa201c10f080615aa13dc53d21ba3cba0b4c46f1a91013e2058437084210a421a8be118fa31ec640804f0b9a009c13d40b982e205a405c46e39e4a032a1f4c3e919f51b4e2ac85ae8d5b39ac38187ab210d192e5cd900e88df103469940b988de02e400f46219d5216dc606452d9f8212d2288c4f30a2214b48c2446f88de007a302c42f086a11e22c0ccfd0ae112be32a84ae85c74a2417145778ae21ed407944d79876325c0748c6a88df21a471240bb816a02ea22cc0891d9a015c0e943d786f648ec43443d18a6e14e452443ab8cea0eaa1d8c5390caa185474d8ece8027196400940d78762035c80f40a1816a0284290871e837f37ec80e417b855a05ec2b3823d002e3b9c246871082f70ab41dd8567047a005c773812d04c20e6c26b817b037e42d47f283d70add06fe0968567047a005c773826109ae11643d0856704c206fc2b7880b0f5625045808703036508f609680170d8a11bc2c08ad913d602b43028ad9012a2ca41e883510aee08f41578a950bde07a41a18d1119e23ea4625457786a2025459490e70aee0aa4157864b1529181600b86c50b0211bc56c812d13d602b41c7896f012a2ca408581b10e0e1bc42bb90f10ed51606237812d0b0218144008621055e265c3c9835124c6439c15c82a9138a192e1a18d148b0304b423785810c0b14f487087770ae21ebc3e38e3d055e298a2c0c9a911f618842b887af10362052237c2ad002e1b14096846f160e0ecc1589247152911be2c0846f0562181429e83510ade1ea43d78de90f8e18dc35d91e31a2918164dc89970bbb1b8c80e446f8d0211bc4e789b9233e1edc3fa87f70e961cf415883ab132d16061cd8581076e11641a485dc88b3116431045dd8c4214f415c85dd08ce1d722eec53d0d3242c413e859b020615bc3d58703036a0d7c37e45818d022004237c53d001e202c3e2446785e615ba22cc53d0efe202c4a043d78f521eac6f48703062618120dfcb5904c2135c057817b90162bea096c01702f6177409687c90aba42e40928e1b037e2e247ea41bf87363f942ae87cf01461ab20ccc15f20da4514160867d094243ac23384b482f7005c09685dd024a157470d87cf0d8a) (ReplayFast.packedGroup 6 0x15c43d48de90e623afc096427b87ba09ea370c8a3137909ee13d86f304c224f41b5894084f709ec37088f10a7a43842b783e1124d1b861ca87310e66226a13dc27b0b3b15c41f0c40902f509ee13d83950b3a15c43d487ab1bd21c0c74383e10dc214f48748771154a0ae41a49045207a0d7c554882f03691b864ce88a313721edc4de904513621e84936836906be0ae41a486e087c31ea43d58de90e060f848748aa3154a1e6479743e1936e051c4dc427b83520e541f086990ac60eec13d876fa1123aaa13dc04d0ede14f4870856d0ee22a8c3d4879304f637a4338927e8edf06a41ca800b07c21a641dd89b70a6e43cc4d8834909660c2404e919701c10f86026800b113a15c43d587af0e0637c43b788a321d2205c79c9251221a384c55180a30206183432884f724ce0f8454f48a3a4e6267244ecaa921c226f244dc2e9020a24fa2cec59d03821f123b8d0f3153906ee3b887f8814306ec05081591dad1ece29e87b2912f02bc0568aae912b19544e1488f9dfa1ce491b42e785ce061c0c28ca2911b42fc932436586ca222691a8ed6910f2fcc614818317d1221619e904e90f721ec49b90e111fd21ee43d864b1caa24c243dd27311dd21de04e801e8ee31e0c3b88de30ad121d619f906290e70ba436b473180161bca0e0c3bb0692465c871400b8ab63ca400581c08a5f14bc398486b911638c20f5cb2103d6253a432cde115611f1634087c5001d21862b690710f5121762b3850e8e9b040c63942db8cae1a4c3e887d30f2237c48b242d59ba21d3473c417da052196c08882da82ab055416a4009801200140be485b90b621741158235183521766c182291879039e02f8eb101cd216e6ca8c23045a35d2033c06702e9041e50981071461216607b8ede86f70014099435386f60dfc1a983288e8f1d1c348435984b60d62370c3a123b5144e08581890a261b822eac349057246c42fc910b0baa0f6a42bcd6d07963592429c3b521911be61a380798bde01e2289c5130df1214676a8d14909b1a0488d800e8d6f0d8471b410783d22802001c1070005164e13482110b2508061d3855d210608020e6d16b0d6e0732424c673200e486a423d0eb1e8d210e1df8b6687570eac63a46ab8d563eb220bc37f082d09961c581b90cb20992093d0eb1d6d045e08b8127003d1f262ae8e1b20f241f47ea87c88cd3124c334484181aa034c48244dd876a137241dc713056520e62a786c50afd20d61c9839111dd0f7e1da83de895f124c25743df87be4112412c0cd20311fae82e86730fea1b6c37443ab8fee1cf43fa874b07551cee39d80148f9743b400a47338ce625021bac37504ce45c2375d0ed1275087610e86eb0e660ab44a14733843a03144b246eb843a02544a68965126a186405883890b22248c31682af128518b605886190e65164682087cb0b21087610e86ea8c0718dc642421d843a0ab4176421d843a0bb636291e6843b1a642a7839b0d8a3f74949923d0b7618b43018607043a0324176892f11ee02b415785f9110e247a176c6990a9e0e6c3628fdd252648f42dd862d0c06181c176821d9fd6479c0d383b9079a49c4342821d05550bb641282ec8eef17b448e476d8bda4122375c76d0dd61b1a3b6c13d0dd71db43bb862f0dd624bc30b8ba3106a460447b85511fd60e6431a9171174a243404c83cb240e344c49e82af123e403419e89490fd6254a41ad13b125d1bae3b687770c5e1bac30a80c918a6209605880af11dd1dde3bb82ad127a0ecc1589247123d1dde3b68615055a1ddc4128635211a2412412c76d0eee0ab4412823f06c623ac066909e904b08fc4784777855a1db430a8825211a1ddc3f487c720820ac448c47778c2a15145e586a1127219543bb4825904a481c478476d92ce20d431789370eda02c441c85ad122920e631a91a0906b259c15688348227028c7f540f581ea044a41ac0c51289209682b8e4f11391b863708f808a27144c70c48199032270408789dc9033042c0868b1a84c31ed413048018aaa199493e42618de607ac09689df04c215b43d48de9203a2bec15690e1159d1ed620485708e430e5445246e182163dd2267c3491f290bc6379812d099d04be15c812f229e3bec1a582f08daf159c28543e784ce1faa169c36d05a50a3677e82d5027107be1b4831083d71bcc2b387b51032157489887af0f5a1bc418d86e11e5239d4081848d0a1e142c75d84c30816128c17484b51a76347c1468cf307ce00c43b186d703d609b486387d71f72469476b41eb83d6217c0f746e1906a1bcc09685390dc244c43d48de90f563a1c3909045055e0d7c1b491310f5e1f1c3d58e8706222002390c721104920d689887af0f8e14e4379812d0dc20ac41568e3d04c51ed61b587b48e431c84822436b8a720dac2b648338f324272417c1030cca211a3dac6f3099d1e661af9044899f08f40bd879888831ed43d7436b8f521eac6f4877b08821aec3608481099e0dac36848279f76209a416cfbb243626c2415c68103bd1b861da86e0904f486c50c4825a436281240ac0710b01200e73a879581463a12379c6f310060134497927321c2259c47b84ab1c0e2432379c6f3104e200c2b38795095620523cac04d0f2a14f44d285710f5e206c41247958ade1ebc3e387ab0e061ea46f4804d0d7619c43ca90e10c8217bc412c2af1325))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34cc6a48d291816172401383fe806f0b140e582af01b6159c36383cb0ab200dc06682a5055242a41348b9108721d7c02085710f561c0c2738e5d21b500de2b386c70ab20f2c16281cb055e036c01b81a724523a042e580a304260104027421387720e54153829d042611fa027c04f00d615da027c5670ae212a43d487af1bd21bc474287ba806f159c363855907960b140e582af0896036c0208037060a013c1538f5504d210e478d87a50bb216ba21cc6f503fa160c2d7404f87720e5425481f7026a48341bf82ab1f16399c0fe82228083156415782b924fa0104153859280830ae41dc832909de0f6a01bc005099a159c79285710f5237a41828037054e3d3c2f185d91a72003c2478437009e3c6c020846f068e1622182c5710f5237bc1828438806f12a401b874f0632088a254c71123d247d223fd16d04d2197a239c6050bfd11be06987b7121110e63318900860b15c4744867b06090fbe383925e879f10e423c43b18ace123c69f42e785ce221a1cfc0651e9d093665a8187181508ee266882a823f08ec17b40db858a072c08f82a901b63552124cced1b26060c661411f823e036c0f9c56722b5047e08f80db0762133416281cb052207cc110885d0dae102c25183eb1a5211cc67d82390492091c6848d4918163abc391847e83e70b140e583c103a207cc06d82c5039606a45da8753072a0d2416f41f3876213348af85fb079e128c22580db058a3db442e83eb1a520aec061826d03e504ae2f985f50b09047e1d884cd10e5036e06d82c5055e072a06dc567040e0ec426682c503960f0408f80d901b60a7c126839f025622e485885fb0645093608f82c503960a941f78567091a098406683cb055a12fc237874f049a1c4208fc3ef0762133416281cb0ace1b1c1ca83cb055a3b5c24686d705d2200408f80c90572482462743ef8ace081c1d884cd058a072c1e081a9072a197425480d901b60a7c45d81d50a4e147436386d702620fbc26544bf897e23b232ec567040e0ec426682c503960f040d484a901b2036c14f8395117612cc2fd44a9858a072c15783cb1dae0b140e582ad079e159c25482b910021b1a254c3b1099a0b140e582ad072a0f3c08f817905d231fc2b38f770a52220c70e43cf8762133436b43b18ace0ec43798017047a1e8428543b18762159c32e83cf0cba0e54398817b058a072c2b384a9019a123c27b82af0cee205443d46778ae21eac6f887030ea219dc35790e92242299a357c99b24e6262a182c305101919de549927314c1197e36986230b09197625482c5039615c43d4877b019a156434c8563078206a40ea84e90c9710fc24244e7a2c2203418284bf8f66245a182c4bf021a0c1225fc80d036a0e3c8798a5e87ff123c21a8429081610dc6a48d2918162edc79b83fe889b464c7a3801a87db0e541f643e18ce61aba1d8c017047a1e8436b42f3a10e38f44fe420d8db24a320e5c3dd000501460288982825f09844b140f58a7a14dc4c140a98a7614dc52a40518a6e202a001c3e1038204bc00180a90a7601440bd88a10ad901460e0812f000602a41ab83950a7605fc07a84a3024a49cc4ce887f072615bc3d487ab1bde1c0c81e82b9153a0eb491f8051039503d69398aa301ea192c4ce40f5897e0ec455040a986ae0e5429d9273140a05ec2b687ab0f5a1b6c0548a1f024a25e481e82b1057227cc32e8a188153192c2268979097e2872028c05101ea06d2001c12f038202a400183b5041a26f429e90e110c20bca106c357034e386c29185350ada43cc3d4820d15dd0bce0bd8aa88007000c09183570f8a0edc15c866105e5000e09184f902fe00a42b687ab0e061ea46f784cd009a0ed48798f5f24b249bc3388051027e006c4d88ae91132000c54e40a9944a02a4510812312f214f41ab856d0f521eac6f487910e06218441383a906be19840da8a1f02064334445813f0cbe006c7b192408153048c4bc804d21c22812014c53d0a6e26da001c38f23ca02a40da80290005119e2f78236825f04bc1f0c1c11c0e285a097c1c1025d0bce179853d08cd0bce4db82f3210d0f4e1a49146825f04bc13082f116ea2412097c12f09ce16741ca83d3082e227429d8b9924861eac1f082b9069240f437044e7825e139c0bd914118e60fa4081856d0f521eac6f4878920ba28942578a1e89cf0f4c20b87cd07c20edc15c8349228e1ea42b84417924e49cc4a243e98a7614dc58243e195de49cc54e43d3944a49cc5024275906221c2106c417096504be70385710f561c0c097897921d20f84502412f920a15c43d48de90fb227cc158820d0f4204bc1e988270479083650f8537120a15c43ec89f306aa069c3d686db0f5e1f1c3d58e870f521e446f48699072a28148798a19076e0ae437e835f07d204b4866813f003621c41068f4704ea12d21f4c1a7072a0edc15c852f04f607e432883e923c61aea1f4c699076e1564349867109d23ed213dc60d0c7d07ce14283e883830f7413d81c103e626bc29e913309ce2b8232ec677110907ce1ee827b038244cc5708673024a041456f41c1877642d42b386c7077644cc1ab81c10cba1f120e0c69922661f141ca82b92162439c0e081f30f7a21da13dc3dd04f615c43d787c71c7a29a43b88ae524e60ac454d477187ba09ec2b887a91bd20e6c3b889af21c22a6c75f817a8ee3) (ReplayFast.packedGroup 6 0x280c0dd841b05a9055e0f48cf319f60f2c3b94041809e03140098051040201047938103020a055a020c537008215bc3d48de920ba055e27f812c80833c9c08a8e7502da14dc8799087144e1ea43d783511bd21f1c08082af13ea010422d40518a6e442402780c502ae14dc86f81cb12f2437c02841cb8a6e437c32c90870f5a1b6c3fd82af12e9055e29b91090a6e437c4bd4041817a01f4020914508aa3032009c04f0026055c3358567095a2d2c3638d5882af0314009846f009e14dc8848f27020614dc51486590ae21eac3a18497214a4202009c46f0a6e013c0ab866b002646442b381cb0cb21f7a0e5c5370ad21eac6f88f970732013c00182af1bd617fc29b85690f5e1bc453c85ed0396219c86c4013809e055c23780c5041a0e642b386c71fca329c009420d946617b4106415788de055c29b85690f5e1bc4401415788de3c9c081804f0a6e031426585690f56055c3c488630259055e29b8f27020639d405183e305a6134c32c87ad0db6055a269c9fb10160abc50e41579e4e045473a80bd02ae43cc269835b055e202c3748a190ce24352269c5ed13ee1a3c40583510ce245144f944cb9e4e040c73a80a307c6045429b8a2b0bda202c87980bd039615a40018a270c1a1eb4107835102be12d436d832f0ca219c4374446f8996013c23786ad018a14dc884897e899714dc062804f221214dc86f84bf0a6e202c2f6856912f21eb436d82af0d220d0c4ba44bfa1c225ea256d273163112a638087e11cd640aa24bc80b143511be87089be88b727d43ce8a2a846f2cf411b8a80887310e4590401394aa004c51e44398a72116c11b8a7887ff287c1f4c2af13f90f9e15789f485ab0d0c0f485ef1ace3fb46cc41098cb2125c084903e85a719641a185f10e8e4292168c65906720b52167d0870f561e24249804f07fe12b416782d109e509ce169827287c714e41f18ed10eea1e246d041cf8942404a0ddca3303d2280a0daca1f2052000a0a3c19f0a0a04ea080d01d0005031e29e85391301031606287b5018e049489980c9047a1e5a063c04f07761ed4899823d002e0e6c06382af018a154c85c90930676049428281971e7a11fc2ff8ed7054a0962078c2af131d031e35383cc818b051c0da80c5028e04040da80c715462be430d8b04818f06d407881a9009e1a64793816d1cea1f5c1d380c721ce02641dd81ce818b03148778acc836b06d407881bd020207040a38e81016e056476b80cd03762c141f488c8836b03c40de8e75016e05640da8ed7019a0f9a0ddc1bb20390f9e33981bb0d7504060a380f1009e201c1d0918707ce23240a380f1100e013c1d0918721e62d040ad810102420c8a1f3cab11636186c59343a1900e0f040d486991e4e15742cf83a722e2099c0e7427182b610e48734147a26603c40a3812c836b44cc09641058a6e04142b441019c22056c08041059eca218a078d13304e2041429e804f21c215bc5698ab10f521eac1c58de90e063eec0da8abd0206056c1a890e7033e033403580f084e344cc08289a713ca0f9c2b887a91bd23eec4e6815b21ce10e433886ba820b0e8435681c104e2056c87384390ce20412138c04f21c209c455543a18742013c2b3913308de056c1a8808521cd11be1d085370ada1ea46f4901d105a26e21d0c53702ba051c00b823d074111061a1903488730d4437743e7a1de26da1d0c39b07410f4e1d98d6287433f9487989ce810b42fc3de82b302760212138c6750209072e0e59086846f186422085688397487c32141298a6214ba027c2c5009e072a07ac12512ed02162848085033d013e1578037025210e434c83a107ce03d427c804f0f4103d601b8439024603d42b887af0de204a4035924481eb00dc09484390d320e841f3806b07a603d4237856d21c21ebc4ba897d0e5e1f1c19e85ef208208dc138857688df0f4c23743e785720d341f3446fa1e6282221cc3b9006e0d5c21c43e7822e3d12153c77f181e2832094c03706ae04a208bc2b917420f9c08b42119d26462a094c3d3006e084423783a1024604a4153856707720f3402784ff0bfe123c8de42a7854e421c3d48de90952438425f412989f204a49368665033e0bec00490a2897f1edc4c744a98f6e297a23fca6321c2265a237c567249d084601b83bd05722e842378699074219841f38117241a3f3c461819f027e058c2ea83cd0d5608f410883db0ce215c43d487911c5247d4153c99521c22982108c3a10d320ae410882a705460a748f08e3a88df0ef421cc567072a48521f3c1ad07cd0ffe29b908709263d9a1e9c03706ae1af401b91330782013c85a43b1801e33542698d2a85e308ec0bd4037806e0b1415681ca81b749cc4c44037806e0bc4130856b01b60ec42b687ab1be21ea46f783ff11aa10e415c82c503960ef41e9443992a624ac83d895a87ff243448a907b12050ec613086f312c624cc22d897085e300dc37982c50396159c15782f105720d24400850a85e308ec178430584761a040f08956806f00dc18287a1058a072c1d883ff077a1c82210cedd1b3d0ffe11d8016876313dc1d843058ace1b1c01b82c503960abc1e588010572013c2b386c70cca0b140e582af09ee123c2ff84bc8427156c31885ca806f00dc36b404f847608f2020c2a5041e150a01bc037089613342b383b11a7e108421a8429086e)) (q (ReplayFast.packedGroup 6 0x3b5c0ea852b01890416082804d0e1a15c43d587430f5237a4014812f071215c43d7800302ae206c1f441578ae21eac3a187a91bd2043c36083450cb241da097ca0f0d82043c1a2865906be41da082c02902fe1b5a01bc82b025900a60148105006e102208ec3990f1d031e7038914806f007401481050732031c2ad80370006159c363831d126e0abc0e18c15124904166f080c7817a155c014801d039615bc3d58df10f5237a420b812d006e000c063859d063a055a063c1eb1066252205ec417003a1b5a014c029018e00740548304805300a400e8037017a381c48340c7803a00dc0638e07120e040605480db8f6a04b2063c003077a00a41d3855d0d3202f47948e8102da02dc2d3845303a2031614f85cc817b007401b8003055a080403d80bd1712381c3b28900817b381c20d407b855e000a014c01d006e105c096802906d62522014c029082e00741824029882e04b41d3855d0d32069c00183bd005216741ba87d7070a3b5c035c32103bd00a620b812d003a16745ba8571121a106c3d5853910c20e2474381ee803b000c1568012800700a4035801d07ba000c0e0912f063a26f2014c7b50052000c0e083dd003a01ac0798699077606a489789b90ac61dba014c00303820f7400e806b0052031c2b7817b225e1ea43d589b7133a37a43a183450cb2043c1c490770d8101ae00e80f300060704162817f00f60e6408e855b0f9e02f405483dd0f8a438c0668100808f0d148fc401d87ba00741fb8003128202a4478853d21e61baa00ec04707ba01ac478853d003901ae02384cd00d60314009839707ba159c3638fe50f8903160018013072e0ac431b84cd07ba070416285670f8a38447f2835121ce210c29480cd217e0dfc16080c50b0607fc06d86271c3a040605190da81b712347778d0f19e60a3c166880880d701ac023c003073213341ee81c1058a159c31b80db1a721234247855b00f63784740875908160fac79484a3023a249c1f18201016e0d9405e91591a4633dc60280471a9616ac0f4864e81b7000c1ee85670026049421480a1237e07cc066856f0f5e1bc436386391ce9031e1ee8003038244bc16789b680d7004c0bd800322660704162882b02b60d4487380cd0f7a42fc09d819f00d61602054d133041901ee1dd855b07323a047948759111d000e3da817b1c0e000c1ee807b1409000e3da80031c0e04b41ee85710f5e1f1c91984f71435000e70380a902f6004c1ee8003143e28144828537210e036c3d587ad04c61d0c18d86db021e0e2432c880f068a0b5c50c81890d260ad41db834f1fdd02a670380c70152202c0018a25194e287a063ce07018e040400983dd000624141678a1e820338fc32883dd0006287c29285d30e9a25e2063c0c702020fdc09740c79c0e031c0798003120a287441e812512f1031e079880b045e031c092890c8203381c1e8856f0f521eac6f48df10202041480e81b51449041680e8a1d143e20f44bc855d119e0412214cde1002504ae160812a8837004c48144178de6013400944098026013c4a792731251100e18e912f0ae21ebc4d6881b055e1aba0abc399058a0abc0e18013126e24940f4805119e617fc18c815687ff0abc1ae43f782f6004a1f1c013082d0e960f48bf4869b43b400b41c39e323fc40e143119bb606da179c05902e90b4e649823119150076266801c859f421c29b86591eca40ba14ac3fb00a104be37980f3128208bc09742838c0e14b200ec7330039075e33981d6822f0d3408b417d871605f2130c3450d2109161ca85d4846f1504257421385d2084a097c6f3025d08361cc873084074a24141400b8732002a0e5c56b043906ee0018ae281eb05fc01b40f382fe098206dc537080503161d28244808310a41fb401381b614f4884801301e6031402084f9142103ce06d84092209036e0208013018a381c07a40419c0e0102067c5ff019d010600985050081033e2478d34808303140098125008215c43d48de9203a0abc03dd0e112f101060628013024a010487080da8083004c09280c5009e0e6c2aa85ff210a01ec2f684bf008243844ba407b945227e4028c5ef008307a485e8d6a8027004c02080c51c0e283a020cd25002603140278a070cb2421c3d487ad1bd21b6c80e87fb140a0abc4f84013809e004c02880c500820e6406780f324e601ec1578b052322425c7fc407b873237ac549804900f503ce9398b26819f28b40548a550712185c6fa407b8eca33ea028ce0700823c9c08a8e75009e080400980c5145a0e240288a1f04b60ecc80e862d0fee1fe4524873d0f8e1e0c05e82950c820bcc03d82030bce136a028ca2d1cea028c14882af07fe164430684b520fa43ac1fd90bc808303140098e070081012659381e915250106870898280271ec400984ff009e010402881bb002e14dc8c890870f5e1bc40e5866b002608343178049055e2bfc32c86191a99012631790870f5237bc46a83990a6e013c6f5804906a208da024d0870f5e1bc43d587890a6e05fc16780490162357c1a18a8c8093102c07980ef00d6009c02480cf02ae21e408486ce841b0e642ad8dd9020604120e5c003055e10e43ca8e8083771ec4020804f0cd6014400980c5146619640dd82af144a096c0e584ff002d072e1c48537020a15a408187ab1e523a1c2ad8311149d06ee51983991bd6) (ReplayFast.packedGroup 6 0x1fcc3a18df11d9600743528ba1056a0b641b782d704de0d0c5304049814641743f98e870e86025456b8a93071201241a18272812b41743fa86db0fe61e241da86730cb24184258868f213622041a1840d0a0e2a1a03dc00300f6006404a8811146102560018153100e0e8455a8b1f0c362cb203dc00300f61334426407b80f61a7c1cc86c71fc901ee001801906a20ab4157812500f63c9c08180950b3e284c529804d1401025679381151cea0d442ae83991fca00641038125099a069c0e2809503321a9204ac12500320e641568fe5038a39d479381150aba081c26681a706ea45c410c809b039d01ee0018a9915ba0ccc33582d4809b19642d9401980320254865804d0c6a04947ff8a1715be040c1da807b010e2b92026c095003201347ff8103024a18d486583b3208a021c3fb8a2d0e7a03441b1829910ca2c6a026c019012a02840928635219601ec5198b11009a2c9a03dc07b0129028631a90cb060242ec51983b50ce644943fb873d0dba1f1c03640958032025402581ba80fb000c03e40958006006404a80a7099a0ecc02780a102462152050c00301aa0282053c00321ce3844066851d1c3619cc1d980a18d861fdc39e86dd1e223f2c3848ab4812b0064025800307c228c2025c0030129007630b86151599006600c86350006006416284cd10aa18dc00e8201109a39d483c815b21ce0d441598e991df222243eb905104ae0d4c30f812b0a11007600183bb10aa0e9c025816d1cea02d405d80a102b2018400e884c809f000c88d4019809e029c0678019024a3ffc05e8a1e8033033c0538019009e3ffc0818125076a01bc55190451c9e1a8a00cc04f1bc204941c680c500322be2067c0a7240e033c7ff8103024a013c80e806f0fe6137c50740cf9bc2013c7ff8103024a0e341d98ebd010e292200cc6570a8a0062062cfff017b040c03740a78006013c03ec69f10a901be249883e80db035478890390c7e0a5c71e864123a6121c74b85a30c3a01543958208809f0494037807b009e2c1451286590fd6141c57b404f8766013c037807b0ab63ca40818e8101463784092920714aa01b450a407ba17608ea037c003009e37840378a5b1616430456e406f800606f42ad8f29022a3a0405b801f0206378409282c5040201bc5118b03154e19cc32c82d120ba1fac2d98aed0fea2bd453683510db601f410590690d1d01be00183b30ab63ca40818e810146378409283e114a6284c036d01d0cb2358c1c487f31092145c3128754809f04940278fff020601b40378b05144a214c57f406f809e01b47ff8103024a0ecc0378a4f21922952037c04f00da04941cc80d100de3f9403d909909a22cf203dd099168101be068804f00da3ffc08a8feb0aa204941cc81a700de45c4342809b00f62b5c8d58b5680f70b1433584cd0ce6196464f8b810c9a1fc2037cfff0206049403780d716ad01be1d9865920c2212429f834305622a32036c6c51ffa1f22027c003024a013c5ae8a5b16162d8429f81a3076a03442499057104639bc3f987f71f461b44378873d0562113c0768297045a2a62027c003024a3c9c081804f15fa288c4298b02809f000c79381030766013c52690c914a5013e00183b31e4e040c068804f00da2d5480c85151ac5013e001806f009e227c568406f8006227c56a406d87663c9c08190c90006208c2f782b11521013e29f83d2809b03440e64029800604f200ec12506a20cbc423904a80270f943e887d31bd21d0c83b86be8007000c2ce804e800700742ce853d0026000c870856d0f5e1f1c71e82af14b900760148013000615c43d787c71c7a0abc4c6401380260074026853d119214f4001856d0f561c0c87c81b7015a0ab449b404d863a0074009859d005223fc2018002802701b4009804d0a7a15b43d487ab1bd21c0c87c90e10b3a1442026c01305e201344378029000626842b887af103603c2026c02910de23ca009c013009a1a040ef83f680db01b400e806f0a7a15b43d5870321f2438429e856d0f5237a42ce8ebf126613dc49685ed0006159c15780ce80df01b42aa86990b3a1ed403d85710f5e1f1c71e85710f521dec0d480a7093201ba053c02900060abc23f407b80060abc2b887af0f8e00a471e860a80df158c1848533019a192a036c7b500da05ec1fb853d0ada1eac38190f91cd64384498406d8f6a0fdc014806f0a6e23e42b887ab0f5e1eb474387890f8e0c6c36d806c80df1ed42b687ab0f5e1eb474387890f8e0c6c36d80c500db00a405e844b000601b471e807a80db05ec087885f0052000c1a282610cb20e8c10d810923f2063434985c70b4a1254036806f055e2edc410898b0eb61d8c36a83890d96184405340c587ee00a447c856d0f5a1b6c01480030cb21fec15788ec80f70abc4ca40298202031429d9109005203d403d80c501e649cc6f08a06818b01ec01480f501b603142b840db9c0e28ca062c02901ea01ec00191070fb20f9a054c9f900e20e9203dc31d00f615c43d787c70f5237a4062803701521b0491984f71cb101ee00180c5005203cc08e85710f5e1ea406d804d20b201ec0978a1480f7000c01480f30ae21ea482c811d0f5e1f1c082807b246613dc4fc412f90360abc50141058ae21eb418d80291096120c42f40c58732000c1dc802901e6156c07a817f020a3ca43ac81391dfa))) (q (q (ReplayFast.packedGroup 6 0x344c11a8d408233424c5d18f9d1fe23fb4944815906a6216c0cf9213053a00ba080c69f1bd63e747f6909303ce046442d8101021104668498ba31bd63e747f8928924260a740178e55033e070a089c1a9053e31dc2cc4105889618640588c68820302b413b8e870e6a1f0c3f48e23208204f2046c029009603bc1e5811305e204040b681bb011a0d0c65281050222098a082c16d0bde141472d816c81e3389c886408d811a00d401d80f081eb1d7c5e78f1a81e342fc31b8628811b06ec077816d068603bc1e5811305e2040407a832107920f140b68b9301e2004408c85cd01f203dc13e828104fe20c462582230ebe02bc0468f9b079e0412078c0ef0796044c178816d02760e945fc80750a0a03c21d2c3cb01de05b4687831924390bc6080816d061201c402581bb021609761a08257994a2fe40fb8c58822703d4190800b1bc20c742d6810481eb03bc13682b281df02ec02480bb055e00a41e582b10642095c089863704ba0c2489980f51d7e1fdc37883891ea203ba12ec04b1a2a0d140dd41138642044c12bc0a3015a39d408041138e7e0c7205dc2af069a02ec0898fdd0d8a0e6c3898a19075e097205dc34d01b60abc51285610776467406d834d055e28941dd82b105e20e94844854d0ac249ac0d4825708f611dc24e83230b2e02ec76942578016095c2be863718e10e9600583a4869b036c15882af069a0ed41e98b8d1fd50f4e1da825723bd0e9612b865315fd0d367ee860d1f490bc606d82b1055e2aa4362863702261b9c0718c9c8227153c34c82f081b70abc8f382af0562044c1e9899d0d3e0f141e5823f0c6e2a841a685ed153e15f42808d9117a6036c1d28a04869b398c411908f0ce628141a68a9c87a70abc158811300161b9c0718637193a15f464a4113855e0e4430b8de51cde395431f80cd06d21f043e1909f1bd23a1c3b4811304f10f466018c5301d2320a1d3c5951f1a08621d2c54d24d615841acd19d22c6422423b8f71093a0c8c2de80ff017614ca191c58323d90c5e26e871c85e31cec84f4257937a02b4554420199d2363c0c18cbe81fb1dac5068617149d00361e583a48017003400584ab0c6a1b7c1b2862f091a34da060c0d506b1029e18490ef06a5003600680fc80d70f2c01440618ce60d1432b8012801b18d40358ed7019a0eec0ea80c11bc2003428e87cf014601840538e330fed01860358ed70776075428e87cf012e0034070806110e2222431a80c11bc20334096889f1bca0bc410086731cc6179c2f7816d069e095a006c06b1dae0eec0ea851d0f9e025c191803b0b320a7c00640c180d618d41dd81d507323b5c28e868501821f3a035c399077604b40d383171eee14ac28e87cf1e5200ec2d3809900d60e121d2cd131806061c656431782d618ac0968019062d03f631a8388801b0eec1cc81a7074a3ddc0ea80fd001a0e142918f28874b0eec1cc851d0a56173479440c181821a5a188c0af0a8e0c421d1c04b03fd0e86219803907f1000e00186b2843b000c10e4389800621321bac0030ec10dbe0018a848667000c199436b80063cea1b2c0031f450d8e001891286a7000c49a432180062a9a18ec00314450c26001894285e3000c58542d9800627ba168c00313a10b3e0018b0e8583000c59d42b580062cd214cc003168d0a5e0018b54851f000c5294273800625aa137c003167d098e0018b0284c3000c5b0424d80062d3211dc003148908be0018986845b000c51d421b800628c2106c003115d082e0018ab48413000c58f41ff800625320f9c003164907be0018b2883d7000c59641cf8006204a0e6c00312dd072e00189588387000c47e41c1800625ca0dec003158106de0018adc836b000c509419980062b520c6c003124506260018a9482f7000c53b416d800629b20acc00314c9055e0018a0082a7000c53f413d80062a62097c003135504ae00189d88243000c4e3411d8006279a08ac003152104260018998820f000c545410580062bf2080c003137503d60018b0681e7000c5a840f180062bd2076c0031591036e346868b105103662be843c81af03642d340cf849a346a062c5011f8502fe6058181196902f666a92791a5502ee34d869d0b0902d604f84ba814f000c80e8aa68143028451686551465028632b80be812b11b47e2407b8006041a00ec2ad003204b427e801c809b0134549865714e5013632a865914f101260018854803b000c00c812d09fe0ac454285ff0c6e350a00cc0192196012a00cc01900f6007431a81251fd63ffc0518103009201346f080951466281c51680870caa0da478940959bc201247ff8103055e049404a83b524c202d204ad24914f1013600c807b00920abc31a801d012a0284053804c816b021c55840a7900a17bc82e8e5f0c8502864fa8a5d14f20f7c5384095855a0062026ca33140e186c515401d824a006403d80491ffe040c1578635003a01341c6865700de028419c809524d227f2050ca7b201a0ab455e4095856e0ce43a08dd0809b013452a8a03083228f2026d05d0fea1d2c36d8dd115022d042f783430d21007609280490cd63ffc08182af0c6a0ab41a8801d009a195c0378a0f05aa27f2026ca551406013450a40499ffe045409083b90d8a48f43d3908a803b068c7ff811502063fac157812521760ab41a88049071a195c037905d076a) (ReplayFast.packedGroup 6 0x6f2052c04b059e02ac0e5810b07121b043f987f50e060c6c735804704de13dc15a40538436047405280ab0096014c0ff40aba2660e22029c3bb0712014c1b0833f0cea012c3db87f30fea1c0c36d8f2f0f0207cc27b837480a700a4103833f0096083433a83af03522dfc0f785630f6e1fcc3fa87f70e061d2c36d86dd061a0c3c3c08053027e05040ec80cd103a40642438209087e110c2e88eab0ece07cc36680ab0365029610d811d07120ce410282b70cea0ebc1dd81a90ac644cc052821d04e61afc3fa874b061e4a2409f8eab03b210fc41240a5842a03cc1cd810b06720adc1c58675075e1edc3f987f50fee1c0c3a586db0dba1f1c7c081b1061a0c3c28a8535015602940a08b7d0902053c0ee411d8096048414b83af07121afc6f487d106721edc3c08ef10256196427b811c8437086c11782970f0a0344006421b8712381c116804b0436081414784f71d8a08ea14ec395099d0a5e33a82d0850343bc03741eb81a6035418e40f385b219d41d7804b03d6042c19b82bd0d7e1fd4778831b03d60ccc02384f701e509f662b82e284ef086c005812084e3481c006425780e2095a134c8511a21099e148800c84cb0efc85881d502ca0f5a131c6730dfd09864fa811112e908d632c89e8842f12e4048420b8b0e49d20fcc673165507962f690b6837317b42f78a6e836f415c480419984da02c405689d2831316c40f6418196921864565417d8cea27320b6c57909d1058e110877c82bb19d415a4159821a07ca058c0af016201ba0aac4271c89054e2618858828f33646018181195904f6340813b83ae003a062c0c51d5104be82a83f51c1a07e2092c5211e69048e2c191b2822b158441c8b79091502361a2808c820f0c8c70b41058ce6115c8664101867e0412046c67305b501be0838e0712ee04bc04689a700de0454477406f811a269c0918e0712ee01bc8768101134101be083808d00de269a091c08d020e0b147038977025e269c09190ed09fa268447780910cea19640878ccb05923322091c9a7020e048c477806f821e26a40838e0712ee04bc03780151359048e0838e0712ee04bc08ad0250a0e26844d183390cb21db2046ce0712ee04bc935813f020e13d44d48015011a19cc16d89ac820f04bc7038977133e041c4d4926b027e19cc08a89a10d761fd40918e831c52269a091c12f0a96381c4bb8107135249ac09f8395213e15843fa8e8309b212449448119835242c4299829f0c12454a08ac99f020e0c544d441079c0e25dc097909f019a15840d490ed13420ebc08389a70a9612649448533087e4062083ce0712ee04bc87689a1226623bc935813f072a0eec84f81a902020f3419a8105135a1a6491e8fdd05c23d4c1c241058cea0ebc32a88751ff61adc3e84101825e1b1481689ac811b381c4bb812f068a0ce44779025134100ce15680330bde344428385fe80f717bc68b8f4d1a2100ce19e8343155640942f78823140d00be32b865515610036024808d01de0ab403d802f031a00340a980330246049400c817b022a062419c84ff0cb20dbc82440338066012c0bd403382b204240568153075e0ce415b8265022a141401940819c0e055a019c36f0e39003601482ad02b21a641e4806b001a04040bd80330ce2398c35d836f0fe61c0c0408109003213fc0c44081815a06e428281148067381c1388156805f04140178033001a01ac01483c90d320d0c08080290bde0204703821a81030574701823c806700bc1a183a2805f0414014869900d60034156802f06a617bc01980810016208c1b140818bde0ab41a983c900d600348d6810703fe091415c8bc905463032019ce75038602b462e8c6303d209140ff402f80d60464017921d001a01ac2ff803301021d7c5fc8c4b054a03a463c4033805217fc1dc806b07921a64019800d020204ec0a382670279051e00f86e502be051a09ec5ff0d320ee40d68219070a3e2c1bc8599013e47642ac813d04d2188c0f2832f02c615942998505094104f62158f7082770a943d2910b053a083c2da8bdf003d00ce0d5887d063e0552017c06b02320ab490e8f57005217fc15680c90ab21a641e4806b001a0ee409d8033018606b41338447005e0c6421984750f4a449a017c5ff0202051c0178f8b055500ce064803b0066067c21a875f0f4a0a74889802e8277003403582a5012e1b943af411980d600640968163042e0fec90e4105801a0ab40358029009604141a1820b0eca0cf4167410599e204140f49219059d041690c81bc80f705fc04680ef00d60ab4025807b035e381c082817b02b2055c1a2810b015a3294625803b1e1619bc76b410582fe01c41a3923880f703bc046804b00d600341568e07005204141a38119001639d403d90ce82330414090812f020f07a485e8f8b1ac90416084800b02ad040608b8f94801b01ac156804b00520f246f5800d21263fdc0808f9d1fe23fb40f381050c2e0dac097820b029a06640be865b2286044411a8cc4820b424c7fb81011fda04140db820b0d7215548198198820b424c7fb81011f3a3fc47f68f190c3204140f5836505b2053405682610222311c622823517b504160fc86b90412155414b865905a904060ac86190c2e041c0fc813c801b00a4156804b1e32424c1e48ff11f3a003408c8fed02763fdc080813d03f20414083413b9806)) (q (ReplayFast.packedGroup 6 0xeac83340f381b6291c054806f1caa282c045890b002a1524514839524a2040c15c834902560a7481e89f903ce1cb41a3807108cd036e045890b002a0234054806f0d8a036c51487a114820c9c50582ad01e5036e04686c50116242c00a80a900de0e2c7c0810b0a8e06c451f8ee7015a282a00ac08d002a036c14d80a51452023406d829b014a022c48586c50e0a0c6c3808de9015201bc3d08a41021a447c4fc82af203a286a079c2ed0119036e38587ed0e0237a40798107022a036c054806f1c46282c36082ad2041036e06d80150e0237bc381808d038e13d40a08b14822b03cc06d80150e0602a403781070fde29040a08b12820f03cc06d80150e062c640a08a4681e702343808de901e613d475f801681e70234076d26b0116143487684ef03c202aa06dc0150e161fb4046808b015201bc10e8961128e0e4c06d8e231c26443480b892d0ca218344ae811509ea222c04040db81161c046f780f2802b03b438286db0e8a0c6c046808b015201bc06d8107247a19440a6801501562ccc0a1833905c60c1c4af414d81da0234382831b01b6041c04586db247a19443e5829b0287242c1f28a42820f023404580a900de25845a7875d027e05149358a4681db1c2c3f687011bd20234054806f01da1b1471a8e05015643b482b8a4681e7198c48540ed858a03b404580a901e503b627a808c81b71c2c3f680a91c6a01ba046c08b0152011c138823b21da143a045c14309fa050c04580a900de02341c58081076e0d447f2902521760e5c68d834301b62a1c5238acb052602ea06dc2c50cae0b2c6ac8ff70b8608e4163408d811602340a1808b01023f9485d839716322ab430b8d51020e3a74191849d0cfa23a2046c3ed0101022e04586c50285022e363808b06a20edc054806f01b60074076838f011a43b411d82930019023606d808d0499050e00e80ed023b43bc006408d81b6007400686730119036e27e90250d8a02a4037823d0ce6003c105860102da204472a8a0b056227e42f782ad098e350a054c143029e02a400c90bb09fa005a054c00b0152381c48540a9829e050c0058399023a156c06d8e07148e1b14862871320ea02a428640db9c0e050c7f580a3023a37840058a0b02a629041748a290cae02a444880da8153002c1748a29023a3784505808f029a02a20a9c143001604746f08a0b1fd6028c7ff81030caa15047cb87e70636447c4fc86a901b5053e08e81431bc2002c05580810abe13f427a814f02a6282c4858a47148219d419f917482a702ac1d6811d028602042af814f09ea13f47ff81031bc207244ae892d05ea25820a7c6c5218a20e208ec11d0287002c138823a82831f341ea80aa823b002c0a0811d0286053c0a9816d9c0e291a0aeca870bfe07940acc08f00e230020a9c00b0a8a054c83d86a1179619540ac82ad158905661748e071451054e2a28feb014640520a7c00b1c0e28fa0a1d08d1c0e286a08ec11d02831b140a1411d8282002c08e8615147e481c1568af0823b002c52392070239050e0a791e7055a050a0a7c55111c63ff43e4850d091641d20a1c62f1aa205060c086150c2e2b0a095c34b03e104861518728823b0ab457b41158a9a49ac00583bb0cfe064c0a982ad211211f2089c4e10a1904460478786816302c44e040038006070c0ff811104e5000e0018159024103060cc90fe811b0304076406f825601bc4ed86c5011a25fc095806f13b6045485d88f502261c544eb4113825601bc4ed811521760fb40894115811a25fc03789db02560ed42a790b903461a6405580810cea157c27e907509ea003c47a846b13aa13bc2708ec3028607246688b870a661c5c25284a7087e146a089c4f501e71c64172408d825601bc05289da80df04ac079811d02fe04544bf808d137e0e54935909f07764a2403c806f136501e6089829f216217ea037c11512fe04ac84f80cd023a03cc4eb806f0766439412d807913460ac44c8406f868e264415880ef113e01ba08ec11512fe04ac07988f5204a0202046c12b022a25fc935813f01e6275c04688f5204a21b4055408d825604544bf926b027e03cc04689d6822b03cc4eb8115244e02aa08ac0f313ae04ac1da905d0e2a1fcc6f488f51be2045428189d4822b03cc4eb8673001e082c34f84a3010e12a480b8e93020626fc1c382f8820317148ff40f39c8e04ac87680ab226623d4935813f09ea04044ea40ab8156272c15a80f3166e1b1408e8ee7055a2cbc08a8ae7015e3fe451a411d8156272c55c80ad056a03cc59b80a5146a39648ef40f381e6272c055c00b015503ce15a808b0102254427a87ef166102ae7038a34814b15840d4854f0d3249ac00a8fdd0d8a15fc0b6845f0229022e27e80818d022ccc007401d803a0ab4071805383d6180a00ec01d044200a400683cb055a014c8738637217e03340408057011610dc69c40819a2a301411481be80a70ab401483cb001a00741108613076618dc6828d1504561c7200ec00d00a644cc1c482b1203a1fdc3e386dd0e7a1fcc1d98291009605ec00e810906020d4431b8d150faa01b2029c2b10101013e15c83b704e9011e10d804b00a60b4416780ab03960d1410a810b053202941b38eff04de03cc3f986fb008e047402786ba823b1aec27b815c81e7012c167838b0e061d0c18981b105ae0b0405686511c7e) (ReplayFast.packedGroup 6 0x434087897a821327a408580f3964e04344e440e786920e5415c91b10bfe180412183da818b03141f98e4b0b820dc206ac87109e20f6a001c10b000501ee110807a818f031c00682910566007401483cb203a1fdc39e83b30212070c03882910c6e035438e8bf7045632347b48c24818f00341588280817b34ac68f814f1a69029e61d81531b6901f603e80e7014e49ac02880bd0c2e09b441a8de71caa23aa05ec07d017a029c9358ebf0fee1f1c063827b1fb9039e03e80a724d6039c03e80a724d6014410e8415002e381c47589151d7e1fcc3fb8df10dba403c88680f10c1a03cc156884081e71214079843f0e1d039e703890281533e1c006407d80fa04741a9407d839a087403e81c1009638fc0ff86510ce63afc3fa86db08820ac40c640a78152029c0e640a9815202f600b80a51c0e2442054c0a9014e046431b80bd072e05b41db821d0912153407381a90ac2427c0b2816b2112140485f8869043203fc5ea853281cf039c0cd40bd8232087405480a7017a1b140b683b70316039c31b84890337210464a418b891215340d485610a020d620b6c17722be0eec2b09162823302f405380a9055a05b4182909f043a158428084890a9a1b140d48291043a0f241e5829f055203bc6c8821917aa03fc08c866b1e06370c0de8cf282db0ab414880bd014e1b1402880a9027e10840c581051d7e1fdc3e380ef04f6087424484790a020cc4498896d0c2e0f42053c267014e0c2406a81cf043a112c136816d0d3e38fc328901d211a43941d98b7d0e3a19cc3fa836d04be14642f585e90c8a066c30e416d8d8e02f601480a9043a014405e8421038e062c10e8489024a3a4421884d6817b00a42a6856102d902a60548fe7039202f4287909f0afa3b8c6d740bd839202a47f3813f084202f41b1848f11a102f6054857d017907260548fe71a65071e15680e3108232220dfc427084a30320dec2cd0b16253a096c0731815022e048808a8033006409641bb9b5236cc0a98c388363026c0d841b79a6a005468f41b5836a06da0dccc7d02b232020dbcbfb1802053c5fe41b5836a34840a98d2c836b056400a8d1c836731340ac8c508363118422440e181c6038402f926a835f00141fc41a3841608420cccd15180a061466d418b87b231fc2ed41819f423d0c5b78e9082f7000c13b4175803213f409640f182ea283c15880f082eb05d40bd87e314a905ee1478fdd0c1a1b141cd80f10e2648ac51b417581de03c20b6c4890afd03c64fe828f02da283c0ba8a55073648f436280f11ffe3f1c16f910f145a43ac14a40f1851e05d452a89fd01e2243c0b68a0f0d8a17bc7ee860d130602b41c7817b14a213ec637417582da283c1c889fd01e2243c1a38071051e17bc80686171caa28b44c18feb014605d40bd8a5109f6023c61083cb187d05ee2f783470ce61be41b4869504f21cdc3ed417581e2243c4fe828f0bfe091427d8a3714a20ebc37c40f1851e27f42f7816d141e03c40ba8a2d03d2403452a854f247a3f7480290bb21d60b2451b8f850cea35a20bac39506ae0b7a078c5ef051e1b1452a900d0c2e28b486580f1130505b64fe82ad0bba287a0b4c59522a5057627a804c802b104c00a407580ea00520acc4110029054e2078014829f103400a414d8be20052027c349009d039621780e482870d34006414189aa012a095c5b707410456008837a82230f6433741079d1a0b7435840ed847a42e400b40e5843a140c07240bb81a603544f9407380e60052028c21d0176122402840bb817613ec028c0511d8a005205dc051043a04b433c800b060205dc1d78de10d0202ec0a58cea8177240c923890121de02ea028c21d1bc2002c1cc80511256240c1da9247122e1c4c15780ef01c618dc2be8f0080a308740058051042603b42f7871d1046398c26e89090ce2083c1ed40518016014448390ef104624e42f782af1235014610e8de100a203b6076800b036e24043fb80d30f8e18fc6f2860d1fba2492028c399044207a41a18deb00a23e2c42b4087810e08dc32a854106be1e2c82140f39b2e0052076d0ef01dd02c644b80b081b7016490487e502e903062f68014816717942ec8080815700540b48d2881530ff400a4003800601b61d9800c8007000c0d7804706021b043fb873d0dba1f1c036800c8007012c0bf82670376012c11f8209035e1b0406a8e6f0ef240643f9860d014610fc3818e1d00064942046c10b021a2ac2045c66b0a3e013465c407780ee0052040c43d03160052037c00d21de06d2009c3450ce6004a00ac08d01b613d404680db0a9602ac84f926b0ac20eec00a808b015201bc059808124a2040c0608395251203b403c908881db0eec0d484b710d5030604080c1002a022c054806f128e44f455682b10bfe29bc0dc8158818302a4037801501024944045810b0cae38d472a87e7125a1b6c3fd82b11239020604680ab014a005c935813f011602a4037896101022c641a286730a250206045808d0156029405980c10ac2036c1dd81a9072a0d54157808121124a2415c91ce818305744b040b3811a02ac0528015011602a4037821d01822d240598acb05620572060c015015201bc79c80c10116087492a82b1150617fc08840db811a03b4055ce0701b6291c054806f0156286c72a8e568157036c52380a900de395450580f30156)))) (q (q (q (ReplayFast.packedGroup 6 0x4c6d941cb9b76004c6e64099813200747e24137805204da0e4c5d70375054e0a98db71b4a0054618415382a6053c0ac8c2c838b2f642994153987e054c6d641ad9bfe003a031c1a91dae075403185df07823dac7de41a78a821a82064c22b1e41026e06180c90136069a04bc01d035a3902001c097000507060e0800283873a3c00141ab9f06000a062c0c5000506060c0800282db05b4001415d82ba000a070c0e100050396072800280a3014400141a79e86000a052c0a5000500ce0198002834741d40014125824a000a0ccc839000505ee3ab800282eb1b2400141738fba000a015c02b000505862d4800282b73ffc0014157a4d6000a0a4d23d0005050e84f800282834444001413b9fba000a09cceeb00050486812800282373c5400141039e2e000a076ce7f000503ae2af800281b715d400140d98ae6000a06ac4f50005031e2818002816f140400140b389fa000a051c4fb000502662a58002810f141c001406f8ac2000a035c6c50005019e244800280a715fc001404b8afa000a024c57b0005011e2bc80028053153c001401d8a9a000a009c1591871003694084788007000c00680471c0e0d8a006c02900260074006920700dd000e0258e07008e05ec1a280b702fe000c035806f0562095c0ab40478026002c023402980521b1c0298046806f00dc0638049010e023c2ff8066810f0abc0a040678182300201bc0b709f6028c05b8feb006e0a1415880c700a23ffc081803b0092026400581a7002e140403380b30cd604e437b80a101f22fbc5b98289076e021a059c0b3016e031c01b82b11fd60a1428080670132005c0288fff020600ec024800b07da021c34081491eaa10ec21b812119e502ce05b80c7006e0ac47f582850a02019c051827f1bc201447ff81030076154404c83990016069c1e283cb0afa15d406a80b301d9035600b8087027502ce27280d510e21e347aa80b280cf37847ff8feb0076002c44980f701b605dc77e8067048a035406c83ec814702dc0638feb006e0a1415680a31ffe012404c83990016046c17484fb01d61f1427282b90692082c8da411b816e031c0288feb006e0ac47ff8049013213ec01d8017028a06640b94037816e031c0288feb01463ffc02480990236005c01b815b028a03ac0a1816102ea066628086f682eb00ec0b9cbeb0a023bf20b0c39900160ba427282b90692068a0adc1a700160e6404c8049016e3fac7ff8551018e046c01b815b0a0205841a483cb0cd61bdc0508c4282c30edc16f857501da139415c81a282b70edc1578713069e0e9c280857501da139415c820b0cfa199c2c682f71f1a05820a4c67317e104ee08280f0810f05240a28a3d010e28da090cccd0d02335c113813a806f00dc08dc4fb016d031e0ba80b68093026402480c702ea0142063c07309f600dc039807102fe3fac7ff803b0aa202641cc800b034e0edc28084fb002e031c1e6857501da0ae408d84e50416193474982f7251205841428f9f0a66070c157917681db00ec09c828d1dfa03ec07c8329250a0c9429982a3051218247c640c782fe040c1a783490cd6013477e8061028a3372030c9f514060e3403040b780920266029802902ea39d404c80c7016e03b409083b905660506077800b0c6e038c70441219e4e15741cc86b51d3e131434c81a70282422c1c283ff039103b6793855d07321ad4262802902ea39d483e85bb0d32069c1f6879b0cda3e6441d837f05423d4c32381208133014c73a80c70aba1a641cc81a70fae45c4839809901da0edc8458fe1107503b6029802902ea3c9c73a80c7239615741cc9171013241cc93887d700a21ad434c800b034e3a7c0b9838507720f0c15980ef0332408c78040c79ffa014e02986c5001a0a4400580e280a71b1413386c50016014a03dc65700f5025e04f80971cfd02a60d681ab003d02160a6804c80db3cfc0cf40258bfe0094300401380260ac400580a90396000c042806d00260efc157804b0c6e18cc65790891d8e3872054c01300da002c04283bf02b6007470881d10a520abc31b90bf103e18ca009c013003a02a2009c06d0096002c0638085038a01241cd85550d7219440e5817b00060e2c876801301d901b6306806d1cdd0726141826a810b002c1df804b0392056c00e913306a2074400682910109072e876807c839343b428540d585720d241ca84c9053901a603480d48387069c1ca83b7057212cc144809922e1000e00180c6838315347b841bb8bfe00942fb40d181a20282012c243004901560e18d1e804b399c2dc81cb19e609442db85b50bea160c2d0822100aa101401281bb038235c46be84eb039d070661a8d911dd213ac6e241bb8e4a1c6c0f68d91059a34ea02ac5b904a216dc2da85f504420154392871b04a6070202ac2510b6e17d41108253037601540e641bb8392305a02acdaf00aa1e8c7a085cf060206ec8b484ef17da054c67341cf8d1235fa053c0a71b550706679802503823ee40e6cd891b16054c60f41cb8bea3eac2fa8ddd1aa907266bb81531af1070e5ff81531a5507066d88c3702a6369a0dec3bd00d242ac78441b7846a27220cdcc0b1a52054c699410782aa02f2018c58f0b064a4c083402599e600940188c2a831b1a04007822503ad03162b0808119a603148e6418b82b22ffa0b5c0c11a9104760db8bfe8233) (ReplayFast.packedGroup 6 0x7241e5814d1a91021e0e48087001203ac700801d044201bc0b1806d1c02012c12c4087844201ee004809880df02cc047406d8796014a007c04101aa01040fc800f00da01bc21a802480df02dc025816a80db02dc06080251a69010601b80090122253c0248cb5009632a2019c06d0066002410e8071151a08545384033806600240208c0a806701b4004821d00de29c401983470bde0ab4134406f80d6002410e810b00de0854546406f80120874038803304b901b64c98009043a01bc15689b500f626041dd806c80f70b0c4c9406f801208744e0834100d600cc03d89e280db002410e839700660f32020c21d011e07dc05b8c59103232d2019c3cb227e01c41e58255181500666058d4902b234ca008c0af0dda4842004c0b3010e002400880550032094c083401980aa17fc0834011801202ec0438011063202ac05d801108463552008c0d9008e002405d8087018e02cc00c81b50bbe03cc0a080110b1a07140d882ba8033002405d8087002706ec2eb819a8013006404380c702fe00245ec804701b200cc00981bb1bba039479f858f08ba067c07f8ba90a65004e0638087001211ac09d8019017605bc037866b0066004c0ab83bb24f205840d681208027031c0438009003202ec0198095002603a41bb8041033e49e4071806c81d3031c0438009003202ec0198095002602cc1e68fe506fa01040cf8f6124f201b2037c395020101b660581b301d206e2019c0c70176004c76c8f051aa900260638019001204ac79584bc8013002404381d5003201b2004c0bb02fe031c0438033003a014c03781d5003202cc0ca8109004a17fc8d7824302ce002205dc013010e031c059804b017606bc08b8195021246bc8e090bf189d045e05980c7010e012c05d81af047a045c76c820b0761045e05980c7010e006402580bb035e01b603681088177012c04380b300aa0554043804b00aa0654059823d017a00941d8405580aa072408e403381ca07440c181088033004c1ad8087032e055c2ff86370175004e059801903160ee404380c7002601ac0a4813b073642d487583cd033a0504019408581b2117c0e2403382122f440da401383160ee41488087018e02cc009804b216a19ac077808506a205bc0de8ba1022e445401940858522004c02580ef018e0ee485a866b055a062c0438171033a4934019cd5902ba01340428033015a31420b8c0c7010e02cc08b81410c76160c0fd818c822f19ac02581170243351469781591815045e02680751815004e14880ef0242062c04380c70166004c08b844d0cd5045e09080872512062c0638171072a045c445418b8522021c0bac0ef0bfd05c669d80851a6904860598681002e021c15785ff00260ec40aa81208177038c6428d430bde02ea0b7c37324b502d602181a9028602d40ba409d813a0a7c0704167876e0cac1b98fe482bf077c11e415d836e195c44a414f893e126c286412f81aa20da090c087016607547db811c821334ac0c58d3481f72f0c02040f3973e2e540a78015172e05545b240df823203c2062c03908b1012607982c5021e042201fc5ff085e17fc033803f056217fc033828b03b100fe09280ec801b00340f2833117fd003603a807303ca004c006816f02e202cc096890122de037c85483f48027031402480db001a02640af8121251204b40f283310026037c627803f08ca0fe4880858703c5037e8548eed01be41540e04013818a08f409681e524f20cc41f9820b0ce6004a062c1e524f20cc40ee4099825a1432032c0fb17fd00360f28331001a13b40ee800d09c603ac944809903ca0cc4096806507ea025c0b38e39189d019600680b303ca0cc40968f25079603ac2e28065033219ac78d815d1a7501960d480430b8a334c17d859b07e2064a006c1e5025a171406280650a5214c400682eb1c1a17042868009032e04bc2cd819383320eec1ca8382825f0294335400d825a143404c81e5066204b42e2819703260bec0d083f520aa0fe4006858303ae04ba0d0c12d03ca17140c9819705f60cc400481d5025e303484a813d854a05ca097c1490d02072a009c0131b7d03160f28331025a00a400e88b307ea0fcc0d080050bf600242c38583032e03143418f4f0c42072a032c09903ca04b403285fb108901960f29289032e04f4198812d0b8a2da460680651e9e163c2c180ff07f214cc037800881330794198812d0b8a026401f8e211f8a2f3423283f90b0e160c07f84072512079c097847100de036c8b481770356065c0c982fb0396075e1cf8c0c839701340eb81ca825f04b41fc83310b8a06a41c08377220205dc09787ff00ca065c606804d1759079e09683f90b8a02cc274838106ee2f0c880812f05fa01941ae816302ba2eb20f2ccff24f202020f0c04b181504b606380b703c204b403980750eed04b609680b70bfe012c69a41e1825a02dc02580c7011e2ffa096c0d5018e02dc03e808f025907766e08db502b230ea0ecc241003a014a07dcca9030e343a020cbd9008e03647258043098611b422e8041038a161c0ec80fb016612820ecc04301f61ee48e441af9d4606bc20041d58166031c0a08ea3035f160c0d74183843a031c05988b280233a8c20080112335051e6568147016e33640c18f3d1a2507462188836839f023c1298cbe839b053c65e8f2b1e7a33043468cb68027)) (q (ReplayFast.packedGroup 6 0xd1416280a500160074041805d01360ab424e8019079601da002c157027e050c052817f00ae020c002808f1722028c02e80171eda3da404a82ad093a00640828a72800b050c0bf808102ae015c001817f0146457c0a182af01c1000e0ab814321da059401c80050862000a01cc14302fe499401c80870126008a041c14302fe02dc040808e80af05fc04180b9025a0d5412380b501aa015a05ac157053a02dc0c74083816a020c0a1817f0101020e05a800b077602bc0ab817f0106032c05c839506aa091c8f88f95014605e205cc0b50286002c88c82b101630294005862f016102d60a1800b223202940bf8b91016a18bc05c80b1900a02c462940b9828605fc0478157185e2e441dd80af209a0a7405185fa816b001c0a182ad01c100ce052800b001e00cc11f8615138605744c690411be6069a059c39d251207d405c401380be004a045c24720990216039806d017a302a036c17f011e094c05a4053803a014a033c13b0c460524014808b01660fb4042806700da19b205ec04b17fd02d60608d490096030469a405380ce014a01fc03f0169025e01f8096807b00fc01e40bb807e085a05cc03f04c902ce01f8198815f00fc91d40ab807e458a053c03f0971026e01f8102813300fc3244053807e014a009c03f1cee004a043c03f010d02560a18395013a4a2485840938bfe0024040408b855e04b2044c1e100a9021e2ef8fe703a50206157888c80ff13bc000407d807e06a42748e3080f3012c040407782fe022a018c029006101be00484e480bb01741f7406d8012053a028c00900a100ae5ec802a80b70f0403c4047844203d2008c011058a011c024866b0012024432c8cb080230b1402380490cd600240488b5713d20d142a380111526016c13e8cb9069e2d0202dc2c500922d5c4f4801115260c4406680ef02860342008c0710021011e10a8047071a0b1433589dd02ba0d1430a90910fd21f1c820899500b6011c4ee8615058a05743358d4d0e3e3fcc0be830280b70d3c158862f1b39011e32d810f058a19ac0048232807f036406d8d3e805b0e540a1809d2161009e004850c803f00240bb8ce1000202dc07881450296255200ac1f705e5004e7528532800b020c03f801e8003004c00280231a7e000400980c10846372a009d117000100160048001011e093c00080390112016c20f80050026338401f8015099a03540958e0d004e00b40e78d851e42366a016c00119c207346c980c91b01005601f8001002a00140098ce119e63cac28684a30492330c0168dc6807f392c002801d0346213a013cd8d1b6e1a346de401580020024123808e80270884047817f00de018a002c001085a00e467080091e56036404780fb03560314002812f043a0fd40108147028a0ac407e400580023cac944831911d22ecc22e804701b2002423481130389000667080090002009c2c7801301f6001410e80190182352478f81c9004a17646638d871b7237543df8c40802700540098d48802b000400a8c0a804f06ec0b54015802a05ea002c0bf19c1000600085e703ba001461d80151b5613ac6e486871782371a002c0010bce077494485e1187600546d58bd71b92087c2c1858f0012130487586670a1a0fcc01481c308c63ef2000cc3b19c237040008f3f198602e407280051b6a00946e4879f0b1e176401f87bf1b0100060048ce1014e175c7008fb709d60bfc6c084cd1b92325c1858027043a01b4228872701a60002036c2210032161c2fe4027814e13ac6e48fb701aa38046c08ea71b56009c0048ce100ee061405c84511b261ce4392824b058a1c6c0c48cf280c7002403e40059d4e3edc00280d5235d00ee01d91fd018500f62768062804702f402580aa8043052400b401980da019c010804b004600f400c406d807e028c004807d004201c45ff403f8046008401e8108804708842ff80a30c7a08842ff80671e4604b400e8023024e052404383cb00da090401f91ee810f08840968023024e17fc05180210012052403e8071010d008e11085ff00ce3c8c0118021003a024c1e5806d04821e943fe4093801208842ff80a300fa01c41ca8021010e04ec313806b05bd021e00b83470131015e1ca81570286017c8f940238042002411085b91e4617fc2fc80a31dca025423981fd23120c8c03e814900d602941ec8bc705cd008601182210012023c218802100ba0074029812504820374076402384420024047843100ae008402e80db010e008c0af4087803a4804159806d015d015e11091228047002411080a3011d00861108009011e028c010817300120884047843b0442002402b904d054a026c11140218012088489a8009044207dc179809b011e0174225843b086201f4043805b1eaa41347bf8f59004233cc0ed82d3040208c465b8c6119c6362404980230eb64892043c009055a088402e808f0876026c04385bf0e91021e1108086815f0254111409b84420024047805d003a10c4156806d0a5203b4043c03723590176033808e807b021c20e808700ba03b4294803d00ce007404d806d037d026e051863a80bb0884004809b00ba3dfa04dc087013600f4051863b181a0f2c051863b04b1026e2128086813319cc613403d810e088420e8067012a060422285290332477408d803d006e026a04ac287050a046a043c1c91c0208840438c1123ea) (ReplayFast.packedGroup 5 0x12c05b8054801705fc01b8ec7022a002c0038015000a0edc0358133015203e40969289069e0abc1e480a70252007a005c00702fe00dc088400782fe002c0038021016e0242010c00702ae050c005817f004202dc85f80ca8043055c0bf80f70286017c010817905720d241ca801500d60abc06b82ad00b604f409881230d3619f41ed40218146001e0ab80f70286017c0058015000605fc010802d019621640038023004a13b403c402587760092011c17f02f201a40738022805b0084944815701ee050c02f817f01aa00b40bc4025804a17fa010c3bb2512002c0bf8091007e01cc0018088802b05fc00a8037012200840d48143077600ac05d809f025a009615780aa804300540bf8037012202dc00a817f006e00840888000804300540bf8037003303540484015806e005400c80b7002a00841a4817f249606440ab80048043005400c805302fe0e5419d80150032008405b924b1e0e0094156804f0009009600a8019016e05fc0a883950676492c783801f00620522010c015003202dc0108395067600540bf924b1e0e0ac401d8025003e00c601880051e8e01ba012c01500a60062010c3950676005400c817f02920ac405b924b00763c1c029801f9c0e000c15380fd0c5e31245ee818518c900661ca807b004e130c262835500420cec00c802500de001200cc39500f60d5419d80270946008c034801e802b0e5400a82ef0676028c17580d5000605fc00086e309da039c0a94015814603541ca817f002a0cec00c8025037617641ed86e30001006603f8b76802b028c039800306aa17fc0608c3e800701b40518e070006015c00c8015029200d401c80a11962381c0018015003200d401c803700ae037a01cc3950c1e001201ac003003200dc02b801502fe3f7c01c8091072a00d40024039849e006201ac2b9023e21c200cc06d016e006200dc0a300090066703800301e200540a4801902b6448c00d80a1006a00e41a385ef0796366201cce070006005400c815b029200e400d80210a3e018201ace071992373c2f782608037006401c8003002a222c002401982fe07dc01a80370269005603680a300da02dc00a86810c8e006400d8f6310e1006e00a80190d02000c0bf80591fbe022c14e4019a1d6006200ac00302fe00e400283b700360bcc1ec8015057e0d3c7aa832a8037015c0018039000a01b400d866b005201ac04d4057816e01b201cc0a300d900663358fc1073601ac09b40059716381c1314003800605fc04780810285000e00280190006028c0ab817f055e05b2002c00b000a029401c4019800a02940058019007302dc008401982fe050c7b48b91000a))) (q (q (ReplayFast.packedGroup 4 0x1346584019876e02bc8768157028606a40bf83cb069e0f1c0d2802b1e660aca008c00b000e0edc057815721da050c0d4817f251200441a783c7034a0e14101829f05650046052800502b6009c00c82b1050a0a1c022811b002200ca00cc005004e050c052815b22e600641e48053002202c200cc003000a0cec00ac04b00c9002e00390ed02ae050c05281a9000a05fc1ca8349053a0ae494484b300b602cc0b49136800f381c00380f1000a056c001800b002a00641a7801f12f625d42f7865900e22f9c0938be4803f381c00a800500062f8c0398071014627d433489fe8033381c0788015000a329200ace07000a056c08c400b800e0edc0028003072a222c1a4829d05724a2400a919323060cb41ed8239001646640388b6d0545001e19a83470032381c1a2834701e200140ad897b13ea001c08682b1055e00a409d8149073601ac5c281390b7619b404c917704310066005801580d60fb2005ce0705720e540028f9501e2056c8c183db047225d43f78a02800f381c1a280f1000a056c4bd87ef0081001604280a3251202dc00a800700160014037820b05720d2401b839500d605fc9258e931e0e0bdc438910304720c7c7c9400b806e002c0bf80188017002c158812d02fe007a005c17f0016007e01b80908017002c02180150006) (ReplayFast.packedGroup 3 0x874003804b038e240c05690ef1caa1c748478905122a0ea4484813b07360f340338b6b1fa62dea003c143000b0014001800900c6028c06082af062d001670380030012018c05180c11202023c2ff80751865000e00280a5010a028c00b800310550016001801b0109000e0038005000604b41a780cf000a000c00a40078016001c1db80af21da055c0a180a5035205fc008800f072e0ab4158801907960694015809d070900660018047003d003e00380a5001619ac0028003003200841a2800f0046301c0c38cb0804700140ad815d1caa00ba010c66b000a056c68b815d194a023472a8048803f19ac002815b0a3e)) (q (ReplayFast.packedGroup 2 0xeec05582af0019001600180010012087403180a32512055c2718097077602ac14890ed003a01f401e804b08ba00140a980ef011d001600180010012087403180a32512055c271809700490006001800700c6028c004821d003a4a24002804b0002138c00940078006381c004814300a223ac03180a30182) (ReplayFast.packedGroup 1 0x60024031821d014600040ab83bb2512138c04b80ab052205d400180050002002410e806301464a240ab84e3012e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27104 : (runProg 6 (evenMask 217) (s27104,get4 s27104 0) p27104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h56 h60 h63 h64 h72 h80 h88 h96 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s27104 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4051,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,Z5203,Z934,Z934⟩,⟨(R Z1812 u103 103),(R (R Z6787 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z182,Z4314,Z182,Z182⟩,⟨(R u88 Z1125 88),Z5361,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55),(R (R Z7076 u16 16) u80 80),(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z455,Z4921,Z455,Z455⟩,⟨Z1360,Z5566,Z1360,Z1360⟩,⟨(R u108 Z2279 108),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3451⟩,⟨⟨Z567,Z5064,Z567,Z567⟩,⟨(R u93 Z1494 93),Z6160,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2505 49),(R (R Z7611 u40 40) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3684⟩⟩,⟨⟨⟨Z35,Z4125,Z35,Z35⟩,⟨Z989,Z5229,Z989,Z989⟩,⟨(R u108 Z1849 108),Z6833,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2769⟩,⟨⟨Z244,Z4402,Z244,Z244⟩,⟨(R u88 Z1178 88),Z5422,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2133,(R Z7171 u64 64),Z2133,Z2133⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z496,Z4945,Z496,Z496⟩,⟨Z1402,Z5623,Z1402,Z1402⟩,⟨(R u109 Z2315 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3496⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5090,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,(R Z7731 u64 64),Z2522,Z2522⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4182,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1021 88),Z5270,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6880 u55 55) u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64)⟩,⟨⟨Z293,Z4563,Z293,Z293⟩,⟨(R u93 Z1293 93),Z5449,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2176 108),(R Z7269 u40 40),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩,⟨⟨Z515,Z4973,Z515,Z515⟩,⟨Z1427,Z5691,Z1427,Z1427⟩,⟨(R u45 Z2335 45),(R (R Z7474 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3563⟩,⟨⟨(R Z721 u80 80),Z5118,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),Z6406,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2556 113),(R (R Z7807 u40 40) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4235,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),Z5320,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1954,(R Z6984 u40 40),Z1954,Z1954⟩,Z2989⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4675,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1337,Z5515,Z1337,Z1337⟩,⟨(R u108 Z2218 108),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3339⟩,⟨⟨Z547,Z5019,Z547,Z547⟩,⟨(R u29 Z1469 29),Z5845,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2412 109),(R Z7500 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5160,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,(R (R Z6733 u16 16) u80 80),Z1712,Z1712⟩,(R u113 Z2615 113),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4087,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z960,Z5210,Z960,Z960⟩,⟨(R Z1817 u103 103),(R (R Z6791 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z189 u72 72),Z4331,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1135 88),Z5384,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2067,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2067,Z2067⟩,(R u60 Z3056 60)⟩,⟨⟨Z469,Z4925,Z469,Z469⟩,⟨Z1374,Z5575,Z1374,Z1374⟩,⟨(R (R u108 Z2289 108) u124 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,Z3456⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5071,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1505 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),(R Z7689 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4132,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z997,Z5237,Z997,Z997⟩,⟨(R u108 Z1855 108),(R Z6838 u64 64),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R Z2781 u120 120)⟩,⟨⟨Z255,Z4436,Z255,Z255⟩,⟨(R u88 Z1184 88),Z5429,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2156,(R (R (R Z7194 u16 16) u40 40) u80 80),Z2156,Z2156⟩,(R Z3183 u61 61)⟩,⟨⟨Z501,Z4953,Z501,Z501⟩,⟨Z1407,Z5638,Z1407,Z1407⟩,⟨(R u109 Z2319 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3505⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5096,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,(R (R (R Z6334 u16 16) u55 55) u80 80),Z1553,Z1553⟩,⟨(R u49 Z2528 49),(R Z7746 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4192,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1028 88),Z5278,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1920 u103 103),Z6927,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z297 u72 72),Z4572,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1315,Z5468,Z1315,Z1315⟩,⟨Z2182,(R Z7291 u64 64),Z2182,Z2182⟩,Z3317⟩,⟨⟨Z522,Z4982,Z522,Z522⟩,⟨(R u96 Z1440 96),Z5759,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2339 45),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3572⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5125,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z6510,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2578 49),(R (R Z7817 u40 40) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4256,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),Z5327,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1961,(R Z7011 u40 40),Z1961,Z1961⟩,(R Z2994 u124 124)⟩,⟨⟨(R u8 Z354 8),Z4704,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1344,Z5525,Z1344,Z1344⟩,⟨(R u108 Z2222 108),(R Z7371 u40 40),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3361⟩,⟨⟨Z554,Z5036,Z554,Z554⟩,⟨(R u29 Z1474 29),Z5974,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R (R Z2456 u40 40) u44 44) u47 47) u64 64),Z7555,(R (R (R (R Z2456 u40 40) u44 44) u47 47) u64 64),(R (R (R (R Z2456 u40 40) u44 44) u47 47) u64 64)⟩,Z3649⟩,⟨⟨Z894,Z5176,Z894,Z894⟩,⟨Z1737,(R Z6763 u64 64),Z1737,Z1737⟩,(R u60 (R u56 Z2633 56) 60),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4100,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,Z5216,Z980,Z980⟩,⟨Z1828,Z6800,Z1828,Z1828⟩,(R u56 Z2738 56)⟩,⟨⟨(R Z193 u72 72),Z4352,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1148,Z5398,Z1148,Z1148⟩,⟨Z2083,(R Z7137 u40 40),Z2083,Z2083⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z478,Z4931,Z478,Z478⟩,⟨Z1384,Z5596,Z1384,Z1384⟩,⟨(R (R u108 Z2294 108) u124 124),(R (R Z7438 u16 16) u80 80),(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,Z3463⟩,⟨⟨Z594,Z5078,Z594,Z594⟩,⟨(R u29 Z1509 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2513 113),(R (R Z7708 u40 40) u55 55),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4144,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1004,Z5242,Z1004,Z1004⟩,⟨(R u108 Z1859 108),(R Z6855 u64 64),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z2786 u120 120)⟩,⟨⟨(R u8 Z263 8),Z4451,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u96 (R u88 Z1238 88) 96),Z5436,(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,⟨(R Z2160 u44 44),(R (R Z7199 u16 16) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3205⟩,⟨⟨Z505,Z4959,Z505,Z505⟩,⟨Z1411,Z5665,Z1411,Z1411⟩,⟨(R u109 Z2326 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3527⟩,⟨⟨(R Z692 u16 16),Z5103,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z6344 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),(R Z7773 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4203,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1033 88),Z5292,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1943,(R (R Z6940 u16 16) u80 80),Z1943,Z1943⟩,Z2946⟩,⟨⟨(R u8 Z308 8),Z4600,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1327,Z5476,Z1327,Z1327⟩,⟨Z2205,(R (R Z7297 u16 16) u80 80),Z2205,Z2205⟩,Z3323⟩,⟨⟨Z537,Z4992,Z537,Z537⟩,⟨(R u96 Z1445 96),Z5781,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u109 Z2359 109),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3591⟩,⟨⟨(R Z771 u80 80),Z5133,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6606 u40 40),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),(R Z7842 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4280,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1114,Z5343,Z1114,Z1114⟩,⟨Z1968,(R (R Z7033 u55 55) u64 64),Z1968,Z1968⟩,Z2999⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z4907,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1350,Z5542,Z1350,Z1350⟩,⟨Z2235,(R (R Z7400 u16 16) u80 80),Z2235,Z2235⟩,Z3395⟩,⟨⟨Z558,Z5045,Z558,Z558⟩,⟨(R u93 Z1484 93),Z6006,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R (R (R Z2460 u16 16) u40 40) u44 44) u47 47) u64 64),(R Z7580 u40 40),(R (R (R (R (R Z2460 u16 16) u40 40) u44 44) u47 47) u64 64),(R (R (R (R (R Z2460 u16 16) u40 40) u44 44) u47 47) u64 64)⟩,Z3658⟩,⟨⟨Z920,Z5193,Z920,Z920⟩,⟨Z1757,Z6777,Z1757,Z1757⟩,(R u60 Z2648 60),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4115,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z984,Z5223,Z984,Z984⟩,⟨(R Z1842 u44 44),Z6812,(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R u56 Z2750 56)⟩,⟨⟨(R u65 Z226 65),Z4373,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1172 u24 24) u55 55),Z5410,(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,⟨(R u109 Z2110 109),Z7164,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z489,Z4938,Z489,Z489⟩,⟨Z1391,Z5615,Z1391,Z1391⟩,⟨(R u45 Z2306 45),(R (R Z7442 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3488⟩,⟨⟨(R u108 Z606 108),Z5083,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u96 (R u93 Z1529 93) 96),(R (R Z6316 u16 16) u80 80),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u113 Z2517 113),Z7720,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4163,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1016 88),Z5252,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1863,(R Z6861 u40 40),Z1863,Z1863⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨Z283,Z4492,Z283,Z283⟩,⟨(R u93 Z1281 93),Z5444,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2166 108),Z7245,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3209⟩,⟨⟨Z509,Z4966,Z509,Z509⟩,⟨(R u60 Z1417 60),Z5674,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2331 45),(R (R (R (R Z7464 u16 16) u40 40) u55 55) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3536⟩,⟨⟨Z696,Z5109,Z696,Z696⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6358,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2552 113),(R (R Z7793 u55 55) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4219,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,Z5301,Z1042,Z1042⟩,⟨(R Z1948 u40 40),(R (R Z6944 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u60 Z2962 60)⟩,⟨⟨Z340,Z4651,Z340,Z340⟩,⟨Z1332,Z5494,Z1332,Z1332⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z7302 u16 16) u80 80),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3331⟩,⟨⟨Z543,Z4997,Z543,Z543⟩,⟨Z1453,Z5802,Z1453,Z1453⟩,⟨(R u109 Z2363 109),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3620⟩,⟨⟨Z776,Z5152,Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6658 u55 55),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2605 113),Z3863⟩⟩,⟨⟨⟨Z165,Z4305,Z165,Z165⟩,⟨(R Z1119 u24 24),Z5350,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1973,(R (R Z7071 u16 16) u80 80),Z1973,Z1973⟩,(R u63 Z3018 63)⟩,⟨⟨(R u65 Z440 65),Z4914,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,Z5552,Z1356,Z1356⟩,⟨(R u108 Z2272 108),(R (R Z7409 u16 16) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3432⟩,⟨⟨Z562,Z5059,Z562,Z562⟩,⟨(R u93 Z1489 93),(R Z6070 u40 40),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 Z2472 108),(R Z7597 u40 40),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3675⟩,⟨⟨Z930,Z5198,Z930,Z930⟩,⟨Z1762,(R (R Z6782 u16 16) u80 80),Z1762,Z1762⟩,(R (R Z2676 u120 120) u124 124),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4055,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,Z5206,Z936,Z936⟩,⟨(R Z1813 u103 103),(R (R Z6788 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2708 113)⟩,⟨⟨Z183,Z4316,Z183,Z183⟩,⟨(R u88 Z1132 88),Z5373,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R Z7077 u16 16) u80 80),(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,(R Z3049 u124 124)⟩,⟨⟨Z459,Z4922,Z459,Z459⟩,⟨Z1368,Z5567,Z1368,Z1368⟩,⟨(R u108 Z2281 108),(R (R Z7417 u16 16) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3452⟩,⟨⟨Z568,Z5066,Z568,Z568⟩,⟨(R u93 Z1495 93),(R Z6166 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2506 113),Z7618,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4126,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z991,Z5230,Z991,Z991⟩,⟨Z1851,Z6834,Z1851,Z1851⟩,Z2777⟩,⟨⟨Z247,Z4403,Z247,Z247⟩,⟨(R u88 Z1179 88),Z5424,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2136,(R Z7187 u64 64),Z2136,Z2136⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z497,Z4947,Z497,Z497⟩,⟨Z1403,Z5632,Z1403,Z1403⟩,⟨(R u109 Z2316 109),(R (R (R Z7449 u16 16) u55 55) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3498⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5092,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2523 49),(R Z7732 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4183,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1022 88),Z5271,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6882 u64 64),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩,⟨⟨(R Z294 u72 72),Z4564,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1304,Z5464,Z1304,Z1304⟩,⟨(R u108 Z2177 108),(R (R Z7271 u40 40) u64 64),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩,⟨⟨Z518,Z4974,Z518,Z518⟩,⟨(R u60 Z1428 60),Z5693,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2336 45),(R (R (R Z7475 u16 16) u55 55) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3564⟩,⟨⟨Z722,Z5120,Z722,Z722⟩,⟨(R u96 (R u88 Z1637 88) 96),Z6426,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u113 Z2557 113),(R (R Z7812 u40 40) u55 55),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4236,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),Z5321,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1956,Z6986,Z1956,Z1956⟩,Z2990⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4676,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1341,Z5516,Z1341,Z1341⟩,⟨(R u108 Z2219 108),(R Z7345 u40 40),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3341⟩,⟨⟨Z548,Z5023,Z548,Z548⟩,⟨(R u29 Z1470 29),Z5855,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2421 109),Z7516,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5163,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,(R (R Z6749 u16 16) u80 80),Z1723,Z1723⟩,(R u113 Z2616 113),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4088,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,Z5212,Z970,Z970⟩,⟨Z1818,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1818,Z1818⟩,Z2731⟩,⟨⟨(R Z190 u72 72),Z4336,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1137 88),Z5385,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z7120 u40 40),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u60 Z3061 60)⟩,⟨⟨Z471,Z4927,Z471,Z471⟩,⟨Z1380,Z5579,Z1380,Z1380⟩,⟨(R (R u108 Z2291 108) u124 124),(R (R Z7434 u16 16) u80 80),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,Z3458⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5073,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1506 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2510 113),(R Z7697 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4134,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z998,Z5238,Z998,Z998⟩,⟨Z1856,(R Z6840 u40 40),Z1856,Z1856⟩,(R Z2782 u120 120)⟩,⟨⟨(R u8 Z258 8),Z4443,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1200,Z5431,Z1200,Z1200⟩,⟨(R Z2157 u44 44),(R (R Z7196 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3195⟩,⟨⟨Z502,Z4954,Z502,Z502⟩,⟨Z1408,Z5641,Z1408,Z1408⟩,⟨(R u109 Z2320 109),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3506⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5097,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),(R (R (R Z6336 u16 16) u55 55) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),(R (R Z7747 u40 40) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4194,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1030,Z5279,Z1030,Z1030⟩,⟨Z1924,(R (R Z6935 u16 16) u80 80),Z1924,Z1924⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z299 u72 72),Z4583,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1321,Z5471,Z1321,Z1321⟩,⟨Z2187,(R Z7292 u64 64),Z2187,Z2187⟩,Z3318⟩,⟨⟨Z531,Z4984,Z531,Z531⟩,⟨Z1441,Z5772,Z1441,Z1441⟩,⟨(R u109 Z2356 109),(R (R (R Z7479 u16 16) u55 55) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3575⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5128,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z6517 u55 55),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2579 49),(R (R Z7839 u55 55) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3832⟩⟩,⟨⟨⟨Z141,Z4260,Z141,Z141⟩,⟨Z1091,Z5334,Z1091,Z1091⟩,⟨Z1962,(R (R Z7015 u40 40) u64 64),Z1962,Z1962⟩,(R Z2995 u124 124)⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4904,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1347,Z5526,Z1347,Z1347⟩,⟨(R u108 Z2223 108),(R Z7375 u40 40),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3392⟩,⟨⟨Z555,Z5037,Z555,Z555⟩,⟨(R u29 Z1475 29),Z5978,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R (R Z2457 u16 16) u40 40) u44 44) u47 47),(R Z7556 u64 64),(R (R (R (R Z2457 u16 16) u40 40) u44 44) u47 47),(R (R (R (R Z2457 u16 16) u40 40) u44 44) u47 47)⟩,Z3653⟩,⟨⟨Z906,Z5178,Z906,Z906⟩,⟨Z1749,(R (R Z6764 u16 16) u80 80),Z1749,Z1749⟩,(R u60 (R u56 Z2639 56) 60),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4101,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z981,Z5217,Z981,Z981⟩,⟨Z1834,(R Z6805 u64 64),Z1834,Z1834⟩,(R u56 Z2747 56)⟩,⟨⟨(R u1 Z195 1),Z4362,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1169 u24 24),Z5401,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z2084 45),(R Z7146 u40 40),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z483,Z4932,Z483,Z483⟩,⟨Z1385,Z5610,Z1385,Z1385⟩,⟨(R u45 Z2298 45),(R (R Z7439 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3464⟩,⟨⟨(R u108 Z595 108),Z5079,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1510 29),(R (R Z6308 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2514 113),(R (R Z7711 u40 40) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4151,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,Z5245,Z1005,Z1005⟩,⟨Z1860,(R Z6857 u40 40),Z1860,Z1860⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨Z267,Z4452,Z267,Z267⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),Z5437,(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨(R Z2162 u44 44),(R (R Z7200 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3206⟩,⟨⟨Z506,Z4960,Z506,Z506⟩,⟨Z1412,Z5666,Z1412,Z1412⟩,⟨(R u109 Z2328 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3528⟩,⟨⟨(R Z693 u16 16),Z5105,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2549 113),(R Z7774 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4207,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1034 88),Z5293,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1945 u40 40),(R (R Z6941 u16 16) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u60 Z2947 60)⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4602,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1328,Z5488,Z1328,Z1328⟩,⟨Z2209,(R (R Z7298 u16 16) u80 80),Z2209,Z2209⟩,Z3325⟩,⟨⟨Z539,Z4993,Z539,Z539⟩,⟨Z1447,Z5796,Z1447,Z1447⟩,⟨(R u109 Z2360 109),(R (R (R Z7484 u16 16) u55 55) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3595⟩,⟨⟨(R Z772 u80 80),Z5148,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6614 u40 40) u55 55),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z7845 u55 55) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4291,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1116 u24 24),Z5345,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1969,(R (R Z7053 u16 16) u80 80),Z1969,Z1969⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z4909,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1353,Z5545,Z1353,Z1353⟩,⟨Z2241,(R (R (R Z7403 u16 16) u40 40) u80 80),Z2241,Z2241⟩,Z3399⟩,⟨⟨Z559,Z5049,Z559,Z559⟩,⟨(R u93 Z1485 93),Z6020,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2466 108),Z7582,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3671⟩,⟨⟨Z923,Z5194,Z923,Z923⟩,⟨Z1759,(R Z6778 u64 64),Z1759,Z1759⟩,Z2664,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4122,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z985,Z5225,Z985,Z985⟩,⟨(R (R Z1844 u40 40) u44 44),Z6813,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,Z2754⟩,⟨⟨(R u65 Z227 65),Z4374,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1173 u24 24) u55 55),Z5418,(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨(R u109 Z2115 109),(R Z7167 u55 55),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z491,Z4939,Z491,Z491⟩,⟨Z1394,Z5618,Z1394,Z1394⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3489⟩,⟨⟨(R u108 Z607 108),Z5086,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2518 113),(R Z7722 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4167,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,Z5253,Z1018,Z1018⟩,⟨(R u108 Z1864 108),(R (R Z6862 u40 40) u64 64),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z290,Z4508,Z290,Z290⟩,⟨(R u93 Z1286 93),Z5445,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,(R Z7247 u64 64),Z2171,Z2171⟩,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩,⟨⟨Z510,Z4967,Z510,Z510⟩,⟨Z1421,Z5675,Z1421,Z1421⟩,⟨(R u45 Z2332 45),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3538⟩,⟨⟨(R Z718 u80 80),Z5110,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z6378,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u113 Z2553 113),Z7794,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4227,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),Z5305,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1950 u40 40),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2965⟩,⟨⟨Z343,Z4655,Z343,Z343⟩,⟨Z1333,Z5497,Z1333,Z1333⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R (R Z7303 u16 16) u55 55) u80 80),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3333⟩,⟨⟨Z544,Z5000,Z544,Z544⟩,⟨(R u96 Z1456 96),Z5805,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u109 Z2364 109),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5155,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6714,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2612 113),Z3864⟩⟩,⟨⟨⟨Z175,Z4306,Z175,Z175⟩,⟨(R Z1121 u24 24),Z5356,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1974,(R (R Z7072 u16 16) u80 80),Z1974,Z1974⟩,Z3045⟩,⟨⟨(R u65 Z441 65),Z4915,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1357,Z5553,Z1357,Z1357⟩,⟨(R u108 Z2273 108),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3433⟩,⟨⟨Z563,Z5060,Z563,Z563⟩,⟨(R u93 Z1490 93),Z6078,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2473 108),(R Z7606 u40 40),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3680⟩,⟨⟨Z931,Z5199,Z931,Z931⟩,⟨Z1763,(R (R Z6783 u16 16) u80 80),Z1763,Z1763⟩,(R Z2677 u120 120),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4076,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,Z5208,Z941,Z941⟩,⟨(R Z1814 u103 103),(R (R (R Z6789 u16 16) u55 55) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2713 113)⟩,⟨⟨Z187,Z4318,Z187,Z187⟩,⟨(R u88 Z1133 88),Z5377,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55),(R (R (R Z7078 u16 16) u55 55) u80 80),(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z460,Z4923,Z460,Z460⟩,⟨Z1369,Z5570,Z1369,Z1369⟩,⟨(R u108 Z2283 108),(R (R (R Z7419 u16 16) u55 55) u80 80),(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3454⟩,⟨⟨Z573,Z5067,Z573,Z573⟩,⟨(R u93 Z1499 93),(R Z6230 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2507 113),(R Z7622 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4128,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z992,Z5233,Z992,Z992⟩,⟨(R u108 Z1852 108),(R Z6835 u55 55),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2778⟩,⟨⟨(R u8 Z249 8),Z4404,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u88 Z1180 88),Z5425,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2145,(R (R Z7191 u16 16) u80 80),Z2145,Z2145⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z498,Z4950,Z498,Z498⟩,⟨Z1404,Z5633,Z1404,Z1404⟩,⟨(R u109 Z2317 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3500⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5093,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1535 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2525 49),(R Z7740 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4184,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1026 88),Z5272,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u109 Z1905 109),Z6906,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2916 u61 61)⟩,⟨⟨(R Z295 u72 72),Z4567,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1307,Z5466,Z1307,Z1307⟩,⟨(R u108 Z2178 108),Z7280,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u96 Z3306 96)⟩,⟨⟨Z519,Z4977,Z519,Z519⟩,⟨(R u60 Z1429 60),Z5696,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2337 45),(R (R Z7476 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3566⟩,⟨⟨Z724,Z5121,Z724,Z724⟩,⟨(R u96 (R u88 Z1641 88) 96),(R Z6434 u55 55),(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R u113 Z2558 113),(R (R Z7813 u40 40) u55 55),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4247,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),Z5322,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,Z6987,Z1957,Z1957⟩,Z2991⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4687,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1342,Z5519,Z1342,Z1342⟩,⟨(R u108 Z2220 108),(R Z7352 u64 64),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3352⟩,⟨⟨Z550,Z5024,Z550,Z550⟩,⟨(R u29 Z1471 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z7518 u55 55),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5172,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z6758,Z1735,Z1735⟩,(R u113 Z2617 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4095,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,Z5213,Z971,Z971⟩,⟨Z1821,Z6793,Z1821,Z1821⟩,Z2734⟩,⟨⟨Z191,Z4343,Z191,Z191⟩,⟨Z1140,Z5388,Z1140,Z1140⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z7124 u55 55),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u60 Z3067 60)⟩,⟨⟨Z472,Z4928,Z472,Z472⟩,⟨Z1382,Z5592,Z1382,Z1382⟩,⟨(R (R u108 Z2292 108) u124 124),(R (R Z7435 u16 16) u80 80),(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,Z3460⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5075,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1507 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),(R Z7704 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4136,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,Z5240,Z999,Z999⟩,⟨Z1857,(R Z6847 u64 64),Z1857,Z1857⟩,(R Z2783 u120 120)⟩,⟨⟨(R u8 Z261 8),Z4447,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u96 (R u88 Z1229 88) 96),Z5433,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨(R Z2158 u44 44),(R (R Z7197 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3196⟩,⟨⟨Z503,Z4956,Z503,Z503⟩,⟨Z1409,Z5645,Z1409,Z1409⟩,⟨(R u109 Z2322 109),(R (R Z7455 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3509⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5100,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z6338 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2530 49),(R Z7758 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4198,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1031,Z5280,Z1031,Z1031⟩,⟨Z1930,(R (R Z6937 u16 16) u80 80),Z1930,Z1930⟩,(R u113 Z2933 113)⟩,⟨⟨Z300,Z4595,Z300,Z300⟩,⟨Z1322,Z5474,Z1322,Z1322⟩,⟨Z2189,(R (R Z7294 u16 16) u80 80),Z2189,Z2189⟩,Z3319⟩,⟨⟨Z535,Z4986,Z535,Z535⟩,⟨Z1442,Z5774,Z1442,Z1442⟩,⟨(R u109 Z2357 109),(R (R Z7480 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3579⟩,⟨⟨(R Z750 u47 47),Z5131,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u96 (R Z1655 u80 80) 96),(R Z6518 u55 55),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u49 Z2589 49),Z7840,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3837⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4266,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1095,Z5335,Z1095,Z1095⟩,⟨Z1963,(R Z7026 u64 64),Z1963,Z1963⟩,(R Z2996 u124 124)⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),Z4905,(R (R (R u8 Z376 8) u24 24) u40 40),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨Z1348,Z5527,Z1348,Z1348⟩,⟨(R u108 Z2224 108),(R (R Z7376 u40 40) u64 64),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3393⟩,⟨⟨Z556,Z5040,Z556,Z556⟩,⟨(R u29 Z1477 29),Z5986,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R Z7563 u55 55) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩,Z3654⟩,⟨⟨Z907,Z5181,Z907,Z907⟩,⟨Z1751,(R Z6771 u40 40),Z1751,Z1751⟩,(R u60 (R u56 Z2645 56) 60),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4103,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,Z5220,Z982,Z982⟩,⟨(R (R Z1839 u40 40) u44 44),Z6807,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,(R u56 Z2748 56)⟩,⟨⟨Z218,Z4364,Z218,Z218⟩,⟨(R (R Z1170 u24 24) u55 55),Z5403,(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,⟨(R u45 Z2089 45),(R (R Z7148 u40 40) u55 55),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z486,Z4935,Z486,Z486⟩,⟨Z1388,Z5611,Z1388,Z1388⟩,⟨(R u45 Z2299 45),(R (R (R Z7440 u16 16) u55 55) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3465⟩,⟨⟨(R u108 Z600 108),Z5081,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z6310 u16 16) u80 80),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2515 113),Z7718,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4155,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,Z5248,Z1009,Z1009⟩,⟨(R u108 Z1861 108),(R (R Z6859 u40 40) u55 55),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z281,Z4488,Z281,Z281⟩,⟨Z1254,Z5438,Z1254,Z1254⟩,⟨(R u108 Z2164 108),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3207⟩,⟨⟨Z507,Z4961,Z507,Z507⟩,⟨Z1413,Z5667,Z1413,Z1413⟩,⟨Z2329,(R (R (R Z7462 u16 16) u40 40) u80 80),Z2329,Z2329⟩,Z3531⟩,⟨⟨(R Z694 u16 16),Z5106,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2550 113),(R (R Z7775 u40 40) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4208,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1035,Z5296,Z1035,Z1035⟩,⟨(R Z1946 u40 40),(R (R (R Z6942 u16 16) u55 55) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u60 Z2958 60)⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4604,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1329,Z5489,Z1329,Z1329⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R (R Z7299 u16 16) u40 40) u80 80),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3327⟩,⟨⟨Z541,Z4995,Z541,Z541⟩,⟨(R u96 Z1450 96),Z5797,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u109 Z2361 109),(R (R (R (R Z7485 u16 16) u55 55) u64 64) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3596⟩,⟨⟨(R Z773 u80 80),Z5150,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6616 u40 40) u55 55),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z7851 u55 55) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4295,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1117 u24 24),Z5346,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1971,Z7057,Z1971,Z1971⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u1 Z408 1),Z4911,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,Z5546,Z1354,Z1354⟩,⟨(R u108 Z2269 108),(R (R Z7405 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3417⟩,⟨⟨Z560,Z5057,Z560,Z560⟩,⟨(R u93 Z1486 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2467 108),Z7583,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3672⟩,⟨⟨Z926,Z5195,Z926,Z926⟩,⟨Z1760,(R (R Z6779 u16 16) u80 80),Z1760,Z1760⟩,Z2670,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4123,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,Z5226,Z986,Z986⟩,⟨(R u108 Z1846 108),(R Z6817 u64 64),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2759⟩,⟨⟨(R u65 Z232 65),Z4376,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1175 88),Z5419,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z2116 109),(R (R Z7169 u55 55) u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z492,Z4942,Z492,Z492⟩,⟨Z1400,Z5619,Z1400,Z1400⟩,⟨(R u109 Z2313 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3493⟩,⟨⟨(R u108 Z611 108),Z5088,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1531 93),(R (R (R Z6320 u16 16) u40 40) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),Z7724,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4168,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,Z5256,Z1019,Z1019⟩,⟨Z1867,Z6869,Z1867,Z1867⟩,(R (R u56 (R (R Z2861 u40 40) u55 55) 56) u64 64)⟩,⟨⟨Z291,Z4555,Z291,Z291⟩,⟨(R u93 Z1287 93),Z5447,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2174 108),(R Z7249 u40 40),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩,⟨⟨Z511,Z4970,Z511,Z511⟩,⟨(R u60 Z1422 60),Z5678,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2333 45),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3540⟩,⟨⟨(R Z719 u80 80),Z5113,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1590 93),(R Z6386 u55 55),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),(R Z7795 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4231,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1050 29),Z5314,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1951,Z6948,Z1951,Z1951⟩,Z2978⟩,⟨⟨(R Z347 u72 72),Z4656,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1335,Z5501,Z1335,Z1335⟩,⟨(R Z2215 u47 47),(R (R Z7304 u16 16) u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3335⟩,⟨⟨Z545,Z5014,Z545,Z545⟩,⟨(R Z1463 u124 124),Z5809,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2365 109),Z7490,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5158,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6726,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2613 113),Z3866⟩⟩,⟨⟨⟨Z176,Z4308,Z176,Z176⟩,⟨(R u88 Z1122 88),Z5357,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1975,(R (R Z7073 u16 16) u80 80),Z1975,Z1975⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u65 Z446 65),Z4916,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,Z5554,Z1358,Z1358⟩,⟨(R u108 Z2275 108),(R (R Z7412 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3434⟩,⟨⟨Z564,Z5061,Z564,Z564⟩,⟨(R u93 Z1491 93),(R Z6098 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2478 108),(R Z7609 u40 40),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3682⟩,⟨⟨Z932,Z5201,Z932,Z932⟩,⟨(R u39 Z1770 39),(R (R Z6784 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R Z2678 u124 124),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4083,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z959,Z5209,Z959,Z959⟩,⟨Z1815,(R (R Z6790 u16 16) u80 80),Z1815,Z1815⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z188 u72 72),Z4324,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1134 88),Z5380,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55),(R (R Z7080 u16 16) u80 80),(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55)⟩,(R u60 Z3054 60)⟩,⟨⟨Z466,Z4924,Z466,Z466⟩,⟨Z1370,Z5572,Z1370,Z1370⟩,⟨(R u108 Z2286 108),(R (R Z7421 u16 16) u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3455⟩,⟨⟨Z579,Z5068,Z579,Z579⟩,⟨Z1500,(R (R Z6234 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u113 Z2508 113),(R (R Z7629 u55 55) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4130,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z993,Z5235,Z993,Z993⟩,⟨(R u108 Z1853 108),Z6837,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2780⟩,⟨⟨(R u8 Z250 8),Z4424,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u88 Z1181 88),Z5426,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2154,(R (R Z7192 u16 16) u80 80),Z2154,Z2154⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z499,Z4952,Z499,Z499⟩,⟨Z1406,Z5636,Z1406,Z1406⟩,⟨(R u109 Z2318 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3503⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5095,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1536 93),(R (R (R Z6333 u16 16) u55 55) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2526 49),(R Z7745 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3756⟩⟩,⟨⟨⟨Z88,Z4190,Z88,Z88⟩,⟨(R u88 Z1027 88),Z5275,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u109 Z1906 109),Z6911,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z296 u72 72),Z4571,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1309,Z5467,Z1309,Z1309⟩,⟨Z2180,(R (R Z7289 u55 55) u64 64),Z2180,Z2180⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z521,Z4981,Z521,Z521⟩,⟨(R u60 Z1433 60),Z5700,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2338 45),(R (R Z7477 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3570⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5122,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z6446 u64 64),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2577 49),(R (R Z7816 u40 40) u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4254,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),Z5325,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1960,(R Z6988 u55 55),Z1960,Z1960⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z352 u103 103),Z4703,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1343,Z5522,Z1343,Z1343⟩,⟨(R u108 Z2221 108),(R Z7354 u40 40),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3357⟩,⟨⟨Z551,Z5027,Z551,Z551⟩,⟨(R u29 Z1473 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2435,Z7519,Z2435,Z2435⟩,Z3644⟩,⟨⟨Z883,Z5173,Z883,Z883⟩,⟨Z1736,Z6761,Z1736,Z1736⟩,Z2628,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4099,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,Z5215,Z979,Z979⟩,⟨Z1822,Z6795,Z1822,Z1822⟩,(R u56 Z2736 56)⟩,⟨⟨(R Z192 u72 72),Z4347,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1146,Z5397,Z1146,Z1146⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z7125,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z475,Z4930,Z475,Z475⟩,⟨Z1383,Z5593,Z1383,Z1383⟩,⟨(R (R u108 Z2293 108) u124 124),(R (R (R Z7436 u16 16) u40 40) u80 80),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3462⟩,⟨⟨Z593,Z5076,Z593,Z593⟩,⟨(R u29 Z1508 29),(R (R Z6305 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2512 113),(R Z7706 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4143,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1003,Z5241,Z1003,Z1003⟩,⟨(R u108 Z1858 108),(R Z6848 u40 40),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R Z2784 u120 120)⟩,⟨⟨(R u8 Z262 8),Z4449,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u96 (R u88 Z1232 88) 96),Z5434,(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,⟨(R Z2159 u44 44),(R (R (R Z7198 u16 16) u55 55) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3198⟩,⟨⟨Z504,Z4957,Z504,Z504⟩,⟨Z1410,Z5663,Z1410,Z1410⟩,⟨(R u109 Z2325 109),(R (R Z7458 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3512⟩,⟨⟨Z671,Z5102,Z671,Z671⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6342 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2531 49),(R (R Z7772 u40 40) u55 55),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4200,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1032 88),Z5283,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1934,(R (R (R Z6938 u16 16) u40 40) u80 80),Z1934,Z1934⟩,(R u113 Z2934 113)⟩,⟨⟨(R u8 Z302 8),Z4596,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1323,Z5475,Z1323,Z1323⟩,⟨Z2203,(R (R Z7296 u16 16) u80 80),Z2203,Z2203⟩,Z3320⟩,⟨⟨Z536,Z4989,Z536,Z536⟩,⟨(R u96 Z1444 96),Z5777,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u109 Z2358 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3589⟩,⟨⟨Z767,Z5132,Z767,Z767⟩,⟨Z1659,(R Z6538 u40 40),Z1659,Z1659⟩,⟨(R u49 Z2590 49),(R Z7841 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4268,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1102,Z5342,Z1102,Z1102⟩,⟨Z1966,(R Z7030 u64 64),Z1966,Z1966⟩,(R Z2998 u124 124)⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z4906,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1349,Z5530,Z1349,Z1349⟩,⟨(R u108 Z2225 108),(R (R Z7398 u16 16) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3394⟩,⟨⟨Z557,Z5042,Z557,Z557⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5998 u40 40),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R Z7565 u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,Z3656⟩,⟨⟨Z908,Z5185,Z908,Z908⟩,⟨Z1756,Z6776,Z1756,Z1756⟩,(R u60 (R u56 Z2646 56) 60),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4104,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z983,Z5222,Z983,Z983⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6810 u40 40),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,(R u56 Z2749 56)⟩,⟨⟨(R u65 Z221 65),Z4372,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1171 u24 24) u55 55),Z5406,(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,⟨(R u45 Z2090 45),(R (R Z7151 u40 40) u64 64),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z488,Z4937,Z488,Z488⟩,⟨Z1389,Z5612,Z1389,Z1389⟩,⟨(R u45 Z2301 45),(R (R Z7441 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3467⟩,⟨⟨(R u108 Z601 108),Z5082,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R (R Z6314 u16 16) u80 80),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2516 113),(R Z7719 u55 55),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4156,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1015 u24 24),Z5251,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u108 Z1862 108),(R Z6860 u40 40),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨Z282,Z4491,Z282,Z282⟩,⟨(R u29 Z1255 29),Z5441,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2165 108),(R Z7240 u40 40),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3208⟩,⟨⟨Z508,Z4964,Z508,Z508⟩,⟨Z1416,Z5670,Z1416,Z1416⟩,⟨(R u45 Z2330 45),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3534⟩,⟨⟨(R Z695 u16 16),Z5108,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6350,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2551 113),(R Z7786 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4215,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1039,Z5298,Z1039,Z1039⟩,⟨(R Z1947 u40 40),(R (R Z6943 u16 16) u80 80),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u39 Z320 39),Z4615,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1330,Z5492,Z1330,Z1330⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z7301 u16 16) u80 80),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,Z3328⟩,⟨⟨Z542,Z4996,Z542,Z542⟩,⟨(R u96 Z1451 96),Z5800,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u109 Z2362 109),(R (R Z7486 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3613⟩,⟨⟨(R Z774 u80 80),Z5151,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6626 u40 40) u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),(R Z7852 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3861⟩⟩,⟨⟨⟨Z161,Z4296,Z161,Z161⟩,⟨(R Z1118 u24 24),Z5347,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1972,Z7062,Z1972,Z1972⟩,(R u60 Z3009 60)⟩,⟨⟨(R u65 Z434 65),Z4912,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,Z5549,Z1355,Z1355⟩,⟨(R u108 Z2270 108),(R (R (R Z7407 u16 16) u55 55) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3427⟩,⟨⟨Z561,Z5058,Z561,Z561⟩,⟨(R u93 Z1487 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2469,(R Z7589 u40 40),Z2469,Z2469⟩,Z3674⟩,⟨⟨Z927,Z5196,Z927,Z927⟩,⟨Z1761,(R (R Z6780 u16 16) u80 80),Z1761,Z1761⟩,(R (R Z2675 u120 120) u124 124),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4124,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z988,Z5228,Z988,Z988⟩,⟨Z1848,(R Z6831 u40 40),Z1848,Z1848⟩,Z2768⟩,⟨⟨(R u65 Z233 65),Z4401,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1177 88),Z5421,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 Z2121 109),Z7170,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3158⟩,⟨⟨Z495,Z4943,Z495,Z495⟩,⟨Z1401,Z5620,Z1401,Z1401⟩,⟨(R u109 Z2314 109),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3495⟩,⟨⟨(R Z612 u80 80),Z5089,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2521 113),(R (R Z7729 u55 55) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4172,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1020 88),Z5268,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1871,(R Z6873 u64 64),Z1871,Z1871⟩,(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64)⟩,⟨⟨Z292,Z4556,Z292,Z292⟩,⟨(R u93 Z1292 93),Z5448,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2175 108),(R Z7266 u40 40),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z512,Z4972,Z512,Z512⟩,⟨(R u60 Z1423 60),Z5688,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2334 45),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3542⟩,⟨⟨(R Z720 u80 80),Z5117,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1591 93),(R Z6398 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2555 113),(R Z7806 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4234,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1057 29),Z5315,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1953,(R Z6955 u55 55),Z1953,Z1953⟩,Z2979⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4667,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1336,Z5514,Z1336,Z1336⟩,⟨(R u108 Z2217 108),(R (R Z7305 u16 16) u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3337⟩,⟨⟨Z546,Z5015,Z546,Z546⟩,⟨(R u29 Z1468 29),Z5841,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2409 109),Z7495,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3637⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5159,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6732,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2614 113),Z3868⟩⟩,⟨⟨⟨Z177,Z4313,Z177,Z177⟩,⟨(R u88 Z1124 88),Z5358,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1976,(R (R (R Z7074 u16 16) u40 40) u80 80),Z1976,Z1976⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u65 Z447 65),Z4919,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1359,Z5557,Z1359,Z1359⟩,⟨(R u108 Z2277 108),(R (R Z7414 u16 16) u80 80),(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3439⟩,⟨⟨Z565,Z5063,Z565,Z565⟩,⟨(R u93 Z1493 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2485 u80 80),(R Z7610 u40 40),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3683⟩,⟨⟨Z933,Z5202,Z933,Z933⟩,⟨Z1789,(R (R (R Z6785 u16 16) u40 40) u80 80),Z1789,Z1789⟩,(R (R Z2679 u120 120) u124 124),Z3946⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27104 ok27104)
