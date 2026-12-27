import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s32736 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 10551960982613777399830) (lf 5829873768000938803216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 9371900847131911159852) (lf 12953575607) (lf 12953575607)) (node (lf 15638257863) (lf 1153012774138593302) (lf 15638257863) (lf 15638257863))) (node (node (lf 79791760533807327459983364) (lf 711652308504789016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611234443) (lf 1144046256412147728) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 9371846814931498893376) (lf 44535120437257) (lf 44535120437257)) (node (lf 140753663541480) (lf 1153022670682914852) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 6420178585566483398790) (lf 783713201077731358) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308936883) (lf 9371954879332323426328) (lf 16308936883) (lf 16308936883)) (node (lf 9002984002601856041108) (lf 16846340214) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1153055660596461752)) (node (node (lf 10256632912558071889926) (lf 1008905279020490804) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4362543129) (lf 9371720695450234617886) (lf 4362543129) (lf 4362543129)) (node (lf 12986944728738600517712) (lf 828737103596027912) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195187))) (node (node (node (lf 1335431) (lf 3309943) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 7379409277394614468624) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 7379562416274619760686) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175145161) (lf 127554489745446) (lf 16175145161) (lf 16175145161))) (node (node (lf 11476787339) (lf 1008895936929988632) (lf 11476787339) (lf 11476787339)) (node (lf 103915460010125) (lf 7084261376612771282968) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595131529) (lf 10402988040) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443662517) (lf 8560262118987189125158) (lf 16443662517) (lf 16443662517))) (node (node (lf 9731948684) (lf 131951998820382) (lf 9731948684) (lf 9731948684)) (node (lf 101716973740197) (lf 7379472334386467536924) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972287513) (lf 1130522264866586662) (lf 48933972287513) (lf 48933972287513)) (lf 1148555360443678910)) (node (node (lf 6715326495144419672198) (lf 1144014369366499382) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 417835) (lf 7379517371482252951582) (lf 417835) (lf 417835)) (node (lf 876611) (lf 1153040260990173192) (lf 876611) (lf 876611)) (lf 3473729))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360903) (lf 7084333429808762830864) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295834821) (lf 1080963978207084596) (lf 14295834821) (lf 14295834821)) (node (lf 16175177901) (lf 17181474884) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731940485) (lf 783712101566103580) (lf 9731940485) (lf 9731940485)) (node (lf 25841409253391) (lf 6715398552731947221016) (lf 25841409253391) (lf 25841409253391)) (node (lf 1949894) (lf 10403020812) (lf 1949894) (lf 1949894)) (node (lf 17114783975) (lf 8560262135479863541828) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004465157) (lf 1008900880973979692) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424767508531) (lf 8264952078723155656732) (lf 65424767508531) (lf 65424767508531)) (node (lf 15101272265) (lf 1130522267014070342) (lf 15101272265) (lf 15101272265)) (lf 3318163)) (node (node (lf 119307280507029) (lf 131954817695811) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056363) (lf 1144046257351671838) (lf 2056363) (lf 2056363)) (node (lf 1990851) (lf 7969822180245194080270) (lf 1990851) (lf 1990851)) (lf 3162443))) (node (node (node (lf 4765048839) (lf 864770297789153296) (lf 4765048839) (lf 4765048839)) (node (lf 7046897703) (lf 1080963975791165456) (lf 7046897703) (lf 7046897703)) (node (lf 13490512007) (lf 7379562420672666271798) (lf 13490512007) (lf 13490512007)) (node (lf 17114718443) (lf 135255500439656) (lf 17114718443) (lf 17114718443))) (node (node (lf 87420906365067) (lf 954852741669879836) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362461229) (lf 8264961083723387158552) (lf 4362461229) (lf 4362461229)) (node (lf 48933972254741) (lf 13153894427) (lf 48933972254741) (lf 48933972254741)) (lf 16577798361)) (node (node (lf 99516339626117) (lf 1008901980485607470) (lf 99516339626117) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 1080973872201269276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 101164197019656) (lf 6510321693) (lf 6510321693)) (lf 3277079)) (node (node (lf 1302683) (lf 131956429316192) (lf 1302683) (lf 1302683)) (node (lf 12953559197) (lf 7379517379178834346028) (lf 12953559197) (lf 12953559197)) (node (lf 15906676901) (lf 1153011674492731412) (lf 15906676901) (lf 15906676901)) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3244399) (lf 155659) (lf 155659)) (node (lf 855771350710796430) (lf 6715317483540607893520) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292335) (lf 7084360467899201519662) (lf 12819292335) (lf 12819292335)) (node (lf 16040911015) (lf 101166076067876) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187370117) (lf 783715955561054232) (lf 110511187370117) (lf 110511187370117)) (node (lf 8633859947400709554314) (lf 6641530511643681980440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 1080987068756918336) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577880275) (lf 1153040262869221412) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361898509) (lf 819744752982736926) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929043885775664726162) (lf 6641539521041959993372) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564253847) (lf 1130494776941264932) (lf 14564253847) (lf 14564253847)) (lf 208914994790460)) (node (node (lf 87421443301511) (lf 1144013272338382900) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288719513) (lf 7379481342685233922078) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585320401323098192) (lf 7969876220142187741192) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3522869))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 9371657637358869921808) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 9371810776238875213870) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 108863999754296) (lf 7315742763) (lf 7315742763))) (node (node (lf 24740957888523) (lf 131952335323160) (lf 24740957888523) (lf 24740957888523)) (node (lf 1062952877763674276) (lf 1080950782188306456) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262138234951729288) (lf 747682759421771784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443416757) (lf 1153055656166457382) (lf 16443416757) (lf 16443416757))) (node (node (lf 3422740499) (lf 1144001175226966046) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025317) (lf 9371720694350722990108) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368585) (lf 140748629696550) (lf 14564368585) (lf 14564368585)) (lf 141304358904001)) (node (node (lf 48929945346069) (lf 954868679756505152) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548467) (lf 7379562407478526738462) (lf 1548467) (lf 1548467)) (node (lf 1892581) (lf 9395896332) (lf 1892581) (lf 1892581)) (lf 3178821))) (node (node (node (lf 11074117765) (lf 702640711203520528) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531652258) (lf 1080959577744588816) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15369674949) (lf 1080969475765305396) (lf 15369674949) (lf 15369674949)) (node (lf 69826438324271) (lf 135253218738246) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95118293049477) (lf 810733699330375708) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384971431) (lf 8264925054926368129048) (lf 131403384971431) (lf 131403384971431)) (node (lf 15973531790) (lf 10403037198) (lf 15973531790) (lf 15973531790)) (node (lf 16577781943) (lf 1044943972181082182) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657363) (lf 1144008871808360492) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633159703) (lf 7379517370382741323804) (lf 65424633159703) (lf 65424633159703)) (node (lf 761883) (lf 138003205521488) (lf 761883) (lf 761883)) (lf 3211529)) (node (node (lf 119307280490633) (lf 1008922875703066708) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575925) (lf 7822203208151649861676) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 91269397528596) (lf 7852597349) (lf 7852597349)) (lf 3391829))) (node (node (node (lf 13355786375) (lf 1008895936393117712) (lf 13355786375) (lf 13355786375)) (node (lf 860197) (lf 8265006115321614434320) (lf 860197) (lf 860197)) (node (lf 44535120453701) (lf 9371810780636921724982) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773452463) (lf 135255903092846) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96216999387271) (lf 1008892084880957468) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362461201) (lf 7822284261949826400280) (lf 4362461201) (lf 4362461201)) (node (lf 102762089264516544363790356) (lf 13288824902) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17248985273)) (node (node (lf 6641530511650192507012) (lf 131953072824366) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651826838) (lf 9371900838335818137628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 134149546344456) (lf 15101305045) (lf 15101305045)) (lf 3375389)) (node (node (lf 10478164998020038606868) (lf 5756068777307456864272) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864795044384964764) (lf 9371765739143089799212) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 9003074085041038983332) (lf 9002839851673342902292) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855771350710796430) (lf 8264843985735028801552) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325167) (lf 1080962878292787246) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266164902) (lf 127554355527716) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900799099506311300) (lf 819738698689306648) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315234859) (lf 7822122132363240767512) (lf 7315234859) (lf 7315234859)) (node (lf 99135164195684672269221896) (lf 1080980472223924296) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2007157) (lf 1153056755543883812) (lf 2007157) (lf 2007157))) (node (node (lf 1140957193) (lf 900806791724818462) (lf 1140957193) (lf 1140957193)) (node (lf 64324987412501) (lf 7822131141761518780444) (lf 64324987412501) (lf 64324987412501)) (node (lf 135254427451590) (lf 1044925283906158628) (lf 135254427451590) (lf 135254427451590)) (lf 1720444884563640414)) (node (node (lf 10268893319) (lf 864791188510081078) (lf 10268893319) (lf 10268893319)) (node (lf 12953526453) (lf 9371729702649489375262) (lf 12953526453) (lf 12953526453)) (node (lf 140752589652184) (lf 7969885227341442498568) (lf 140752589652184) (lf 140752589652184)) (lf 3359035))) (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (node (lf 810742502000967812) (lf 7084324422609508073488) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1614019) (lf 9371846805035894243374) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 135252279214136) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720907) (lf 1143997876692082712) (lf 86321394720907) (lf 86321394720907)) (node (lf 1062952877763625100) (lf 6715389545532692463640) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14832672909) (lf 1130511267736879112) (lf 14832672909) (lf 14832672909)) (node (lf 69826975260727) (lf 140749837041720) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14161207443) (lf 810742501865848876) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 7379481341585722294300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272217) (lf 140754334187576) (lf 15101272217) (lf 15101272217)) (lf 17248821441)) (node (node (lf 48929945329673) (lf 131954281570368) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564851) (lf 9371810767442782191646) (lf 1564851) (lf 1564851)) (node (lf 1876131) (lf 828739302619283468) (lf 1876131) (lf 1876131)) (lf 3293509))) (node (node (node (lf 13221798021) (lf 774698303698001936) (lf 13221798021) (lf 13221798021)) (node (lf 319525) (lf 7822230214356251344912) (lf 319525) (lf 319525)) (node (lf 1630279) (lf 1080973873811882036) (lf 1630279) (lf 1630279)) (node (lf 16175194347) (lf 16375513168) (lf 16175194347) (lf 16175194347))) (node (node (lf 6346382602072256233604) (lf 878301993364799516) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 7379508360984463310872) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 738675561106538518) (lf 16309199059) (lf 16309199059)) (node (lf 140204310323383) (lf 1044953867785797712) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 117108525670547) (lf 819750800632234030) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091751) (lf 9371765730346996776988) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056413) (lf 140754334580840) (lf 2056413) (lf 2056413)) (lf 3244301)) (node (node (lf 972878684850667668) (lf 131955623747668) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094074925) (lf 6715425585324827770924) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 9932767252) (lf 7852564549) (lf 7852564549)) (lf 3211609))) (node (node (node (lf 11208417415) (lf 131952335257616) (lf 11208417415) (lf 11208417415)) (node (lf 466953) (lf 8265042144118633463824) (lf 466953) (lf 466953)) (node (lf 48933703852103) (lf 1080980471015964726) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192107241) (lf 17181884534) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745239183) (lf 131954482839580) (lf 11745239183) (lf 11745239183)) (node (lf 532497) (lf 7822320290746845429784) (lf 532497) (lf 532497)) (node (lf 117112149942421) (lf 2056272) (lf 117112149942421) (lf 117112149942421)) (lf 17248886969)) (node (node (lf 7822230220957683957892) (lf 819754099167117364) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825655861) (lf 6420241643651337650206) (lf 3825655861) (lf 3825655861)) (node (lf 14832803997) (lf 7969732104954111623176) (lf 14832803997) (lf 14832803997)) (lf 3522845)) (node (node (lf 846763051944411276) (lf 6641512492847125954576) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592287) (lf 1080969475228434476) (lf 4362592287) (lf 4362592287)) (node (lf 7047274567) (lf 107762206408726) (lf 7047274567) (lf 7047274567)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3211639) (lf 1335429) (lf 1335429)) (node (lf 352291) (lf 6420178585559972954128) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 7822239238048180518958) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 132506789404873) (lf 17181212708) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1138699) (lf 864774695835664408) (lf 1138699) (lf 1138699)) (node (lf 7315234853) (lf 6346391613663047041048) (lf 7315234853) (lf 7315234853)) (node (lf 119310502125705) (lf 1080987070099095636) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852564533) (lf 1153022670817132582) (lf 7852564533) (lf 7852564533))) (node (node (lf 79724190736521) (lf 954852741804097566) (lf 79724190736521) (lf 79724190736521)) (node (lf 93089501971846011145191444) (lf 6420241642551826022428) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135254024700054) (lf 140754334023716) (lf 135254024700054) (lf 135254024700054)) (lf 1153061709118619886)) (node (node (lf 100615985488007) (lf 1008906383028650038) (lf 100615985488007) (lf 100615985488007)) (node (lf 516157) (lf 8264952079822667284510) (lf 516157) (lf 516157)) (node (lf 942181) (lf 972852292208951304) (lf 942181) (lf 942181)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 1080958478232944656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565910847266882) (lf 1080987067548958766) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 132507057873069) (lf 118760409858116) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10537246859) (lf 878288799225069596) (lf 10537246859) (lf 10537246859)) (node (lf 7449468971) (lf 8264916047727113371672) (lf 7449468971) (lf 7449468971)) (node (lf 15839297676) (lf 1044920334828765192) (lf 15839297676) (lf 15839297676)) (node (lf 1684411689229664310) (lf 1153055657374416952) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 46731190509587) (lf 878307491996762156) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857884217955877012) (lf 9371729701549977747484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272277) (lf 1130522266879852612) (lf 15101272277) (lf 15101272277)) (lf 3227907)) (node (node (lf 10330573011789929414664) (lf 1144021520621748288) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1466539) (lf 9371846796239801221150) (lf 1466539) (lf 1466539)) (node (lf 1892515) (lf 9530114062) (lf 1892515) (lf 1892515)) (lf 3260743))) (node (node (node (lf 1543626759) (lf 810727102260609040) (lf 1543626759) (lf 1543626759)) (node (lf 466983) (lf 7084369458605781860368) (lf 466983) (lf 466983)) (node (lf 1468229558381068294) (lf 9371900851529957670964) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 132507192058031) (lf 130856380121176) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 25840603766799) (lf 900809546141335580) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071952929991475342) (lf 9371756720948718764056) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309182611) (lf 16845668388) (lf 16309182611) (lf 16309182611)) (lf 16577896633)) (node (node (lf 117108525703317) (lf 878307492130979886) (lf 117108525703317) (lf 117108525703317)) (node (lf 100617327796375) (lf 1080969474154692636) (lf 100617327796375) (lf 100617327796375)) (node (lf 137453719142554) (lf 82472499068936) (lf 137453719142554) (lf 137453719142554)) (lf 3277077)) (node (node (lf 1269787) (lf 1144030862041055299) (lf 1269787) (lf 1269787)) (node (lf 499757) (lf 8264952087519248678956) (lf 499757) (lf 499757)) (node (lf 15638241477) (lf 135249863294996) (lf 15638241477) (lf 15638241477)) (lf 3391835))) (node (node (node (lf 1677860873) (lf 1144021517400522768) (lf 1677860873) (lf 1677860873)) (node (lf 1400875) (lf 1080980468465827856) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 1144046258962284598) (lf 48933166964745) (lf 48933166964745)) (node (lf 1153054011731837160) (lf 8781397866791225835556) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 96217938911367) (lf 774708756708950046) (lf 96217938911367) (lf 96217938911367)) (node (lf 7717969971) (lf 8265096191712208519192) (lf 7717969971) (lf 7717969971)) (node (lf 121510330671253) (lf 16846225512) (lf 121510330671253) (lf 121510330671253)) (lf 1153056760913526968)) (node (node (lf 30238650343447) (lf 900818886352986164) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655833) (lf 7379472335485979164702) (lf 3825655833) (lf 3825655833)) (node (lf 8523603999) (lf 8560036922513145774088) (lf 8523603999) (lf 8523603999)) (lf 3490079)) (node (node (lf 8117414155484147122316) (lf 7822104113566684741648) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341879) (lf 1080973873275011116) (lf 8523341879) (lf 8523341879)) (node (lf 7986798631) (lf 127553416003606) (lf 7986798631) (lf 7986798631)) (lf 3342691))))) (node (node (node (node (node (lf 548869) (lf 3244397) (lf 548869) (lf 548869)) (node (lf 10551960982613777399822) (lf 6346382602065745772560) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 1080987067414741036) (lf 12953575599) (lf 12953575599)) (node (lf 15638257831) (lf 828744800177422358) (lf 15638257831) (lf 15638257831))) (node (node (lf 84122371432583) (lf 774708756306296856) (lf 84122371432583) (lf 84122371432583)) (node (lf 15772000427) (lf 5829873772398985314328) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 8265096213702441074752) (lf 57730333745221) (lf 57730333745221)) (node (lf 140753663525096) (lf 9002902910864219226148) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1187857) (lf 878297595452440606) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 1144046256949018648) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834291348) (lf 2097307) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2089211)) (node (node (lf 87421443301523) (lf 1008913530995081268) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288719541) (lf 6641611579735509680158) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585320401457348696) (lf 7969822176946659196936) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3277107))) (node (node (node (lf 1597575) (lf 3342711) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 7822131135164449013776) (lf 1466531) (lf 1466531)) (node (lf 140750441922748) (lf 7822284274044454305838) (lf 140750441922748) (lf 140750441922748)) (node (lf 1080992019110461640) (lf 129753513033766) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 765696608578928779) (lf 1008889885857701912) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 130304812884133) (lf 7379409281792660979736) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906121) (lf 16845438984) (lf 128107668906121) (lf 128107668906121)) (node (lf 134706483601589) (lf 1153040263003439142) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9731948680) (lf 131952335372318) (lf 9731948680) (lf 9731948680)) (node (lf 99517816152213) (lf 7822194192156302082076) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287234073) (lf 1044926383417786406) (lf 53332287234073) (lf 53332287234073)) (lf 17249067249)) (node (node (lf 1253401) (lf 900825489529700416) (lf 1253401) (lf 1253401)) (node (lf 417819) (lf 7822239229252087496734) (lf 417819) (lf 417819)) (node (lf 942147) (lf 1153049057083326472) (lf 942147) (lf 942147)) (lf 3506497))) (node (node (node (lf 11074084997) (lf 100066497421366) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 7379481334988652527632) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369576645) (lf 7379562419573154644020) (lf 15369576645) (lf 15369576645)) (node (lf 15906676909) (lf 13288210502) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293082253) (lf 878297595318222876) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026049810471) (lf 7084333434206809341976) (lf 61026049810471) (lf 61026049810471)) (node (lf 1622158) (lf 738675560435449868) (lf 1622158) (lf 1622158)) (node (lf 2089207) (lf 1153040265016705092) (lf 2089207) (lf 2089207))) (node (node (lf 46731190509573) (lf 1008913530458210348) (lf 46731190509573) (lf 46731190509573)) (node (lf 65424767508519) (lf 1080962877084827676) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272217) (lf 1044943975603830854) (lf 15101272217) (lf 15101272217)) (lf 3416479)) (node (node (lf 101715094462601) (lf 131954818703432) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056347) (lf 6641611587432091074604) (lf 2056347) (lf 2056347)) (node (lf 1990819) (lf 82473304375316) (lf 1990819) (lf 1990819)) (lf 3178833))) (node (node (node (lf 9597689991) (lf 900809545336029200) (lf 9597689991) (lf 9597689991)) (node (lf 7046750217) (lf 9371765723749927010320) (lf 7046750217) (lf 7046750217)) (node (lf 1892551) (lf 7822284278442500816950) (lf 1892551) (lf 1892551)) (node (lf 140203773485231) (lf 17181769832) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 96216999387275) (lf 954848888547205148) (lf 96216999387275) (lf 96216999387275)) (node (lf 3154485265) (lf 1080963976328036376) (lf 3154485265) (lf 3154485265)) (node (lf 64327403610133) (lf 13154607172) (lf 64327403610133) (lf 64327403610133)) (lf 16577798329)) (node (node (lf 117108525670533) (lf 1008913530592428078) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 9371846795140289593372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761941) (lf 9127460872) (lf 761941) (lf 761941)) (lf 3326231)) (node (node (lf 1269907) (lf 1144037459110920259) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 7822239236948668891180) (lf 12685058221) (lf 12685058221)) (node (lf 16443547845) (lf 6789149498030877360148) (lf 16443547845) (lf 16443547845)) (lf 3375457)))) (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 87421510402190) (lf 7084252365015470014480) (lf 87421510402190) (lf 87421510402190)) (node (lf 12819292319) (lf 7379508373079091216430) (lf 12819292319) (lf 12819292319)) (node (lf 16577781959) (lf 108862657576996) (lf 16577781959) (lf 16577781959))) (node (node (lf 110511187435657) (lf 783709902542848024) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 6715317487938654404632) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 9371954901322555981888) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577880243) (lf 9003056033251550101540) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973577) (lf 819741998096760862) (lf 1140973577) (lf 1140973577)) (node (lf 1482805) (lf 6715326497336932417564) (lf 1482805) (lf 1482805)) (node (lf 16577618119) (lf 828752501791981604) (lf 16577618119) (lf 16577618119)) (lf 208914994659388)) (node (node (lf 100615985504407) (lf 1144013269854871604) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526455) (lf 7822203200455068467230) (lf 12953526455) (lf 12953526455)) (node (lf 141302345474265) (lf 8560172030501967134728) (lf 141302345474265) (lf 141302345474265)) (lf 3359031))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 6420241635954756255760) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 7822320302841473335342) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 12348686392) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559941) (lf 131951596429336) (lf 15944059559941) (lf 15944059559941)) (node (lf 1062944631225090188) (lf 9371657641756916432920) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044953874296258696) (lf 1130494775062216712) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 134705544077493) (lf 9002893914660080746552) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10134659219) (lf 1144021518340046878) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 6641611578635998052380) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777877) (lf 138001057972280) (lf 1777877) (lf 1777877)) (lf 141304358772929)) (node (node (lf 31337759301641) (lf 1008911880586788928) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548459) (lf 7822284265248361283614) (lf 1548459) (lf 1548459)) (node (lf 1925349) (lf 135249326424076) (lf 1925349) (lf 1925349)) (lf 3195205))) (node (node (node (lf 13221601413) (lf 878287698908119056) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583015338118) (lf 9371729694952907980816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295801989) (lf 9371810779537410097204) (lf 14295801989) (lf 14295801989)) (node (lf 69826438291503) (lf 17181491270) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10537246853) (lf 878300893853155356) (lf 10537246853) (lf 10537246853)) (node (lf 131403384971407) (lf 1080959578281459736) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750363153) (lf 1044920335231418382) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023607) (lf 140750776565830) (lf 2023607) (lf 2023607))) (node (node (lf 99516071190675) (lf 1144021519279570988) (lf 99516071190675) (lf 99516071190675)) (node (lf 93694038668630720082395158) (lf 7822239228152575868956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778323) (lf 138004279394384) (lf 778323) (lf 778323)) (lf 3326217)) (node (node (lf 119309428007049) (lf 1008922871206674499) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575917) (lf 8264925065921484406828) (lf 4362575917) (lf 4362575917)) (node (lf 7047258181) (lf 101165002326036) (lf 7047258181) (lf 7047258181)) (lf 3424597))) (node (node (node (lf 10134610055) (lf 1008885487811190800) (lf 10134610055) (lf 10134610055)) (node (lf 3825508361) (lf 1080969473349386256) (lf 3825508361) (lf 3825508361)) (node (lf 48933166964805) (lf 7822320307239519846454) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911023) (lf 17181818990) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 1008913529384468508) (lf 9731956871) (lf 9731956871)) (node (lf 532525) (lf 8265006119719660945432) (lf 532525) (lf 532525)) (node (lf 102762974726248130400632852) (lf 16845946950) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443580633)) (node (node (lf 7822122132367603810436) (lf 1144009973803499566) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653868811560468630) (lf 1080987066340999196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843421) (lf 135249057988616) (lf 1843421) (lf 1843421)) (lf 3391773)) (node (node (lf 10478164998020038606860) (lf 5829855753602429288464) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564735) (lf 7379562415175108132908) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 9003056024455457079316) (lf 1892455) (lf 1892455)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 1080949682139791376) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 9371756733043346669614) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 129753378816036) (lf 1908841) (lf 1908841))) (node (node (lf 900803497552822404) (lf 819744752580083736) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926403964965) (lf 8264843990133075312664) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125765) (lf 9371900862525073948744) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852679253) (lf 7969822193439333613606) (lf 7852679253) (lf 7852679253))) (node (node (lf 44531361882121) (lf 900806791725080606) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638464533) (lf 8264852999531353325596) (lf 31339638464533) (lf 31339638464533)) (node (lf 118761350283414) (lf 1130531060825522212) (lf 118761350283414) (lf 118761350283414)) (lf 1720444884563509310)) (node (node (lf 12282175639) (lf 900819985864613942) (lf 12282175639) (lf 12282175639)) (node (lf 12416622745) (lf 7084360459103108497438) (lf 12416622745) (lf 12416622745)) (node (lf 17181712604) (lf 8560181037701221892104) (lf 17181712604) (lf 17181712604)) (lf 3391803))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682631049378) (lf 7379472327789397770256) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 8265096203806836424750) (lf 1630403) (lf 1630403)) (node (lf 7315742765) (lf 17181376568) (lf 7315742765) (lf 7315742765))) (node (node (lf 95117487743115) (lf 711654505380560924) (lf 95117487743115) (lf 95117487743115)) (node (lf 1433647) (lf 7084324427007554584600) (lf 1433647) (lf 1433647)) (node (lf 15906414733) (lf 1130512367248523272) (lf 15906414733) (lf 15906414733)) (node (lf 69826975162423) (lf 9002983986652628320312) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 7748434236364146507923) (lf 819749701120606252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 7822203199355556839452) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777865) (lf 1130512371275055172) (lf 1777865) (lf 1777865)) (lf 1157564758318907584)) (node (node (lf 48932092846101) (lf 131954280783936) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564843) (lf 7822320294045380313118) (lf 1564843) (lf 1564843)) (node (lf 1925351) (lf 7969822179145682452492) (lf 1925351) (lf 1925351)) (lf 3162439))) (node (node (node (lf 1105927) (lf 774708755769425936) (lf 1105927) (lf 1105927)) (node (lf 3825524773) (lf 8264952072126085890064) (lf 3825524773) (lf 3825524773)) (node (lf 1468229558448218178) (lf 9371846808334429126708) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 132507192090799) (lf 16509747280) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1171471) (lf 864780749122306076) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 7822230218754297856024) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 747682760361295894) (lf 14295916691) (lf 14295916691)) (node (lf 17114783927) (lf 140751984590928) (lf 17114783927) (lf 17114783927))) (node (node (lf 117110136283283) (lf 864786790262095907) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 7379562406379015110684) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810587) (lf 76974940848136) (lf 1810587) (lf 1810587)) (lf 3162383)) (node (node (lf 7969822186296669536392) (lf 131955623100483) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4094074909) (lf 7084360466799689891884) (lf 4094074909) (lf 4094074909)) (node (lf 6778560549) (lf 118757188632596) (lf 6778560549) (lf 6778560549)) (lf 3277145))) (node (node (node (lf 13355901063) (lf 131951059558416) (lf 13355901063) (lf 13355901063)) (node (lf 860217) (lf 1080973871395962896) (lf 860217) (lf 860217)) (node (lf 57729796874311) (lf 9371900852629469298742) (lf 57729796874311) (lf 57729796874311)) (node (lf 141303419363565) (lf 6789149506826970382372) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 96217938911371) (lf 1144003926019784732) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466419) (lf 8265042148516679974936) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 14496235547) (lf 134704738771141) (lf 134704738771141)) (lf 17248755897)) (node (node (lf 7822230220957885309060) (lf 864790095440904244) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772813337) (lf 6641602572536254922782) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810589) (lf 9002749773083725561864) (lf 1810589) (lf 1810589)) (lf 3359007)) (node (node (lf 990878240020267148) (lf 6715299469142098378768) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523358271) (lf 9371810775139363586092) (lf 8523358271) (lf 8523358271)) (node (lf 7986864231) (lf 108861718052886) (lf 7986864231) (lf 7986864231)) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3228023) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 6641539514444890226704) (lf 417827) (lf 417827)) (node (lf 141300197728441) (lf 8264961095818015064110) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257865) (lf 101166210285606) (lf 15638257865) (lf 15638257865))) (node (node (lf 1006739467) (lf 900803493190197272) (lf 1006739467) (lf 1006739467)) (node (lf 7315234829) (lf 6420178589958019465240) (lf 7315234829) (lf 7315234829)) (node (lf 128106595147913) (lf 9371954912317672259668) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852433461) (lf 9002902911963730853926) (lf 7852433461) (lf 7852433461))) (node (node (lf 79724123619464) (lf 954849988058832926) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337380) (lf 6641602571436743295004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 828753601303609382) (lf 1777753) (lf 1777753)) (lf 9445881521099734106302)) (node (node (lf 10671546503) (lf 1008906378532118582) (lf 10671546503) (lf 10671546503)) (node (lf 499739) (lf 1080962877219045406) (lf 499739) (lf 499739)) (node (lf 827459) (lf 1044909887320621064) (lf 827459) (lf 827459)) (lf 3375425))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 9371720687753653223440) (lf 1368103) (lf 1368103)) (node (lf 11953868501719538221060) (lf 9371954891426951331886) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906726061) (lf 127556503011396) (lf 15906726061) (lf 15906726061))) (node (node (lf 11610988683) (lf 774708756574732316) (lf 11610988683) (lf 11610988683)) (node (lf 3154436111) (lf 1080958478769815576) (lf 3154436111) (lf 3154436111)) (node (lf 15839494284) (lf 1130531058946473992) (lf 15839494284) (lf 15839494284)) (node (lf 1684415537855905846) (lf 972885277557784644) (lf 1684415537855905846) (lf 1684415537855905846))) (node (node (lf 29139004497941) (lf 954857684640038947) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 7084360458003596869660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564368585) (lf 1130531062973005892) (lf 14564368585) (lf 14564368585)) (lf 3260675)) (node (node (lf 10330573028832560988180) (lf 954873077803057219) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466523) (lf 1080980469405351966) (lf 1466523) (lf 1466523)) (node (lf 1990891) (lf 135249460641806) (lf 1990891) (lf 1990891)) (lf 3293511))) (node (node (node (lf 4764852231) (lf 819744752043212816) (lf 4764852231) (lf 4764852231)) (node (lf 319497) (lf 7379517363785671557136) (lf 319497) (lf 319497)) (node (lf 1646791) (lf 1080987067951611956) (lf 1646791) (lf 1646791)) (node (lf 17114734831) (lf 134154915053656) (lf 17114734831) (lf 17114734831))) (node (node (lf 25840603750411) (lf 900805692213452828) (lf 25840603750411) (lf 25840603750411)) (node (lf 1071961176664260750) (lf 7084369463003828371480) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 11141341222) (lf 1744981) (lf 1744981)) (lf 17249001705)) (node (node (lf 99516071190661) (lf 900827139535339566) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418967) (lf 9371810766343270563868) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 675614716265152520) (lf 1810525) (lf 1810525)) (lf 3293461)) (node (node (lf 237595) (lf 131956428505123) (lf 237595) (lf 237595)) (node (lf 499741) (lf 1080962878158569516) (lf 499741) (lf 499741)) (node (lf 15638241445) (lf 17181081620) (lf 15638241445) (lf 15638241445)) (lf 3440987))) (node (node (node (lf 40133852274697) (lf 734172511369134104) (lf 40133852274697) (lf 40133852274697)) (node (lf 3154485291) (lf 9371900831738748370960) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 7822320312737077985344) (lf 57729259986953) (lf 57729259986953)) (node (lf 1153054011731837160) (lf 9002758795676143108132) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10671480967) (lf 878296495940796446) (lf 10671480967) (lf 10671480967)) (node (lf 92487031301390908245950482) (lf 1080980469002698776) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002018649834406084) (lf 15838961772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153056760913395896)) (node (node (lf 30238650327059) (lf 954862087988478004) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362543157) (lf 7822194193255813709854) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 9002758780282980319240) (lf 1843297) (lf 1843297)) (lf 3522847)) (node (node (lf 1302559) (lf 8264825971336519286800) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 9371846803936382615596) (lf 4228243487) (lf 4228243487)) (node (lf 6912794663) (lf 135249997512726) (lf 6912794663) (lf 6912794663)) (lf 3178857))))) (node (node (node (node (node (lf 90119) (lf 3309933) (lf 90119) (lf 90119)) (node (lf 86441664369572064459407374) (lf 6420169578360718196752) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 9371954890327439704108) (lf 12953575583) (lf 12953575583)) (node (lf 16577847527) (lf 1153022669743390742) (lf 16577847527) (lf 16577847527))) (node (node (lf 110511187370119) (lf 774702703288090648) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745452171) (lf 6346382606463792283672) (lf 11745452171) (lf 11745452171)) (node (lf 48933166948361) (lf 1080980471687053376) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986913395) (lf 1153030367264423972) (lf 7986913395) (lf 7986913395))) (node (node (lf 9346855575561) (lf 810737553727979550) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308953267) (lf 6346391615862070296604) (lf 16308953267) (lf 16308953267)) (node (lf 14564352151) (lf 2097403) (lf 14564352151) (lf 14564352151)) (lf 2056435)) (node (node (lf 100615582834835) (lf 131953476263988) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107974297) (lf 6715398556030482104350) (lf 101717107974297) (lf 101717107974297)) (node (lf 1585320401457348688) (lf 1153022668803866632) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391797))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 8264852992934283558928) (lf 1351717) (lf 1351717)) (node (lf 140750441922744) (lf 8265006131814288850990) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449976939) (lf 135251071254566) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 1008913529116033048) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 7822131139562495524888) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296258756) (lf 738675560167014408) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16443547861) (lf 9003056034351061729318) (lf 16443547861) (lf 16443547861))) (node (node (lf 9731932296) (lf 131951999082526) (lf 9731932296) (lf 9731932296)) (node (lf 103916265447589) (lf 8264916049926136627228) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549287205720621080) (lf 1130531060959739942) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 17249067233)) (node (node (lf 13745439023113) (lf 900825483422752832) (lf 13745439023113) (lf 13745439023113)) (node (lf 11584834534455200006170) (lf 1080963976730689566) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 548899) (lf 78074720927756) (lf 548899) (lf 548899)) (lf 3522881))) (node (node (node (lf 13221568645) (lf 684626312694005776) (lf 13221568645) (lf 13221568645)) (node (lf 127005338427527) (lf 7822203192758487072784) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490495621) (lf 7822284277342989189172) (lf 13490495621) (lf 13490495621)) (node (lf 1080994218402152620) (lf 118760544075846) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10537279629) (lf 810733698323603484) (lf 10537279629) (lf 10537279629)) (node (lf 61026049810447) (lf 7379481339386699038744) (lf 61026049810447) (lf 61026049810447)) (node (lf 15973531790) (lf 85221547048972) (lf 15973531790) (lf 15973531790)) (node (lf 17114783927) (lf 1153049061109858372) (lf 17114783927) (lf 17114783927))) (node (node (lf 46732801187861) (lf 131952939393068) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508503) (lf 9371756723147742019612) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564270233) (lf 1130531063107223622) (lf 14564270233) (lf 14564270233)) (lf 3514795)) (node (node (lf 119307280507017) (lf 1144024264971190339) (lf 119307280507017) (lf 119307280507017)) (node (lf 9224227824150015983770) (lf 6715398563727063498796) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8929278100447367282850) (lf 675621313334919188) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211601))) (node (node (node (lf 10134560903) (lf 954852740864573456) (lf 10134560903) (lf 10134560903)) (node (lf 466981) (lf 7379562399781945344016) (lf 466981) (lf 466981)) (node (lf 1630343) (lf 8265006136212335362102) (lf 1630343) (lf 1630343)) (node (lf 16040943791) (lf 135255768875116) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 954870333855924252) (lf 9731956875) (lf 9731956875)) (node (lf 532527) (lf 9371765728147973521432) (lf 532527) (lf 532527)) (node (lf 64327135043605) (lf 16845930564) (lf 64327135043605) (lf 64327135043605)) (lf 17248985321)) (node (node (lf 117110136348821) (lf 131953072652323) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 8265096193911231774748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 118756383326216) (lf 6241820701) (lf 6241820701)) (lf 3408153)) (node (node (lf 1269899) (lf 139654083887171) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 8264961094718503436332) (lf 12685058205) (lf 12685058205)) (node (lf 16443547813) (lf 9002758786880050085908) (lf 16443547813) (lf 16443547813)) (lf 3408225)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 104464276209814) (lf 7379400270195359711248) (lf 104464276209814) (lf 104464276209814)) (node (lf 17114325175) (lf 7822230230848925761582) (lf 17114325175) (lf 17114325175)) (node (lf 16577781927) (lf 11006509092) (lf 16577781927) (lf 16577781927))) (node (node (lf 684626317392527492) (lf 810737553325326360) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3020251173) (lf 7084252369413516525592) (lf 3020251173) (lf 3020251173)) (node (lf 57729796874249) (lf 1144046259633373248) (lf 57729796874249) (lf 57729796874249)) (node (lf 16309182643) (lf 1153049058962374692) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898505) (lf 864780749256523806) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638579221) (lf 7084261378811794538524) (lf 31339638579221) (lf 31339638579221)) (node (lf 16577618071) (lf 1130504672546062372) (lf 16577618071) (lf 16577618071)) (lf 208914457788476)) (node (node (lf 10671562903) (lf 864791188308672547) (lf 10671562903) (lf 10671562903)) (node (lf 12416639129) (lf 8264925058224903012382) (lf 12416639129) (lf 12416639129)) (node (lf 140752589652184) (lf 1153029265873731592) (lf 140752589652184) (lf 140752589652184)) (lf 3408183))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 6641602564839673528336) (lf 125905692565637) (lf 125905692565637)) (node (lf 614467) (lf 8265042160611307880494) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 118759604551736) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957921293) (lf 1143997876691820568) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062952877763674252) (lf 6420241640352802766872) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044953874296242312) (lf 828747552714588168) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1103514964915290292) (lf 1153029269094957112) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14161191059) (lf 783720904101576748) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460773) (lf 6715398554930970476572) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368537) (lf 1130522266074546232) (lf 14564368537) (lf 14564368537)) (lf 17248952545)) (node (node (lf 48932092846103) (lf 1008911876090257472) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548443) (lf 8265006123018195828766) (lf 1548443) (lf 1548443)) (node (lf 1990885) (lf 17181016076) (lf 1990885) (lf 1990885)) (lf 3227973))) (node (node (node (lf 11074183301) (lf 734173610343907344) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981061849222) (lf 7084360451406527102992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15369543813) (lf 7822320306140008218676) (lf 15369543813) (lf 15369543813)) (node (lf 1648378493627318318) (lf 14496235600) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 11610988677) (lf 819744752848519196) (lf 11610988677) (lf 11610988677)) (node (lf 105015105872015) (lf 9371729699350954491928) (lf 105015105872015) (lf 105015105872015)) (node (lf 184723389874192) (lf 10066550806) (lf 184723389874192) (lf 184723389874192)) (node (lf 140204310421687) (lf 8560262136579375169606) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117108257235091) (lf 810743593928343587) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 8264961085922410414108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765570287955020955674) (lf 138004682096720) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3178765)) (node (node (lf 828746454143238280) (lf 1008922877850550356) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575901) (lf 1080959579623637036) (lf 4362575901) (lf 4362575901)) (node (lf 7852630117) (lf 107762072190996) (lf 7852630117) (lf 7852630117)) (lf 3539285))) (node (node (node (lf 11208351879) (lf 1008913528579162128) (lf 11208351879) (lf 11208351879)) (node (lf 7046897701) (lf 9371810759746200797200) (lf 7046897701) (lf 7046897701)) (node (lf 57729259987013) (lf 8265042165009354391606) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718383) (lf 135256305746036) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938927759) (lf 131952335355932) (lf 96217938927759) (lf 96217938927759)) (node (lf 368657) (lf 1080969473886257176) (lf 368657) (lf 368657)) (node (lf 102762974726246480931749908) (lf 655387) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16443580601)) (node (node (lf 7822230220957885309074) (lf 1144009971319988270) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515577) (lf 9371954881531346681884) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 17180983304) (lf 15101304989) (lf 15101304989)) (lf 3440925)) (node (node (lf 103914386137229) (lf 6346364587667236257808) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592311) (lf 7822284272944942678060) (lf 4362592311) (lf 4362592311)) (node (lf 7449944167) (lf 1153055654958497812) (lf 7449944167) (lf 7449944167)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3309941) (lf 1138821) (lf 1138821)) (node (lf 303139) (lf 9371648630159615164432) (lf 303139) (lf 303139)) (node (lf 9371810785588483047582) (lf 7084369475098456277038) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1621353597059760200) (lf 134151425392676) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 900803498022609030) (lf 819738699561877528) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59926403964941) (lf 1080949682676662296) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147973) (lf 9371954905720602493000) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852679221) (lf 8560118003799113007142) (lf 7852679221) (lf 7852679221))) (node (node (lf 5435957261) (lf 900827138461597726) (lf 5435957261) (lf 5435957261)) (node (lf 64325255864341) (lf 1080950782456741916) (lf 64325255864341) (lf 64325255864341)) (node (lf 135254427451542) (lf 140748494503963) (lf 135254427451542) (lf 135254427451542)) (lf 1720444884026638398)) (node (node (lf 10671546515) (lf 954863187500105782) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 7379508364282998194206) (lf 12953526425) (lf 12953526425)) (node (lf 17181712600) (lf 9002902895471056437256) (lf 17181712600) (lf 17181712600)) (lf 3506491))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 7822194185559232315408) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728707) (lf 1080980470479093806) (lf 1728707) (lf 1728707)) (node (lf 1639370194860933164) (lf 108864805060676) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 9731940491) (lf 734173611149213724) (lf 9731940491) (lf 9731940491)) (node (lf 3154468903) (lf 7379472332187444281368) (lf 3154468903) (lf 3154468903)) (node (lf 15839494340) (lf 137997836746760) (lf 15839494340) (lf 15839494340)) (node (lf 1684415537856004198) (lf 1153040264211398712) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 1220629) (lf 864785697394393132) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 8264925057125391384604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564270233) (lf 138001863278660) (lf 14564270233) (lf 14564270233)) (lf 3162371)) (node (node (lf 48932092846089) (lf 1144019869408149568) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564827) (lf 8265042151815214858270) (lf 1564827) (lf 1564827)) (node (lf 1990887) (lf 82472901722126) (lf 1990887) (lf 1990887)) (lf 3211591))) (node (node (node (lf 1543577607) (lf 878296495001272336) (lf 1543577607) (lf 1543577607)) (node (lf 2617548809) (lf 1080962876279521296) (lf 2617548809) (lf 2617548809)) (node (lf 1468213065706651654) (lf 8265096207105371308084) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 140203907735783) (lf 2097232) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 17043571204107) (lf 864776894858919964) (lf 17043571204107) (lf 17043571204107)) (node (lf 855780147877691534) (lf 8264952076524132401176) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1990867) (lf 1044920335768289302) (lf 1990867) (lf 1990867)) (node (lf 17249001717) (lf 140753058463824) (lf 17249001717) (lf 17249001717))) (node (node (lf 86321931657349) (lf 864786796906020910) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669479) (lf 7822284264148849655836) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056403) (lf 78074452492296) (lf 2056403) (lf 2056403)) (lf 3211535)) (node (node (lf 972878684850667656) (lf 131955624009812) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499765) (lf 7379508371979579588652) (lf 499765) (lf 499765)) (node (lf 15906709733) (lf 127553281785876) (lf 15906709733) (lf 15906709733)) (lf 3293529))) (node (node (node (lf 13356032135) (lf 1144003925214478352) (lf 13356032135) (lf 13356032135)) (node (lf 860169) (lf 9371846788543219826704) (lf 860169) (lf 860169)) (node (lf 44535120453641) (lf 1080987068085829686) (lf 44535120453641) (lf 44535120453641)) (node (lf 141303419363561) (lf 7969741127546529169444) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671480971) (lf 1144000075715338268) (lf 10671480971) (lf 10671480971)) (node (lf 3691421747) (lf 1080973871932833816) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 14496784472) (lf 119311307415701) (lf 119311307415701)) (lf 15638143161)) (node (node (lf 1237015) (lf 864790088998453300) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 6715389548831227346974) (lf 4362543159) (lf 4362543159)) (node (lf 8523620447) (lf 1153011673687425032) (lf 8523620447) (lf 8523620447)) (lf 3408159)) (node (node (lf 990895282651873428) (lf 7084234350616960499728) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309039) (lf 7822320301741961707564) (lf 4228309039) (lf 4228309039)) (node (lf 7449927751) (lf 10066984982) (lf 7449927751) (lf 7449927751)) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 1351843) (lf 6715326490739862650896) (lf 1351843) (lf 1351843)) (node (lf 106115624304824) (lf 1080963977804431406) (lf 106115624304824) (lf 106115624304824)) (node (lf 16175145189) (lf 11140726822) (lf 16175145189) (lf 16175145189))) (node (node (lf 9597722763) (lf 954852741401444376) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 6641539518842936737816) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906181) (lf 1144046260975550548) (lf 128107668906181) (lf 128107668906181)) (node (lf 13724904574675183108148) (lf 1153030367398641702) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 79724123619464) (lf 1008895937332641822) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337364) (lf 6715389547731715719196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287332425) (lf 1130512369261789222) (lf 53332287332425) (lf 53332287332425)) (lf 1153061709118619838)) (node (node (lf 12282224791) (lf 131953610481718) (lf 12282224791) (lf 12282224791)) (node (lf 516147) (lf 9371756724247253647390) (lf 516147) (lf 516147)) (node (lf 942183) (lf 140746615816200) (lf 942183) (lf 942183)) (lf 3408193))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 3691372583) (lf 6641611572038928285712) (lf 3691372583) (lf 3691372583)) (node (lf 11953940559313576148996) (lf 1144046258425413678) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175177957) (lf 134153572876356) (lf 16175177957) (lf 16175177957))) (node (node (lf 86321394720901) (lf 878296495806578716) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449468967) (lf 9371720692151699734552) (lf 7449468967) (lf 7449468967)) (node (lf 129757137633420) (lf 140747891343368) (lf 129757137633420) (lf 129757137633420)) (node (lf 2023667) (lf 1044942872669454404) (lf 2023667) (lf 2023667))) (node (node (lf 46731190542357) (lf 954857689941966892) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 7379508363183486566428) (lf 1499191) (lf 1499191)) (node (lf 119311307448473) (lf 138001997496390) (lf 119311307448473) (lf 119311307448473)) (lf 3285391)) (node (node (lf 10330573028832560971784) (lf 1008916274136809539) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056371) (lf 9371900839435329765406) (lf 2056371) (lf 2056371)) (node (lf 1925315) (lf 17181032462) (lf 1925315) (lf 1925315)) (lf 3342663))) (node (node (node (lf 2617434119) (lf 819734301515366416) (lf 2617434119) (lf 2617434119)) (node (lf 860199) (lf 7822239221555506102288) (lf 860199) (lf 860199)) (node (lf 13490512007) (lf 9371954894725486215220) (lf 13490512007) (lf 13490512007)) (node (lf 140203907735727) (lf 135254426697816) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 25840603750407) (lf 900827138327379996) (lf 25840603750407) (lf 25840603750407)) (node (lf 1071961176664227982) (lf 7379517368183718068248) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 16845684774) (lf 64327135158293) (lf 64327135158293)) (lf 17249001689)) (node (node (lf 117108257235077) (lf 954858784151683107) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642742935) (lf 7822320292945868685340) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321749) (lf 90169080578056) (lf 6510321749) (lf 6510321749)) (lf 3162391)) (node (node (lf 253979) (lf 131956429054048) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 9371756731943835041836) (lf 12953559221) (lf 12953559221)) (node (lf 16443613413) (lf 6125057704176870785044) (lf 16443613413) (lf 16443613413)) (lf 3490139))) (node (node (node (lf 4899086345) (lf 702645109250031640) (lf 4899086345) (lf 4899086345)) (node (lf 90068884478223274941366282) (lf 1080987065535692816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852101) (lf 8265042170506912530496) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507124990184) (lf 1153012775078117412) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745222791) (lf 783713199668355102) (lf 11745222791) (lf 11745222791)) (node (lf 12282405043) (lf 9371900836136794882072) (lf 12282405043) (lf 12282405043)) (node (lf 8117540287063797563540) (lf 15973179502) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1108019664322756792)) (node (node (lf 30238650327047) (lf 954862082686738484) (lf 30238650327047) (lf 30238650327047)) (node (lf 35737953542169) (lf 8264916051025648255006) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332690018385) (lf 1153012773199069192) (lf 53332690018385) (lf 53332690018385)) (lf 3326247)) (node (node (lf 10551816850382935736334) (lf 1080947483116503056) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341871) (lf 8265096202707324796972) (lf 8523341871) (lf 8523341871)) (node (lf 16040927463) (lf 17181098006) (lf 16040927463) (lf 16040927463)) (lf 3211625))))) (node (node (node (node (node (lf 548871) (lf 3211631) (lf 548871) (lf 548871)) (node (lf 105014031999119) (lf 6641530507245635469328) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114341567) (lf 1144046258291195948) (lf 17114341567) (lf 17114341567)) (node (lf 16040911047) (lf 91270471270436) (lf 16040911047) (lf 16040911047))) (node (node (lf 84122371432581) (lf 783709901133471768) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772016811) (lf 6420169582758764707864) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 9371900858127027437632) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662547) (lf 8560262117887677497380) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973581) (lf 810734798842003486) (lf 1140973581) (lf 1140973581)) (node (lf 16308920467) (lf 6420178592157042720796) (lf 16308920467) (lf 16308920467)) (node (lf 16577667271) (lf 747687708499165220) (lf 16577667271) (lf 16577667271)) (lf 2056427)) (node (node (lf 10268893331) (lf 131953475477556) (lf 10268893331) (lf 10268893331)) (node (lf 12416639157) (lf 7084333437505344225310) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457315920) (lf 882780299124572168) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424565))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 3557138469) (lf 1080950781651435536) (lf 3557138469) (lf 3557138469)) (node (lf 140750441906360) (lf 1080969475362652206) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315742795) (lf 17181229094) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559947) (lf 131951596167192) (lf 15944059559947) (lf 15944059559947)) (node (lf 846771849111306380) (lf 8264852997332330070040) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 972888033719779464) (lf 1130493675550572552) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443547829) (lf 1153049059096592422) (lf 16443547829) (lf 16443547829))) (node (node (lf 1543675923) (lf 1144003926154002462) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 1080958479038251036) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272277) (lf 140748628738075) (lf 15101272277) (lf 15101272277)) (lf 17249067201)) (node (node (lf 31337759301653) (lf 954868679756480547) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564861) (lf 9371765731446508404766) (lf 1564861) (lf 1564861)) (node (lf 106994141370981130044981282) (lf 101164465455116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 734172510832263184) (lf 10000375941) (lf 10000375941)) (node (lf 819750800901554310) (lf 8264925050528321617936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907571875973) (lf 8265006135112823734324) (lf 125907571875973) (lf 125907571875973)) (node (lf 1957999) (lf 127556637229126) (lf 1957999) (lf 1957999))) (node (node (lf 11611021453) (lf 810737553593761820) (lf 11611021453) (lf 11611021453)) (node (lf 96218744414351) (lf 7822203197156533583896) (lf 96218744414351) (lf 96218744414351)) (node (lf 1949838) (lf 1044920335097200652) (lf 1949838) (lf 1949838)) (node (lf 2023655) (lf 972886377069412422) (lf 2023655) (lf 2023655))) (node (node (lf 83418980840614172431630340) (lf 1144008874291871788) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633258007) (lf 7084369465202851627036) (lf 65424633258007) (lf 65424633258007)) (node (lf 778333) (lf 140750776483867) (lf 778333) (lf 778333)) (lf 3547567)) (node (node (lf 101715094446217) (lf 1144024269602144328) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 7084333445201925619756) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 90169885884436) (lf 7315726437) (lf 7315726437)) (lf 3244369))) (node (node (node (lf 11208302727) (lf 954842291477438480) (lf 11208302727) (lf 11208302727)) (node (lf 303113) (lf 7822284257551779889168) (lf 303113) (lf 303113)) (node (lf 1646665) (lf 1080969475899523126) (lf 1646665) (lf 1646665)) (node (lf 17114718439) (lf 17181802604) (lf 17114718439) (lf 17114718439))) (node (node (lf 87420906365063) (lf 1008895937198424092) (lf 87420906365063) (lf 87420906365063)) (node (lf 385041) (lf 7379562404179991855128) (lf 385041) (lf 385041)) (node (lf 102762974726248130400632900) (lf 13288128539) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17248985305)) (node (node (lf 117110136283269) (lf 131953073610798) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 1080980469271134236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761885) (lf 127552476479496) (lf 761885) (lf 761885)) (lf 3424537)) (node (node (lf 1286173) (lf 139654084452478) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 1080963977670213676) (lf 12684992669) (lf 12684992669)) (node (lf 15369543845) (lf 828743700665794580) (lf 15369543845) (lf 15369543845)) (lf 3440993)))) (node (node (node (node (lf 548883) (lf 3178869) (lf 548883) (lf 548883)) (node (lf 104464276209806) (lf 7822122127965194256400) (lf 104464276209806) (lf 104464276209806)) (node (lf 12819226783) (lf 8264952088618760306734) (lf 12819226783) (lf 12819226783)) (node (lf 15503777959) (lf 118758262374436) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379382255801213173892) (lf 810731500307120152) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020251149) (lf 7379400274593406222360) (lf 3020251149) (lf 3020251149)) (node (lf 57730333745161) (lf 8265096218100487585864) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224480056519836713138) (lf 1153055656032239652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5435957263) (lf 864777994370547742) (lf 5435957263) (lf 5435957263)) (node (lf 64325255864371) (lf 7379409283991684235292) (lf 64325255864371) (lf 64325255864371)) (node (lf 16577519767) (lf 972867689868099620) (lf 16577519767) (lf 16577519767)) (lf 2089087)) (node (node (lf 100615582834823) (lf 864791194952532022) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288703129) (lf 1080959578684112926) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101296856) (lf 891787498379329544) (lf 15101296856) (lf 15101296856)) (lf 3424567))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 6715389541134645952528) (lf 125906229436549) (lf 125906229436549)) (node (lf 680003) (lf 1080973873409228846) (lf 680003) (lf 680003)) (node (lf 1126030764565946538) (lf 127555697705016) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 9887652990688889487364) (lf 1144003925751349272) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709974640019669132) (lf 6641602569237720039448) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1486246156182241290) (lf 1130504670667014152) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 2023543) (lf 1153030368606601272) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 878297596391964716) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 7084333436405832597532) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843417) (lf 1044936279022436408) (lf 1843417) (lf 1843417)) (lf 17248952513)) (node (node (lf 31337759285257) (lf 1008913531800387648) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056381) (lf 1080969474288910366) (lf 2056381) (lf 2056381)) (node (lf 1876163) (lf 1153012773467504652) (lf 1876163) (lf 1876163)) (lf 3260741))) (node (node (node (lf 13221666949) (lf 711647910458277904) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 7379508356586416799760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670170696942895236) (lf 8265042163909842763828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203907735787) (lf 15570108496) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11611119757) (lf 819740898585133084) (lf 11611119757) (lf 11611119757)) (node (lf 131404458746023) (lf 7084360455804573614104) (lf 131404458746023) (lf 131404458746023)) (node (lf 1745107) (lf 10403102742) (lf 1745107) (lf 1745107)) (node (lf 16577880247) (lf 1153040265150922822) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339626131) (lf 810743601377476654) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957927) (lf 1080963976596471836) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810643) (lf 138005219033168) (lf 1810643) (lf 1810643)) (lf 3195149)) (node (node (lf 972861642219094152) (lf 131955623100451) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 532541) (lf 9371729710346070769708) (lf 532541) (lf 532541)) (node (lf 7315693637) (lf 108861583835156) (lf 7315693637) (lf 7315693637)) (lf 3178841))) (node (node (node (lf 13355835527) (lf 131951059296272) (lf 13355835527) (lf 13355835527)) (node (lf 7046733833) (lf 7822320286348798918672) (lf 7046733833) (lf 7046733833)) (node (lf 40136939708425) (lf 1080973873946099766) (lf 40136939708425) (lf 40136939708425)) (node (lf 9372026984762366017710) (lf 17181868148) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671497359) (lf 131951864864796) (lf 10671497359) (lf 10671497359)) (node (lf 4362444817) (lf 9371810764144247308312) (lf 4362444817) (lf 4362444817)) (node (lf 134704470319301) (lf 1269840) (lf 134704470319301) (lf 134704470319301)) (lf 17248887001)) (node (node (lf 7822230218758660702340) (lf 1144021519413788718) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 1144046257217454108) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810645) (lf 6789140484234552836104) (lf 1810645) (lf 1810645)) (lf 3490077)) (node (node (lf 121506572181645) (lf 6420151563962208682000) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592303) (lf 8265006130714777223212) (lf 4362592303) (lf 4362592303)) (node (lf 7986815079) (lf 101165136543766) (lf 7986815079) (lf 7986815079)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3162487) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 6346391609265000529936) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 7379517380278345973806) (lf 1581121) (lf 1581121)) (node (lf 16175145191) (lf 135250937036836) (lf 16175145191) (lf 16175145191))) (node (node (lf 900803498022609028) (lf 864780748853870616) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3020201997) (lf 9371648634557661675544) (lf 3020201997) (lf 3020201997)) (node (lf 110514274869385) (lf 1144046260170244168) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564565) (lf 9002839861568947552294) (lf 7852564565) (lf 7852564565))) (node (node (lf 5435957257) (lf 954849988058570782) (lf 5435957257) (lf 5435957257)) (node (lf 64324987297813) (lf 9371657643955939688476) (lf 64324987297813) (lf 64324987297813)) (node (lf 135254427353238) (lf 140748495478820) (lf 135254427353238) (lf 135254427353238)) (lf 14093884494345342271550)) (node (node (lf 12282159251) (lf 954863182198366262) (lf 12282159251) (lf 12282159251)) (node (lf 864792845495992472) (lf 7822230222052832739358) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 843877) (lf 1153030365385375752) (lf 843877) (lf 843877)) (lf 3522875))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682161262724) (lf 8264916043329066860560) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 9371900848231422787630) (lf 1613893) (lf 1613893)) (node (lf 16175177963) (lf 13153992772) (lf 16175177963) (lf 16175177963))) (node (node (lf 95118293049483) (lf 711654507528044572) (lf 95118293049483) (lf 95118293049483)) (node (lf 3154468879) (lf 7822194189957278826520) (lf 3154468879) (lf 3154468879)) (node (lf 14765555852) (lf 1130522262853320712) (lf 14765555852) (lf 14765555852)) (node (lf 1684415537856004150) (lf 1153049060304551992) (lf 1684415537856004150) (lf 1684415537856004150))) (node (node (lf 29139004465171) (lf 864785690951942188) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 1080959578549895196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777817) (lf 972885277557686299) (lf 1777817) (lf 1777817)) (lf 3187075)) (node (node (lf 10330428896601853558792) (lf 1144019866924638272) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2056383) (lf 1080973872335487006) (lf 2056383) (lf 2056383)) (node (lf 1892547) (lf 101164599672846) (lf 1892547) (lf 1892547)) (lf 3227975))) (node (node (node (lf 4764803079) (lf 783715955024183312) (lf 4764803079) (lf 4764803079)) (node (lf 7046750245) (lf 9371756716550672252944) (lf 7046750245) (lf 7046750245)) (node (lf 12027736542807803314182) (lf 1080980470881746996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175194343) (lf 127557845188696) (lf 16175194343) (lf 16175194343))) (node (node (lf 17043571204103) (lf 878307490923020316) (lf 17043571204103) (lf 17043571204103)) (node (lf 1071961176664260774) (lf 1080962876816392216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728659) (lf 11007123492) (lf 1728659) (lf 1728659)) (lf 16577896681)) (node (node (lf 99516339658901) (lf 864786790463569966) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669463) (lf 8265006121918684200988) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728667) (lf 666607517010395144) (lf 1728667) (lf 1728667)) (lf 3244303)) (node (node (lf 972878684850651272) (lf 1144030862041055267) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094009373) (lf 7822230229749414133804) (lf 4094009373) (lf 4094009373)) (node (lf 16443580645) (lf 134150351650836) (lf 16443580645) (lf 16443580645)) (lf 3359067))) (node (node (node (lf 1122313) (lf 1143993478645571600) (lf 1122313) (lf 1122313)) (node (lf 7046897673) (lf 8265096187314162008080) (lf 7046897673) (lf 7046897673)) (node (lf 57730333745223) (lf 9371954895824997842998) (lf 57730333745223) (lf 57730333745223)) (node (lf 141303419347177) (lf 8560036937906308562980) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745222795) (lf 1144021518205829148) (lf 11745222795) (lf 11745222795)) (node (lf 3691405331) (lf 9371846792941266337816) (lf 3691405331) (lf 3691405331)) (node (lf 134705007206597) (lf 15570526312) (lf 134705007206597) (lf 134705007206597)) (lf 1153056760913527000)) (node (node (lf 17044108140563) (lf 900818892459933748) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953558553) (lf 7084324430306089467934) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338079) (lf 747672310303211528) (lf 6510338079) (lf 6510338079)) (lf 3440927)) (node (node (lf 990895282651873420) (lf 7379382255796850196496) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309023) (lf 8265042159511796252716) (lf 4228309023) (lf 4228309023)) (node (lf 7986798663) (lf 118757322850326) (lf 7986798663) (lf 7986798663)) (lf 3260771)))) (node (node (node (node (lf 1204359) (lf 3277175) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 7084261372214724771856) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 9371765740242601426990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241481) (lf 118758396592166) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476770955) (lf 954846689523949592) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125925) (lf 6715326495137909162008) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502109321) (lf 1144046261780856928) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443662549) (lf 140748629082150) (lf 16443662549) (lf 16443662549))) (node (node (lf 79724123619464) (lf 1008893184392585246) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593222676) (lf 7084324429206577840156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332287332377) (lf 137999850012710) (lf 53332287332377) (lf 53332287332377)) (lf 1153061709118554302)) (node (node (lf 12282159239) (lf 1144014371850010678) (lf 12282159239) (lf 12282159239)) (node (lf 516123) (lf 7084369466302363254814) (lf 516123) (lf 516123)) (node (lf 843843) (lf 8560262102494514708488) (lf 843843) (lf 843843)) (lf 3440961))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 6715398548333900709904) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 8264961099116549947444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132507057823917) (lf 135253084520516) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95117487743109) (lf 783715955829489692) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449468943) (lf 6641611576436974796824) (lf 7449468943) (lf 7449468943)) (node (lf 16040648847) (lf 140754333794312) (lf 16040648847) (lf 16040648847)) (node (lf 16577880247) (lf 140750642348100) (lf 16577880247) (lf 16577880247))) (node (node (lf 46732801155093) (lf 1008900885470511148) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772796951) (lf 7822230220953321111580) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564368537) (lf 972886377069330459) (lf 14564368537) (lf 14564368537)) (lf 3293443)) (node (node (lf 84122774184073) (lf 1008916280780783688) (lf 84122774184073) (lf 84122774184073)) (node (lf 1400987) (lf 1080987066475216926) (lf 1400987) (lf 1400987)) (node (lf 1925283) (lf 828740402130911246) (lf 1925283) (lf 1925283)) (lf 3457353))) (node (node (node (lf 4764917767) (lf 864780748316999696) (lf 4764917767) (lf 4764917767)) (node (lf 3825524745) (lf 8264961079325340647440) (lf 3825524745) (lf 3825524745)) (node (lf 15503794375) (lf 1144046258828066868) (lf 15503794375) (lf 15503794375)) (node (lf 16175194287) (lf 17181638744) (lf 16175194287) (lf 16175194287))) (node (node (lf 9961448974183116652550) (lf 954848888546943004) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 385069) (lf 7822239225953552613400) (lf 385069) (lf 385069)) (node (lf 64327403610181) (lf 12349300792) (lf 64327403610181) (lf 64327403610181)) (lf 17249001657)) (node (node (lf 117110136316053) (lf 1008901984982138926) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968320663) (lf 8265042150715703230492) (lf 135801968320663) (lf 135801968320663)) (node (lf 794717) (lf 91268592222216) (lf 794717) (lf 794717)) (lf 3211543)) (node (node (lf 1286299) (lf 131956428505155) (lf 1286299) (lf 1286299)) (node (lf 12953559213) (lf 7084369473998944649260) (lf 12953559213) (lf 12953559213)) (node (lf 15906676933) (lf 9002749779680795328532) (lf 15906676933) (lf 15906676933)) (lf 3539291))) (node (node (node (lf 4899151881) (lf 734173610880778264) (lf 4899151881) (lf 4899151881)) (node (lf 11745468587) (lf 9371954874934276915216) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 1080973874617188416) (lf 57729796874309) (lf 57729796874309)) (node (lf 140753663541484) (lf 8560118002699601379364) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745353871) (lf 783715955963707422) (lf 11745353871) (lf 11745353871)) (node (lf 12148170899) (lf 1080987066072563736) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 16510050422) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153056760108089528)) (node (node (lf 10256524826167014998022) (lf 1008905283517022260) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3825639449) (lf 1080958479172468766) (lf 3825639449) (lf 3825639449)) (node (lf 12986944728738600517712) (lf 7231952413996934955016) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309867)) (node (node (lf 10551960965571011592206) (lf 9371630615761105649680) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 1080980470344876076) (lf 8523341855) (lf 8523341855)) (node (lf 16577798375) (lf 1153011674626949142) (lf 16577798375) (lf 16577798375)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p32736 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x936126834f869e0f123b1cfff0ec540c603380929eab087c1af8f5486ab087c1aa860d04913bde2b98ef69fe7087c7f947c98fca13e641787c889e313e4278443f885210fa817c5f108ad3cd610f8f34a05b03dc0174f3586a63cd27f9c60d1fe540ae3368f72a02b071c80a47f38c9a169c40388290fe540a62b784fe8013002406f502787e63de62ba8f78a04b1b2c80d400d8be6189435c8819104620a43cc87f30ec6169c0068180a0473e7c29f80928ea7209c3a94809903a2022810c29b0b9e402a0e4c1c920293fb62ec8feca03f03c404a4fed89ea3fb23c8c8390f220e9280ec4070e52108a3dec7990ec5165e2cb84568e971d2c3cc87bd08ab10ac22a501b843e3cd280cc53703a1405e36583668a0706fc04945018a02153c28150158082024a809c6cb0a2d113e218844ea023115c807c0df0eae1eda7fac57103e51eae3d5882900c23fd23d4c03b09c2049c21f81810f521d76413875ca01b0d1435c500b8c4a18d2804c5b70b7200ba803c4b10ab140162858558a00717d422b5001892a188a7ffc79910453ff641487f30b4d3fee10f824c9ff31ae47fbc80f102f209c40b4ff58f6a17ea7f9c35504993fb62188fec9fe31dac3ba46bb850e0f1235bc1ed02e1167635d859d0d6d3fb60278fec9fdf180c7b54fed893a113a7f5c4131ef53fa62dd866e9fcf14142ac4f9d8866125c7ce4fe58a5a3f8e267851489e7178c2798f9e8fe310c43f84369838a0194049436786ce0ec41b44757903a1d5a7f0c017002606823b0c80b0ec10cee2518094866f0cec1d483369fbf07742ba83ff0e263b8c1004fdd88b6144279ac0751e693f6e0c685149fb305642b884fe9faf196c38c4f4188223d027eac3cf07b22f4a3adc6c50eb53f4e7e98fd51c2209ac7174fd584de09dc7044fd39ace35841368d5c9fa339bc70c83171bb53f3e10e804904613f367e68dd31c5a069c6fb4fcd9f9a372c0d68dc29f9b06cc0d48dee9f9704ac0b44fc98a823f1e39685949def009405c8ef689e313c42ac4fc5813a03427e1c0f5005d16ae2d485ab0cdd08360f08f8904193f062ef8f249f7f1cbc3414fbd813a0402784c1e11e121562127c21f0c1a093a7a2c4031e891e5e1d287a70f2d3eee41e878f904a1e3a7dcc5711db5083e207820e83ef077c0fb4fb789a21a3a7dac221050200ba7d9c40308393ec601085c48bf717ec22bc42b08ad204e40588129f5f0bf41e24fad843e18242e24fab8c12019c1254fa9891a11cc6594fa784fe0b527d2c06309853e8e2738fa190621f2e41287ca9f3f10c424f8f9d808a113a416c5c50e0a1a242ac4743905a1d0c3f285829f370f3420c443d885210f2229c42b08a51ece41387b29f333e6471082511c213e66134825d1c0d3e5e2a984b69f2b01940474f9380c63e4603484c29f1f1c1434385589f1b09fc05081009f173e2c08a81071b713e2e6d2810f1b513e26095816a842306341084f8788261c7a778c40b1de13e162b78441096d3e0e38186d30e393e060ee83f702f208027bfc6210d053df63f587ed0f453dee0f0820c884f101c38f417383b6160c27181e882db05b400b8172884b087402185e5065208da04bc427074e109204ac097002602527bcc5851eef1c547bac8370fc51d9e41287669ee710443904f718bb6188a7b7c21f04953dae10f8f6a9edb087c307824a9ed70d4c126475b881a1c6a3a0c7410eb513de1b2851505fa133c0b844ef89de13dc2ac4f69843e180c1254f67860a0f127b2c56f09753d8e35486fc9ec30bf41b147d3809e05ba39ec73d0fa61492390c7030e41091e10f82469ebf10c410e8051005d3d7626785589eb715bc2ac47b18fc21ec2051c1e501453cbe40587d28ee73cbc3b947478ef616143a387ee9e933d243b94f598c8e0b6a7abc703049e182430687209eab18341264f53843e093a7a8c12f03413d3e09581a09e9b03fc16d4f4b87ce07d27a4c8390fc53d1e0b18151005d05360a6815d005d3d1613f82da83eb15c40fa4f438ade13f2107c1e101fe083a796c1df1e593d06381866d0e3d3cfe10f860f049d3cf61f084229e771eb43a8c81d0ea13cae0ef8f2a8f5f051c3d7875990161d62401c81d10053ce62b584b68f131d1c3c44f3790521eaa79ac60f04993cce3b587e49e633ba43f24f2f907220aa796c5731e570f840fb4f298a4a1f463d588290fa13b762b98edc9e4f1e1c412876c8e371c0c38d4f258c561912791c787104a20c2790c27f05ad3c7e3a288329e3b02943188f0e97430ffc5d04f1b82ce112c2814f19906e20aa78bc3df08393c561c78ee09e27032c0fb4f118442088c1e24f0f84fe0ab2786cefb08313c2e3ce876b905e1daa784c13104191e1641787849e0f10d42ac4f05819a08a41574f03826a1a4427f4f0185fa3bfe13f83e307893bf60ed856703d13bee774879c9df30f940ab8eda9def07dc0f983e502dd3bd62b3870a9de7057c0eb4ef183c2062c10647f18bc6113a3d2c7470f491cde39b87f10b4d3bbe095802e9ddb07841074eeb899e13fa774c82f10593b9e3cd8ee590721dca771c83f0ef31fb43bc4837907220da770c3dd08393b7e1f182a89dbb077c06783e703ed1d163a2876e83eb077c0ac81f49db7077c0fa4ed983b615841e681e88b1307742bb83f10401161e2c485470b0d3b5e31783bf0ab1) (ReplayFast.packedGroup 6 0x45060c98364a27f0ffc2bc8714a27b055c0f8513b8bc208d2876c13521d944e62018f149fd316d47f44f5981a63d622c9c56d0b2544de1c88420a26b01c412351338bc208ca898c77f0f1a0d2a897c72f21b544b6791831a9f730f847dc512b8e4e3d02894c3e10841449e0628f2c87430e84146831aa24b0bd4891c69b21a54486391865d0eb5447e32f911d81e2131a275c7cb09d518e631f86390b89446e3488ef4a2330fcc38951178e5a164a88ac5431f8d0e262008388901b0e5440650df8e5e437a889c3d50d361c2a888c3e7018607c40a4815501063ed487d510d817e4432887c27f01e219b420882daa21b02cc017510b81ca028a884c2fd0669441e25b85df8bbe113a3e6c78310651e263c487cc9f770d347dd8712a20b057c27f50d387aa434c38551038f1e1dda880c609049143fe41b8714a1fb0e5420e50fb818607c415682a702aa43e62f08236a1ef0f6c2b390f58c621c32879c157066943c61ef90c6a1df133c28950ed8d220cd2875c72f21d30e5404b45318a62163a873c15f06694396036802ea1c71cc42a185908aff20cc3ed857ea1c3190406382aca1bf0e4404b50dd8e4e108a86dc4010716108285fc40f217d43661ff871321af3b8c10150d5827607a2869cf23063943461dc82a8a19f191c60e80d31e8943361d982a8a197059476d50c98f96139a863c4030845431620182daa18715b476b50bd8e6242f2860c2f50f2142f629c90bca17f03b477650bd8ad2164285dc0ed05b542e611d82d6a16b42d40db50b7818607da85ac76b0ec942ce20083831dc142c60268230a15f05d43578364a15b176c1194f298366138401d8f29087d42ae2ed90a9808608d2777c06b1ddd416e036905a9e37139478d47f780da1fda35bc0470d6e05c4788881ca14f012411a50a58bfa188a800c5d9200142762f3909ca133013484c46b7808e1ada851c5e700a241c2850c04d065608c41f38fcaa13f01342f2832f046d0a263168288a13b0144227509b80a241ca84cc5db212f0c9c11b50958ba610f2849c6010c45424617e8364a11f01c48395075864a41d27cac7350e9b1d3405741c5838a3e52846c4a300860da2845c7cb0f2942262f28236a10f0bf42048364a10b0f8c7875083830e04ca840c04300ce41ca83fc5db046941f6270843ea0f71aa42805079837e023283bc065012141d61508230a0e7180c2ed90719ff63dbc11b8f01046941be2f3823693db0b844f6506d87660ab2835c5e704691cf682c873d0f7141a603281c30119419e0218230a0cb0114048506380d2126c048506182ae417e1f285731db510ee01d843aa0bb190433e47c788ae1f1c3db505b85a218247a947f785a21fda82cc05f08ad0e261c4841ca0af100420f45978072165a82ac5830f021f922cbc4cd0f8a1f0c79b87b30b2d400e02d9003057e403a829c60d1edd414614385c4a09f1b5433985e8a09b2024825c2bf0c99412622884c4813f18b404f82888f8f1f1c2665047880a108a79dc5cf013600e414d80af1e7610f2822c40d0789410e3b58ed88b93172430a45c78b8e1852820c57b0e651f463e884389eaf054c0994f1b8ba210fa39cc73901bd3c4e03480929daf0f8476d4e7f8816082273bc2ff026520e603380908ff31fe473f825d1ce51d5e2b981f28e731d5c39c482f89c229ba414c77b0a99209e2ef84ba8b2f165c21e443b89c210ea412cc6f15ea0dcc628481f88120d8a40ec0b1005d20363988096901715ac2c947f984e6096473b47f78c123dba3fac72f012d1fb62098eec8eb31d6400847eb88163bb23d4c1a90f5105ce2b081728fc3087c7ab47df8e0e3b5a3eec56f1e3507a60ed81e883fb07740fe420383ba080a3d3c5731e2507ae0ed81ea887310a421c443b885210ea102c1dd040908060ee820083ff07740ff423f842e08fa22cc42b08b11dee3d3877a8ee31e9c3b847838fda1e0a3edc7ed0fd51cfe3f0873e8fab1f843ea47bb8fc21eea3dfc80d0f7d1e1e41287868f0320bc3c0477f905e1dfa3c9c8390f251e2e41c878a8e77202c39d47d99016207a3e3c81d0f8d0bee41482fa8e9f20a43a744af904e12ba39ac8270e69169e3fc85a68faf1fdc2d347c18fea169a2a6c7df0a991e563ed854c8f271f5c2a647838fba15323c0c7d90a9912be3e084ae874b1e541d2477f8f260e9217dc78105f51cee3c182fa84fb1dfc13e40118e76004239cc73900211cd639a80108e7f1cfc0084ff583be3fd2801c05b200540fe2b6858e8677072c19d4fb78e0a3eda7ebc7031fad17ee03085fa842307841084f1788063c5a213c703084d3dae0388f6a8267078c099468f8e0a1a3a144c22105111c6638187188e3b1c0c38e471f8e061c7a124c21f049107c60ef81f083e7077c0f941f983be07e211cc21d047108de10e8236846708741194235843a08d2317c7070c5d0c26111830884630874118420b83c2082a104c1e104113bd61ed8ef49eab01c47aa4fef80e23fba7c1c40d1f053e1e3818f869e7f01d479f503d87720ecc1b1424b805e16dc125503b899e144281cc183005d0ac603281c301250aae15583ab056140de36586fca06b197c33e5033826a07423ccc54d074a1e643ee4fff81e204827d5c04509493c062048f008edf1dbc1d287998fda1e52126c067043e3eac30482c9059e09323bec7990ef9)) (q (ReplayFast.packedGroup 6 0x33567de8cd380de130238dc4110cba1c6a668c4130411333e2ee91b2854717841518234999718347fd4cc98bb2331e6608f9c998b176424a844f198315bc7ae432983c607941944cbd888212b2656cce319ea11ac6744ca582f2333a3e2c2d109811d5603787c48e9f008c7d8435586aa27c409e8a0686ab051409f89e886530874024802e851b3cc438640df99f600c61468cc51a36037c2cb81d900ea0a3466280df0b2e076468d806d0061037e13a82671a2100c666284c90c560a341dd85571a36329413a82671a86332c6888057021617842cb81d9198e008c009803101363eb411b823506520a2c34783550566037c3aa874f2359329613a8d2e851b0a34652859703b2328465e8cad00ea01b42614cbd8dc632f41468ca50b2e32840ec8071195a33040ec807300d6132265eccbd051a32843018cad0de234a265ecca50b2e076400985d5046e0a346508cbd0de233041c38d29077e0ed403682db049132f62ea8ca50b2e0764009823700460a34650821d077e0ed41dd855706ca32b4036824905b618ac2e286a10d1d32b612d8cc88b2f01242cb4ca5851a3344652828d04ca32f46564cd184ce342c3788d16997b1bc465e400980120602662c28d194120160c981d08b2f17841528234851b201466d8067051a07642cb8cc4900b0a3412c8cde851b155c40281cb038633441468ff30a290a3640281c30396155c1468cf699a3018c0338069238633da402c80519a2018c033806900ca334c12e91c499a320140f181e103b200fc04990090b2e334466781a106ae46ea668d19f1ed633441348cd48b2f0a942cb51c599aa470e66084c8a377155c24d84a30a213e4e2a0858e900b2014009803f03b120167c991bb02ea155c049808d03b20464402919f0936128c289480583c6079410f8804a377178411a82a51f2607628dcc6f5066946de0f181e5043e01d401751af83be154c0f280d1009612d28d3c579040546962b383db0e1934a612d8d289edb3b9c20c4d2380ea3db267bccf704ba336a68dc25b04ea348a664c2711a35330601080230bfa47123acc759028d32e60ec8cc1020e04446648063194120168d3802e83b3154c0ec8805043e32e2687c4330981330e1c681931985331666b826519bd20160ec91a523722014260919f0baa46bc24d86230cee340a402ccc5100a343a67eccdb057a33f2687c4bf19d133161df83ad23720a9c8d28d0f0b6216fc2638cc5233d343e0ec8553197312dc0f181e508620114017480588a246e4260919f234a18ac1d683bf23720a9c2ea8cc48f8b0efc1da81e503c2040425f82d68b2f010c8d141d983c6154c0f291c303b246dc652400588d200e426685970f8a001440241d983b213041d683bf044a0a9c8d291bb1972175468751c3a376076465c8557237232a46858fef1fe61462687c62b198b19c43224cb99972078c2a981e504ce46dc68841d9a37633dc8e191a503b219c43078553200212da0ecc55303b212da661c6cb06c907668d281e503c6470c1df83ad1ebe0a9c26391c7198a343c0ec8d0b0aae3cd4146c6e30a2907660f281e30866087c017804f092a3d7c1da85070e421bd40f080d30c1e07641d681df07760cc48e48f5301e228845068a33149e29d452d83d305ea0ffc2bc82030eea1dfc146828f1985343e8d291c3238e07940f18f5f1a1e099c7064d0f8916343a8e4c3b50776141c28483649a1f07940f18f5f04ce342c37a8d0ea38f183c8008677197947162ea83bb0aae18ac2e286ed0dc61a3a8e1c1e30aa607948db8ca89a5f09c469751c1949229ac8dfc2e11471342e13382711a1546f61c38334a37709d465051b983c6154c0f291b79ebe12da801c09b020e400a808c05b202146d60278fcaa36718ac7d651b184520a9a804c1e303ca40228d7c5fd0c0213028d6c09b020e02ba402c74f015d1ec640287b10879331608b8111198946ae2bb9176a353141c1b2424b843e092a8cec2992339469e21984c2a347078c0f291a2a34b154c25d51a3846a08742d7802ea3430fc420c4ca9a34209441338ca8a343341c12d8ca4a33f467c134825d1a0d467e68882511a4546760f181e5125e24b401750a38c1e01d4851519b8c6e18f42e25199886a10cc28951978abe3c3438651958d96067428a51938ae202742ac83af03ed46462b090d4a0f7059c83d518f888a12b28c6c195033600ba8c5c57503b615843c05189886212d28c3c40b033a3dea8c2c40b031608228c1c18d041546060c68f7a8333102c0cc8208a2ff15848b6517d8ac245b47998582a2f715848b68f330b09186630c845f094945e606581f8a2ef080c8bacf490b0545662969158a2e720dc77283ff227e080c32380d3099145c6267845b0a523f74289916f8d5e05d47ef516d87ae02b40f5516b8aea15dc5d85169890211fc6d14ec59d7e36342468ec4a2cf14bc2c74f2382ae0cda18fcf23063d45962f28238a2c7119426442dd8d861c7216cc2dd07660b628b0c1870a6e14527fac1591fe944f61f2913ca2bf03c432f82da9faf1c8c3618fd6a2bb1b0c815515b8cda1cca8a0c6d3228145660ac84fca2af06440ea51558ada3be285cc2792171454e06281f2a2a31834124514f8d360c728a6c1492297135c099514988ca130a8a3c041012144a61ca9128a28b01b41235143a0361312275c4eb1061) (ReplayFast.packedGroup 6 0x3bb297dc39125f54c0e01f808ca6033f0c1044d5187c635427c6cf8d1f7a0ab297fc2f30efd4bf622d84c0a5f70bc41f1841d24394ae695c8d7c9aa308ac2eb83329a6334c46a8826d1a314be603192f501194bde031809125eb005408052f3a5e609ac12f8e06a5e7357c1298d5ca5e34bc4130825f1acd4bc671082771abd42d61ed90b51df94bbe19183c4a5db1e2c3b452eb8a6e091a958c3e300ca4ac404652e9826a074a973ce991afa09ac73e52979ef64a5c77652b184524ac2972c2fd0d8a0d8a971c53703a949d61ed9274a5c300fc15352df81fe0b5265ccf0124aa079465c80cd005d4b760358f8c9dc709fc16a8f2101a6191c77191a6a5b708ac694476589f21d9296cc2db05aa182496bc0671ff534463828d109dc73b8c89f52d589c61c2a969c4df1d594b4613f8f4ca3c718fc8f14f4d881e3d32967c0c9054d4b3606782a6a597190425d52c98d9606741b252c782f20d32962c1751ef548162b89204a587103436992a8a58315e47c052bba2024aea95fc0cf257b15cc25d515180fa3582123d1511e7e091c0388516a5773cfc8a284c4a57335d412b8da2a56f1c8c38f52b5a54244fa94ec2fd24de3c04382929ca5670fb41bb8418a563010419852af87020dd457052ad879e1c2a955c6d30e414aa632d87209e9b197c7a652a78d5e473a952c3b105fe4a8e7e18eeca543191c947529fa0b6130294ec2fd1e02102438386c8a5371aa40af83368e2f1abc3238716a5331884255529783063f0a94ac64105554a4e22d84a6a5231abc81547e188261f8238fc65b0e3d4a3e06984c6a51b018c03581cea51747f4420528988b61312943d01b0a2d47161d883b923894a167718200a15f473c8578200a507197c93f52818a9e12f293fc0ff098d48a611192288e3709fc208865d0e3648943068f20a4d70fcc9354f59a27e3d648d3527d831a472293dcd031a0a3c0293ccf1f1a3549de774876b0ace346c38680a50c62421293acee90ed60f8c2b390ed1a361c34930c3b924c149ce29b836724e3348c809526f87c608ac3538332a4db191c26352178af2485a935c82b106a49a68e591fca4cf055c1f19262a45718849155039831240e2932c0630121498e06781f0a4c3029431882aca4bf08ac35383368eb71c8c3ad50d58d2243527e1c0fb1f8541de0eb907703a13f6629684cf1fb1497613c82a8a4b7159c3865259a1da0bcc3c8525787f6080a816c0fd205949560f182ff1dfd494e2b383db249207a2928c53503a9493e30f86a70df948d607c9234a49b08a40ad8336a2f305848bc524b847a386a924cf1f1de9491e0a78161005d49160c591c8a487110425c5241a31a3dea3f0c7e100da3bb232cc5330cb148ee353861f045648ea91fc609247b01c47b7523b8c8647ba91cc3b907560efc828523787720eac199523581e600ba919c14b005d48c6180868ea45f0ccc19a804d0469250e49f89430b8948b64ee89e10b8948ae2a286fc9ee71b0c7b9522985fe00ba788c6a70df134461f18eff1e220c042e246d187b2159c68891f08d9b1b443665227829e00ba912c2d7243e0b6a8d7c553235e12ea828cf1120a20f12911c2e905de2f2a910c0491f893fce0368ff2a43f01b47fd521d85ce30926a1c7231a85486e18083c4a43310c421984a4a42f036410151eda3da0ce290ac22b0555484e7b68f808d131a242e25211822635b2907c2f1191148360338246a41708a4155520986420f12903c4130e4148160b281f88cd319a42e246cd8d9a17128fac56f23e9475e2b891d6a4071c8c7a052018d8a40aa8ffc3ed1e1947f63d28418a3f73bd409a86910a0147e61f88202a3ef0a0c31751f5888212d2865c3e5219547ce0af8500a3e3159c8b651ef888617a2364c5c50d92090c1b151ed87720aba8f5c6931ff91b2635f86c90b8947a632886570b89479e35e86c7233547961f28edaa3c70f8c115827f055146fe143862e8cb3116c28b46538ca619642e25111a3864442827c6db209d464e0ef9192a32f0f3c8cb43a187a20e8277bc0151ded46f635491bc998b46dc662516185d246fa8a0c40d2281456626b9160a1e7133c8ac4f3b820e3cea86cc57921b143561f290f2a12b0f4c86a4037806e425283ec03b20f91cee10d873a85f7086c17d427d843209f2257c42d095d473e2bc91ce9a370f6c68d51e18ad612ea01ec03d2129444e2b19112a00318048004f1b80763c6a85bc3e7216d432e2b890caa0eb012483a51df8bea0afc312864c8f4f077c3d351dd87c207d28dbc433236d41ae028906aa3b30ffc772883723b1476e2029180a3b315e48e782010d5e05d428a51d79db607dc04e8f46a37b0bf40b291bca3ab15e44158ee5106e474e10191d1857e44fa8e7c3ff0e2543b61ed85670ed63ba40f490ed1de947362b1813d07b607a28e5c5791dca20dc10083450e25472620780ff0411471e2ba8582904f209c25b51c585fe34ba8e1c0c3227946ee3f18582a33f03147fa51058d8a0d923acc09b006a1d625d0c3f9174143960778eeca1a3160c7bacf750e254026209871c9f631aa48824f318316102c1b04d438cb63e1a697c2d705b602748724d2987c643441994d1b8ace07aa360c6670d821c62688c771106a1c32685c6c30df533ee361871899ab335426345df809e13c42ef4cdf8ae607da66dc3db03d5))) (q (q (ReplayFast.packedGroup 6 0x4c7c84a51fd9076210416591fca1fb101487e4f27828a3c9a9e2c5a90cdd4f0e05d918ca7830c0c1b253bf8a563f8a188c82b0ed20f4c77e83111de94e2e1e9856727163bf29dec40527770f7c21153b987da0fcc63b53b7852a1e42955c40d25554ed630085c4a7670ea41b253b18d224cd29ccc40d0d8a1c9c38e42cb87b64e62050c2cb01411c4632386af0e214ebe12082d4a75b0d6416a53ab8bb608da9d4c69f1f6d4e9e0218236a74b3b9441b90af07723d629d1c27f1e3a20ec3ba8f58a4e71b2c0c99272a743176c155539f8c6212e29cec6910df53f960c98fe4a73719047b253998ed63ba477e83151de9453e0a2914ea72f197c33f53958c06487a18bc3171de94e4e1e98565028a07a2891c567028a448a9c8c79d271f0fb420c4f1d87b6159c3b58ee91e393d661ff8f58a71b01040b4538b8eda1dc43c3883506321c34112863105513c7668d8f1d0e194e263b581e89bc70c5c6f1538784de3ada837c05120dd4e163b6878706314e0e3c38776a703100c20f4f279e4e0c729bfcef50ace20cc3a29094a6fb005c00f808ca6f71a942e25089855a0aa40249088a62b4c547174dbf8092011c1984db195fe4b0464f46699b6236040828dbe8cc7198c3345379866a013419953578af20ffc10051cb87fe472a8d3c3ff234d49de9ab804306610b3e93b82cea6d3034c9ba5277872249da773c4191dce4b0293bd277059f0b3c9b452afa55e31941bc8aeaa4ef49dc9bbc3dd1f654dd632f84c6a6e7116c07f84c2a6e319b4263536f850a02e4051536d8bb6175c19b536b88b6130a9b4c2f105da2fba9b3c64701a60b628a1d14305b14d9629484cf26c711047a1422f82c208bc19b5361a5161c529afc28501454d76110821f05ad4d6e26b81a0a6b3440c1a550d7a27e0ffc2bc90d6a6af0cc42f28234a6ab4c8438a535385fa1a9c35086c88d771c1c35d466b8cca19ac2e24fc5a6923f129a8c4cf0a524d3e2b7844109f54d3641b934d0c8e44fa9a6c3f703ba3b9441b91a7068e034c3c8827905b54d2e2b79334868f0fe42bc91cf068e080290dc70524354d260238049066d4d1e1768c02a60f4c1c16d42899ace357c12b8d5c814302841445345a60600fc00e80d0a2f315cc1f29178a687135c2ac41b9868a06e2951cf0725454d063bb87670375489e86583e503be15cc83087a71dee489c8f252c988164b22853c5e5214e0cc2857c57907fe3b9441b90ae8bcb0cc42f28334a6674d0490b5223a4464cca9a0c77907494cfe14a877ea67b0ccc2f0922e836f1ddc3b381b6a67718c47b2533980d6068299bc15306691c7e203871ea66b14ac7755333984a0b8c5f753318a8a1884380532f9f7a004c7e2532d8cb6481c28784c0a657196c2634efb9df63bd2994c4051dd94c9e2b784b4a64b1a9c35091e89dc31014770532388c61302990c745107d492692491f0a5e314dc37f4f15880a3c52394c33f0f211c7e394871e9d2b4bc474a8d60a63f3c2c20c53178aca4c5a98ec18904154c6e26b8518a63315941e69317827a07a298ac2571c354c2e031806705a94c1e3358ffb05a94876178921c854b0f8c19782a503f14b3e1f18321260d4ac61f18229259d45461f1822925c1332e00d802d02d532862028420859f328493b840305e21024632840f175a0b3c575841119164c7496042cf8726328493b840305e21024632840f175a0ec408182cf15d601e40bc83791bde4ac46b042cfa4ee0bc46508403082245442078c8923c6102480d82cf19162eb42bc89ab135e0fac1d98ccb26161da4772820102ea34c4989860d1a21332e1788ca124ee100c2089151081e3b746448b5719162eb42bc840907d6190484280a51a361da4772820102ea14dc80d81d32626019c665515185e2328493b8403081e2eb42088c8b07d60ec41f1810319124c5406982d3234e1dd43b5930b066208a48a880630122188482e53158cbe0b6274ac27504b63a52986cfc304154c2e09a815716ae4bee1ed8efca2a30cd40eb85450dd631f49789150a4ef0bc490e839124ed4b7e320867ea4ef1fd465c4d3189aa1af435092309a2318e4667c62f0b8932e61738c3899434bec8ae8cb9070e4c2c17893191942191c5d68c65263e32e2650d30b05e232e496f92fb04fe040c16d806d07262bac912930d00f2180c6504cb9a5be0bc498589ab135e4bec66787031a22090465c4d11a5f609fc96f9315199f4b7c178930b135626bc97d8ccf05fa09041218cb9262e08ac8f18d510e6634c2667d30b05e24bec6328ccf0cbe4bec178930b19164c645d683ff0af209fc99082da999f4c2c1788c8b26322eb42bc83ff25be26bc97d827f07c61ccc681932305b6191c3048665263644fc6888179107616b41158aeb24ee0aa45ab8ccf1e454c8e5d6932181a6080c98ec77524ee3b745ab52df85e24c2c97d8f21263a4bec13f92dea63f4c6c0bc839315d54c765d6866d1dc6322a98dcc8b250b0ffc2bc9285227d3bfe71383431c6532866508efea633083c97d4eff9946359c77f826906423572986c3e326064c3298bccb90e0a1c1c2e253158cda40ac30692249a2334447d653138a6e145a985c39126153b8e1ff8ee2a62312fc28b530f9afa09746d1527787b649da986d1b101194c2e78b92faa6130bf41b052fb85e24bec90e5307853e0f12982cf7b00d6) (ReplayFast.packedGroup 6 0x836a35832f1a1e417407d80f50c2e1b6c37286771a5208a4a27820ca8d70cbc378905ca8a75094291851d13f20b9c56354478c82334e6698f8ca877491c76d54378e8e469aa0fc21d045240e4a1d4f23879a07aa52dc22105512196a0f82f1288d0cbe52d83930e5e4bf4069872310ca18c433b946b20c2157c197851b0dce3f14a1c9452865f0e4c0eb81d50982143c37e832f1fa521961c9867d28e218743728f23066e3f140ad943690c7218c28e8864a8e34274a269221097151a684e84b8a8bb51746b252338866183c69885c494b751c433e8a5b28d248cca1a94730dfa1a8426094350866118c8cd5473898210cc8f35435843a3f4a919c6370c7a1b9c6988d0f0982118c8cd9435044648caa38ca5b0e5e51a433b9413237e130430e8617086634c4a3283a72869516e3ec86b894b71cbc97e836d070e1bc4379867d14b6406c7f94a5b8c62516c52d943928df165c7cc4a5b94b651b6291851d13f151ae07f9412a8d303fca33c72f2825519630b861d0dca19dc91782230772333a841c4d7210528165058a0305c22812a31d463163e0ba458c546385de51861718b2ea8bf427419b5053a28a414c848535b8bae176c1994ff380da3fcc95d85110a2e03fc9ad545d84b609d4750545b9c3e097472b54598cee12d42ec844ea8af2da428f8a96a8a7514c2ba85830fc61f947728ee9234e285c50f83cb0e19515651d8a4b05c229b28f6c05123d9514e514917714d908361f180f5245249bc19a816b09b208340b583b300563442a28c9eb0a3e288a868c57521a10ce63748338a89f0f94914833506660874923544d8ae612d28cec3cf234133f606f832919ae33f48ce41ff8aee1d1c0ff544b85c2290aa19c6310cf9296e52d943314c93d5e060802e85ff0bfc7ab50a98bc242a2841c2ff210545d62bb917503fd5126085810f1ac5511e50b82eb283d511698a8e08a88741ac27e832f09f5005600a801302015096a1282f105ce3082a12ca6505ca290a99ed2070826143c7bd5233874e4cf2763c3a70e4136a672b8e1f04c238b26d2cec71da211ec6cc4d53808248cc049410d9c36096c6b04109a82e5092082cda5021236a40828d62821304240868d52a883010c0484da59b7236940898d54a87f15dc8ba8200a87b010c9325209864a4822822c70305fa4112a1dc1cf064e0752a17c15b02963f0a8f6c3e30096013c8f65423a84650baa1cd4391b5204446b15439822a045c6a95437889e12e2a1ac5c526ba00a2a19c3ed232d50c60c685350a254c26035806d2611504e5159412a85f2ddc5c382e3143d504ea098bc705da2902515c2f1145550b61e78418a857190495f542980d6018c0e95427a8520bc4a13542994320b9450f542785ce2e1a66fc0c519bd50965c382df16ed508ea118b7105d2285aa11c2e105de2862a10c57707e23d262c28f490405507e5bb82ed143d50761ba8b84a8373db4101541987f646aaa0bc2e505d62dc28bbc57707e245da515c2e505d628aa6e0c51f14dd1246291807b099612426d9c2e905de2ab26c1cdc11b0604146d9541587b22f1aa09c2e705be28c2a08c571216d503e0779182a81b007c009817085830fec0ee82c0a6f71a7c9bd540b818e3d92a04c40b21c9501e07787eca7b74f6c20382dca7b74f6c65c912714f94f6e62d935927b6501464f8b6b177e31d41b881b721d22bfa9c1c37f15fd4d661c58096836f0bd409d831926b209540db431985ea0f4c09d92c127060c629acc3ff02f24d629edccb914f9496e1ed876b1dd2346c92d80a527b5501620290e4a6b34d6496042c19dca1e2c3c881fd05820d2aa01cf190e19483e29b939c997332e490754019f9e42c40f84cb99972101c16e8cb8a1e715c48794029a7be00a42e252f580c64bd4047412f825e0f1299cc74f26714fe6064815503e10d6e20982dc825f0d6c097538b808602323a7c025003e0402344cf070d121562014c74f00520402345c4bf09490c262f186ac825f04bc3458308a68f15cc0aa93f8a4c71aa48734efd8322018c0ea4db187ce498a65ccc9f059e316c907934707be32e41ca90db1c660dc463a4cb995fe0dfc9a383df197209fc20190db18ea0bd41fc938b16d64fa45df8db11dc605e43bb823b1df94ffe0fc909f054d485e1fe9216a79704ec9e553a588124e920dbc3f90af205e40db8200a7fb0f2418e53fb809a0a9a9fcc0cb03e547260ce91c8a7ef0f3c38653f589aa15629f9c6bd09aa14429f8c6bd0d8e18e29f7c5711eb94fb615a834aa63b3f0c98e802e905b182c41653eb84f60f443bf53e987c2411a963c2f506e64b1a9f3c7750f0a0c729f2c37306394f1600a802502dd3c96792862b27894f8e365852b0df53bf63c7834a862f382418b8efca7c3113425c4f2787a63c9c9c953df804e008408046cd881a1b343308720a77f1b0c9df434d86e60d329eec4070e4e0b729edc631055543061fa90c0a70b0f4c09d938521291b362e286cd0cce1c829eccf1d0f391a3634684d706114e8e20183df27453b9e1ff8ee6a7af0bd418d536187e64d8226cc4d90d1d369e6d381151c554f5636e86e70d1d4f4e8fe87149eb33b9441b8f58a1a71a6c2b1813f21a54f461b98318a71704ec9c553cf8ade4ec677e8ef5026a4ec29e6c76b27254f2e09f8b64a7934e4c78f9112a3fb0f6c8fe53c786fa)) (q (ReplayFast.packedGroup 6 0x1b6c37086e30c3a4d247558c85273e3ad428e859519113aae36d86e10dae1b8c30e85d926923aac1bd8eb51d6311f47584eab9d5632141bd8eac9d571a6c755837b273f0dc49c1c6cb18cd451ea069146a6bf4e0c62d535595f62bfc28e8af4a6931b6c37180968fa31f4429252f38ade13ea744c2651d114b9606382aaa483101492052bf88020e2c20e529b82f20fdca1f4eeb8ad2149c7755231872a1cbc99852058fca47563b58ee91a364694052939ea37f4bec7f88200a37b15d41e783f30b0a1f8c3f287ef106e3ba43d291190e161064357869106da1bf2873c2fd070a439a8d1c1e1198113ae889869b09d546461e981e8a2e701b47b4420587fe0812119c3fd21a1004e1188233002616a47fd481990321ae28a2c38725c93bde0ef8ef699430f84650513b87ca46f287dc3d32321414e07b935e89b30c1c26c46658cca46fa1d6c3bf01be18c41d682ac9a5f4d7469747a98af245ca351c3e721f5027e21487a88053027c8418028864b0c9463d851f15cd0c96291851d15d1027e0149053013d0c861fc8c1481830f34351409f80520494060812301e20e1c378914528de0304014872f024603c41c391450e46105437880eb024a19f404f8f99064a0c84835804923460f142a884b4818300a40609083818e0492829c0ef02453dde7bb896f283224aa7bbccfd07fe0ff44814ccb87de4752060cccb018133f62ba8f770b05333e1f983ef07da307a060c029024a0314014812301d603c409284c10182333c33b86370c7a481474a4ccf886619f430e86e50c2e3da49a48ccf19fa08d49178d31246e0cdc1d7862f19821714015816a9b13362423f8d9e9edf0f643854f5587ae07aa060c3930182332e33a913b19950a369908ed883834d540f540c180520704060424b851a160a0e0c0c720ba190425c82ab0c42502c84e40c1872603042638617005203c40758f6f0c3a19dc6988d0f28ca0eac31785c502970874086d2f3021903061c980290cfa332c07880eb01ca070409281d70182052c1258e94838303ac07883930dce04942cb83371f6e3a540e090529997048c0144a0587264a6a351d31f03d508360a5908282cf157c2c1402982ce19cc32f80290e5e4afca0940299eaa059c328865f0cea19cc351820d0052355439786e70de61b749e182fd140a0f8c6e0926f066a48c40b58f89199613647d68366a46313d49934a058e463e6c32f851b0abe160c3f2923114094f0e26193259e7e3a52918c2fd21da0e9c1b2850909853f1606c94189f3715d42bb8a289eab14dc3514ef387e23e6a431c0d924ad1a8e43186a302ce19cc01484c307c64f0a431c02909860e4c01488631aaa197c33986f10d46116c691945d065e15bc23284bb017648c2431c6f120ba1a8e0b3941f0d463d540ea8ef300523554a238fc510c6130c219850f264a1bf2a23d41f08b612aaa0fc0290cea131a9efc60f0b894cde2bb87690ed63b943f2924d8406043c2c24ccf8446333a351cf5500521cbc0b386730cea197c328924d0d52432c7b1856f23121f7425a8449235e130c25d86a3105949366aa9337065e35947268e57091a28cca258a649f8b359471682771cad333e1dc8301199d0cbea36832e9eab1cbc7e2872f070e00a48a194129b733d542884d55a892355408b8db8841b49340b3820d00521bcc26183e30ce64f0e52d8433264a34a41158d3123d1493601484c302ce19d49e18029041a0f8c3398a5b08664c9492653c38052130c3748029041a059c1f1867314b610cc6e08eed04160ecc9e182aca66f116c94c52a58d4e08ac2f44d118b8a0a0c6884cbd8a76188465e524d8dfa143c105523387ae07a2880c51d14cd3fce640851d190d3ede1d883a70665066688081991edd1a8e01380d0841b00a4994820f2825059e263802982ce19cc32f86570ca208347f992330d463edc694822b1a6200a27dbc6a30ce61b7c993844900520c047db5233841a059c7f980fb01ea19d43fb8e9524631aa433983e314b61b7c379856f264e11243ee918923d248a47db4ff38e5e3fca6bbc25104ce35da8e2c54f09693fce7f981670cea44ee3fb8e9494b7087452d4ff382ce12fc32f867507261bcc3fb929928a65172351c6ab0d4600a27e2c65f2825334e2a284aa841b059c32f946682cf08347e28ff302ce19048f1827f0d52421481a8d29019a185c36d821d0ade462468891c51f6d059e7e286411f8a059c1f18cd29f8b3fcc10686a9227603f48658fc503b215bc25b84bb086214ac33b8f6323ce33041db935ca40b087c919513b9fe60834354816721963f1400a856f096e12ec2188677240a13d489d8336a40b4f7c8f38f6282cf3fcc10686a9240a343c1f1923106660cdc1118167254948c61f180fb01ea08741148fc324524cda902c20d0d523fcc8658fc501f603d40f08d0f0ade12dc413844b198248a41d7922ea3db0f949024ff38de24174378867d0de60e1c1c9820d0d521f7431e863722763e6410f92331fe50bfe26982fe9d77121c75d4dc1819a47b425c432f9b8227da106c32f041a48c482e839307c61b9433b86ef249a34a40ea81d7043a01ac0a58f8d1a1e40b2918c20d065e03d482e83930dca19dc3778d0f283e34a2106c32f20ba0834a35832f07c64bf430b861d0db61b9433b8d29043a08a4a23827f28b2153c9188d0f1a21) (q (ReplayFast.packedGroup 6 0x2046348813524a51ff628d87fc901f1c0c78347fd8ffa10cc3e3856b137e15d44e384c10cb6270a3fec56708621f1c2b589bf240a160a3e3c431231212dc31887b3814a1ebe93c91a486a315dc2ba9199122a4cb44e3434f86a20d3a3bec067202913962728f1b062a1eba309c3e1218d13ce2798e571c9a11cc72244e189c2373426f8dd689c3138c2708e3c8c17395c1398e2c8b4f14fc2804569818e41aa279c4f31c9e11dc72144f3891211c4723446f8ad2163a1a1c26904ca38ba057c051004a46dc8514025804a33c202bd06f0d524272012c36920de41ac02883af077a00940578057093e13cc27a83350396024c04a8063018e048202bc3691d5e015c30587fa80af0d0c05780570c260da47b1906e88a30f6c78691a4868702bc01283690bce15442aa84250f6502be1b485e7004a3e7426083690bce00947cf8f9d1d5e1554302851080af00941b48057094233e202bc0251d960da48378051213a02bc1a1815f00ad0d0e1d783bd0d520cd2057c369213a009476585e700a21554212804d2052072c02bcfa5012500961b4802500ae0d0c05783691d5e3514301825b1a390d0e13a805786d200942f3821d0efa32ca012c4510e0e0da421887050bce0d0c1b48eaf0b4e11bc08b805706d23abc2f580250f8d11be228846f1975169e13a85a68ff7181426047b3809a13fa2e3c1cb012510e621c8f370ffa171a3d5c06520f11cde12e8cdc88df17f426043439f5a1302000c7fd0ff63cdc3d98000847f188490c42398f563c6a118d37d02dd01360269096804b08c4237906f08ce42740128239047e3fb41a1446f804a08e46758ca308de33921b4c551096e165c25a4343868632cc69e848b1a810d0e1a18cb508e232da1a1c47508f2352211fc3af0aa20ef42aa86a9237213fa118ccf9047200947d48cb508f634f2012c02500c608e42614025808608e42338093004a10c42d7823708ce0ebc1de83691d6a0d0c3758d451a7611a46a5402588ce010c04983af077a009439b880f20dd00962338043012208fc012809304720ebc1de821d06d207240e58811221a429c11848118aa212da11fc04308ce0ef42aa821d005e08fc39bc4670086024c11c85510aaa0da48378fb121390da61b487371a8211a46a4473788fa11ac69e43699a6634d42388d38847f0da40e48132847308fc67284670e6e32ac765804300d2024c6a684330e0e0f0c1d78551077a155410e85e720de3abc7ce8ebf105a181c0af880f09fe109411c848904ba3482407c4f306851cde11f8d4d04ea34ec057cd4d043a179c75f825b1a49002e40788110e6e1d4400580ae9957087411f8cb10bce1df675f8cab1a9a097465d45a784ba32aa1a1c1c903960cd211fcecb08fe121c21b8467076e0ef465a8343008601a4049836903963b0c69582611a3d085e10b86850692169c3be823e9d9733e46a6c21d0bb63532761d1a920353afe383870508664f7a6a7c55f23793536383870508664ed21a1c3431a7211fc6a443438906122469a423987820edc16b83bd06c6353c68f8d2b1a9a0d0c15e8c1d20ba3d8c11c4eb98d8e144275aceb508e611fc6994eb59a7a11b469a4eb18a661442757c7070e0a087421885e70b8910e62e684df08713ab603394409d571cbc1c893809d3b0f840f844578bee1ae221ec05f08b1000623485cf08ae000421e4e9b8bfa19d43114e8594720bac5354263851209bc1318e069b2f0ee49d646d7a38e3df49c745ff8dae17fc3114d8d8f3a1e8c68cc76b1dd21f6c68bc1731de932fe0bc8f8106e64d02281c0650082140a370c6e10db632fc74280451a32409468b4d198db63a0c65f8e85008a1b8c0288cc49a2f345c68c8e9b1d9d346623c848b1d95345e6d08d9d08e2365a662d2e704be094c6ba4cbf8dc21b6c68b8cbf198a36346d0847d1b393316662848b090a3afa662cec309023b4a65fc6db0dc2345c74e8cbf04e23a0a65fc6db1b2e1b6c65f8cc51a3235f274ece9d08e211e46ce4e9d9b423a6e23a8ed29d13031425c4d179a2e3a1637086db1cbe390423e8e549a2f1b5c2ff84670c46113c7448e851a2e1904a054d178db6345c7414e858db6418c41c8e9d1a3309647414d17a156099468c8d1719923a12744c6db1d6211c472a4e838db61b8c71947b180721ec48104d958e8a3b6236bd3490c3a187c75686d718fe0dd478946d78db617647208ead0dc6176c36b8eab246e0cdc30f85b10b5e3abc744846b090a137c7418d951ae6094c365901b1af53a0e75a806700d23a6c1298e829d6b01040488d53016a442a744cead0db61b842ed8e889d631b6c3708e5e9d5f176c30e93491d563ab47578eb1140a0dd43658c709d631b8c2ed861d26923aac7568eaf06ea3ac417e926f07020bac55d4eb187022b8a757cc85140a2bb41bc93829d5b3abc36d86d70dc61764370861f0c3a4d2475a8c7f1d5a32449698eb89d5f1b8c36d85d90dc23ac2756c6e10bb23aac83d86d70dc6176c19b8165140a1b6c30f861d1d6a3ab41e78337026a3abc5b08f13271e3c2c97d4f138d9631ba757c46b090a3abc7898d849d5718749a48eab18924e7c37085d90c3a187c7558c510db61b8c758539f86ea1b2c6204eab8db61b5c371861f0c3a17542ec93491d5631fc1bd932719221a6c75c4eab9d5617642ea93269d633ad47588eac9d57) (ReplayFast.packedGroup 6 0x2e5470ad3c91765373630192d69b7f19dc32245e38bc61bf26bbc5670181349613482511a490da601283c1075e0a9c25983689ae719cc7924d679ace33e41348cd9804a33626b3c6f11a0935260968f09074e3b6a262ccd10a1e13126a0c3f1079a158499b81ea8bbf12ec2ef84b69a1f006c204827f05fa3c0492a81e5075a36fc0179309275d33161dc83ab066132ee00d80b51ead207600d80bd10390ca66f78d61034a372a0ecc01b0652076265acc010a3e2af2651cca31ace096c7104ca384ea09746af49c7870a421a4dcc36d274925be076918492b715848e38f7d11f5256682187e492970f241be841892730e1c857492f881e42ea481d177057e33f247dc3cd0f8d234620088d091ef0e0c7b048e588063c8246ec0c3054d16f695c85bd04ea3a3246bc3d7262d23461c19090918709dc1368d748ff31fe41329314917b1cbc31086fe91731bbc73848a583ba0ffc9994879998a38ca42ac6210d01212e1f083888f631cbc33f46718b9e1ec200dc01b1a1d0da61e08ca2847f35dc706401b847e0da400d45bd84ce09441348d78886b150c47844338e5e184a218c0ed0fd5107e1ee8d4086a33a3412e8e7c847f08fc21a843106a222942b9944d096e19cc76a82690b2e38321a8c351086a16f465d8575047e191c218855f1ef216141cc83f307f21f9446b88d11dd21c34318932711ca1cbc1c5841e847f10c433884b5289a08fc1a884350b7a23dc323843312b6130c45c855b81a6435a11fc4350b7a32ec2ad84350c8e212c265835111ba08fc32f851b19ca230a407c3df21f919c649c8cb5086a19c432086310b7a191c2198431117a35cc42a88790abe132c4e384a50cbe146c4078f7690ab240c41f877910763ba421a855f0e1a0f6447d8855242e197c49749038aea10d4323913f0e2a0ff432f8902917b23dc45e88b90abe0f64a01913e927310d43188641196a352433993e91296157c49c870c929710d43188641196a352433993e90b7a20ac41b8959129626e4170928312dd256621a86470aea1c541f983fd0cbe256249cc3cf07b224e26a4c4350b7a191c47b88bd0aea157c1ec865f0e1a230c41583fd21fd328e01282a893c30ffc67e49cda2d23b124d7c3d7053607aa465c02507820ebc1544435919610d24c1c3e10839258e07687ec9287157c94d48eb880e23aa425c351109523ae3939128914b10c4338944c90db3df420c482d9d1e0944754471b881a0e2c36293b321b517061bc822705ea4e122dec433105916de01290708b5f1aa429f91f280373734436801b05e226ba0b7c521005b01fc0de4023a2421c6a00dc35111d60f842de85b70b5e00b400d85c11c52278471d89431306229401180c3282205bc0f848a5872a2782011c86d06a223ac1f081df0b6e008c00d88a5011a01e4651825105ce357c4b18d491ff5260e2db85bd0b8216bc71d8943003638a411b835111d6008c4c191dd2822229471b886c9307260c2d785c1139a1ab434d8e149c770d4447582ed224e21b271bc08d00f235724f0c7f513c138a686f89e09b9b0d444758d73886215cc06284b69a9b03148f64d4b8c42024a6a4c27f069d35162b980c503f135061c190569a430f746904d3d8826460269dc57322a534e617e840d220911ee7148d6108f638ba69ace7b04b635ca699c08b03ad34ae78581e89a430bf41c183349a3f0f3c9594d1d85fa0e0c200836099d7101489b4ce99e66161a672c3fd19f93376381855899770d4447b4cb79056444a465c5bd0b5e10c4465944c99671f94656cee92225279e2069144938705d42c4492b8aea4462478c56b0b1d232e76e8644901f24ac06c896e8f9309a41288ea08b23100c7d3456d8ada1642388c7331cbd162e1ef901c8aa71f24274443d8bee10f220fc401083e0f7488988ca886b0d4447843698ad60d442c585530e223e4c2c588dd0ada203c2de85b7086610c421a855906d2336426084c30cde0b441288cdc8e23162c1a891170ada3f2446e455383be23742a98f928b1710cc21887111386162c6568ce908d2279a4e1c43319d611b42348cbb19f1162e4e18711086a32cc2c58558996710cc65b8cbb09e5270e38884331c9632cc23589e71cbd1c463888433086233947208e3519c611c44e18e3886a30d442188cb51c6d0d461a88cb5197634742368e4e9a3b0d442198cb51976391c72584831c8a10cc37982731c5132ee2198e431caa1c4423586ef1c9932d61a88433086232cc65a86ef196e38d42388e38996f11f42348e44996b10cc2188cb51c6a11cc71d4cb588d211fc7234cb3886610c472084691c95245648a92fa9963086410d877e99570f7475549e799de33c44e18e5493ab04d497d4711886238da1a8c71106a1270e2c58f0692b710cc4ad49bf8eda1f2c274495b81de130a388c5330e211ff61ee84228e2310cc21884a50c421c423e3c3f308311c4638887c70b7a16dc2d785c124591c4621887fd240a1c423fec435086614442ba84310ff91c4621984350e22144421884330ffb129431086c313cd1c4621887fd12b61c443b58ee923f64bea4adc4310866129431089d48ffb1c441ed876b1dd2345a388c83b086a3f7438892fc86a310cc3fe87c7137e32ac4e1883b0982191c32d865f138e256c1a883fd0e2932ae21891d4922b3c7c8d2482d8cb613023e3c56b0f8d))))) (q (q (q (ReplayFast.packedGroup 6 0x87c10e8f990042006404981c7043a1bd431084a11af622a44c28501228a098a20dc027194a106c8744ca581a219141108223078a087414c8cd681a3009c11080210056088c068838f21660f744418933078a078447c81a11949034601380d108461cbc4a241c7803200ac0e381689953087c10e882c81a3106c1f08019005643a40b48dc51bb5009e01387f51289009e0a5841d07c20f7432280970e5e087410f87f90c6216e42d880190056009c31184a10972034404581691152261470388ec829719140a58ca9012e0f841ee8de1043e087469a86ed04a9381e09d8d7a9bc337848748dc5043a381a6f0c691003200ac10e90e902d237847e889309bc3087414c8de09c0f0a6470c4d7b8532371a654c4230297087c1108223043a052c65483c48297106c10f814a9a6b35ec69a4dbf81da0b526afce7504ba3a1a6a5c21f043a352a1a8c21f043a0d426a5ce8b04ba39ea322c21d043e3e646df85bf0b62087c00c802104a209941338d5f1c36388c1ca8d4b0c8936fe10e821f1f3216fc2d880190042381c709825b0c8a36fc6ae862121d2024a8cdc22104460f7c52d919980620f126bdc26704a235ea710c88d028a21ea708c3df0c82296a144c221043a031c15342638276238212ac2630512388412a8e10862f1dac77482cb062d46361b79188903f087c111881e8c530dd44b8427d8c5209f28c4d25b27213bbe3b58ee91ddd46161f883f3124d45a610f822308160674365836aa2cb0fcc8a9ce032225451609e813f118d06de1bf81b6a22f0dc41bd898ea223064c80b510d87a64f1a7ddc5110a261abc0ba8fba9c0720d43d2894a9bcf087c11186cb06c537164988883027622ea6c0ce0904a2386a1a6c2f50699356e32e87209aaf3afc3f641ab8356356c70181af1b8906ae6c08d570356379a6c0c1a7034a3602750c2db1d420b52853d01b11c941e616d935d1d7d3db67b68200a0e3158c3c04c798e4a202a633c3f307de31e44b18c1c884f41c460e842705ca319a838d07107ce2f9c21382eb18cd41c62138c67041e2e948388c4107920dec8d0879d1dd2429c7e18c75221a29841078ba5084e319c8388c4106f60f248d087a30fb603c483c85230986116c63750799f8631d41078ba50aee059a838cfc318ea4434530820f174a109c63383f101e241c489e91ed15c631c42ae851f05d62f9c8878c7920f233f2886c42705e2319a882c4cb0b0d43fe077820aa1fb103c0768208a0e33b7483880c514c141e63239142a0e3109c63382ef17cd3f0e29788f08b2747643cd44278ae643fc83c8ba50b2631d47958427099631bc87e80cf18f24bf45f3866d05c63072213d079174a164c63a857720e21f8c7728837084e41e45d2872718f23f0c1768be68b271cc4213c4270b2631d2213c42721ff449c5304427a0f22e942bb842720e21f8c41b8ee510c630747a08c790d134ad48d34427a0f22e940ef899d224e29842b990fd18f21c0c20384270cce3d0438e8661183a1a241718827019e2f9a87ec3ff0aee132c63790c7a18e080c867c0d326d5431e3bc883f227e42ee32392fca14f2b8c88981f518e1428e2998fdca12f038400d5079880a0f844ce907918e241ee77693051d5141e68ed83e1133a136c3d38ef71f4941c62af8584a0af135c0ca85148b1b14542a7858ca0a315d42ae87438e86444a821c45b0a2540fe1c981d08e571cac203871c9a570f3469588faa0731dac77493b0a05b13fc8da84faa0433b942c4501d892a1bf280ac3f31f930f242b393c69f87469c90b90cf227d3c0e3b58ee925f63c0c3854fb587e643427c7c6670cc21712042c089010a00ba236c6cb03264c4a21fc5f10b9611b430a4039807210fa3afc09d008e006a364ceed074e07da2d9c5b3070e0bf42da85a90d9118ae83590a90971181e13f8f21074e0aa2277c62b0c0e171217dcf8f09de1ab2094c129067e0bec3af81809f5b15742c14759a5f61d6468d4fa9888a032c25b4fa78a5e40fa777cd1b234a029431891e0865b198426342a180920a8419691648037006c7774fa5803649027cfc01b2875344600d8d109f27006c9144f7d803650ba6a9c01b1aa53dde00d92469eaf006c9bd4f4780364c7278fc01b20713c6600d91e69e27006c9f846cd80361b32786c01b26193c2e00d93528cd7006c33546638036198a784c01b244d3c1e00d91e89dcf006c9804ecf80364a5a765c01b20593b0e00d8fc29d7f006c91a4eb580364142757c01b24713aae00d929c9d53006c8eb4d2f803634ba750c01b236518e600d86388d93006c36446538036194a747c01b2319053600d814c9c8f006c8cd4e3d80363d1a35bc01b0d6d38ee00d910c9acf006c8884d0d80363ed266cc01b1f59171600d85c4805f006c017400b80161a72038c071040e0d747a7424b8abe15d412544eb8ac613aa01ecf370079329e66c8269194d33e678c91ce995f0dbc9c74ca799f2359c0128d0d195e09946534d0d804a099c1388d0c99f333e46b38d05004a0ebc1de8e3b0dca0cca71dcd051ace33e471d86ef00ca1b941d785510aaa391c2ec8045089e38f427f4e47876e0ebc20e85510e06391c39986770969391e2a8858e9c77341472386db1c75391e3778d049c8b0ddc7734e3d837e3f2c66f808e9c77155428a4dbf8baa36fa71bcb6318a64f246494e29961e) (ReplayFast.packedGroup 6 0x87c11082d705aa191c2ad4629a3a2469a1a8c21f06a2170e12882691d4d16c61b782f527f90d8610f822106c1164e88b862912e5163e17882ed126914e61c692728447088c4b9436188221a620a5c40321e23c5c8cd86f102950c5e1ed88ba83430084111821f003200ac10e81a1034604ec0b48dc704a237220d0d1690446068401083cd043a14e48c2858f062e1e741b0458fa30a14ac26783cd06da0e3420c887f0b2622ba29cd3bf081a05d40c98de710fe0db41f8894e86c30f341bd8418844706847e1802112fe088c1b087691dca45a4267852b0d9624144e1851486c3088c1e68ed9279e087c47f882b1dca20d44469169120a14e40d38588844725c41ba83cd271e1e742b79038834316c42e186ad0042163c015801902e2211c4bd82230342223476c876b0f3a1f9468f826312e215dc8b4890484470f341b08905044625c41f6887b1db21dac3ce88bb86ea106243dc361120a088c4b883ed079a21ec42a84e312b634f44c4489da622481a43dc361120a088c3144361879a087c10e83f10aee363420c836d04b2099417583751cf63774498897109c60d82423c02b003205c49e4884710f5088e10f8223071a3cc243dc561113a44341f883ed123245a44ca4847908e0dec43d837b043a0944704487b843e08747398de31d2d211e9e48561079a076c10e836d071a26541f6938f05ea1144060879b0f220a548c4893c8b1f16c42e186ad005600640b88fc30042087c10e897f13921a6c0a28ddf1bca37b41bd82571bd21bc46f5441b8d22106a047c3e3011d14e61e687a50ee2468497d887f02762412198c5430b29023e111821d066620441984021905a21ec01088ed011e239c7eb88f30a7223342c7851b0a46147c46c88e1099e1b2c7ee458f87e6157c1e78221043a471c12587ef117618c43d28edf1296231a29cc5750abe0f3c1bb8d1f0dae1e6c28d85230a3e20dc46c88e12232133c3578fdc811f15ac2d880190b1e14e42a0844f1e72031c45d407f8f363b9441b8796804323b4416807f00320084046821f043a095203fc82d108e21ec00c80210dea188446c808f00fe35947e3852311cd211e10f8019004208744238621011e0432423c01900420234a1a482d92d624fc466882d119a087c10e83751d065112416c84711c20e4c36c86df105a231a4b5c93f119a25ac423c3cf108d22fe403864c908f087450288c706de3f0c47383ed043e0bc41728847117e0af445a85771eda10640ba879b1dca20dc9df879711e526161b78977879e47fc385496b8b62170c4b586ad072625dc372821f043a1fe24bbc93f119a25ac2d885c30d5a0e4c10f8eff1ce125ae4708223043a25ac41688c7072625da416c21f043a1a6c416496b91c2087c4b583930de2231c34d8d4b04a209a4752496b92d6238449f88cd082e26147e188c711ce1ccc1b7869b2456236428e85371d652616111821d12ef0ccc1f188ba92d7238410e89770d221a6c46383931f6e25ac16e49778b62170c4bb86ad0726087c10e896b130a266674082511d31261649f8375119925de654896b8e4623b24a7c5771ed90d862af83f1043e088c2c1943f0fca05d4774836127ee0e9c3188a5a927f087c47fc38d222122ee17588ba873b454c1ce90d291270bd486948898aee3e02441c55f2559215677d841890870f3498f93188f2f469c9b3913e8f1b15dc2b0841901821e6c0528ee50406034c08f46998cba0b5a20dc1351dd50af610f8221081e36fa14cc5750e29098e28f8fac83430684710889c83434514131897a804f06841c88097004e0e9c0d08223043a0e44199821f0dca1fe20d0c1a1004e100c203840507d63f0c14c82bd128e24c447c892d127e0f5417a81dd0af2157c385882b106e1e4415c8714857b0f6414c8fc30342009c20182df129e257c17a822706e244b40e34299804e100c200893305be25420e3c55f1edd068620d80270806100420383eb0f1a071c0ee8577034226244a3899f12d60f5413d82f50efe1dd48748f81115d084e2bb88628343071c3c68027042643a4200840312a21014010802b034222240bc8dfc8427106c0e385770f1a157c0138401080a0fac10980210056224c389913f0d0a17cc323864910aa1a6487481a10532210ca2d87d685330f5417a81dd043e087415e82b91cfa38043cb8179106a220c14c870c90ab071c3c6841b0abe009c2008971130a43a442a888d12ee2286291929a9127071c3c6841b004e100441f8779112625c487492c11119224e41f8779242e20ec3b580270802228442d90e91126449c87d88cc914320fc3bc883b03ba009c1f582f527d643a49608882838f1e3420d855f004e100c2008407080a0fac10f821d11f22414493890911fe0f642ba82f504f6248c450882b0e1a18c40e3871510764fac14c8d14914320dc3c88715057a349a3c6c72f130a1cbc34d89d1004e1cde1db83b51981106e7e180270806100420283eb0b7e16e42d885c3127e24744cc895f12fe1a6c4e4841b0e5e48b220dc27b05ea0f540ee87910ed24fac3c6841b11ce4774450817906e6191611e834a8837159c84a90e91141071e323867e804f009c1d78423038e034637880d0838f009c1d7841c8297087c10e87371a4a344a068c21f043a3e62013c21f043a19140a5802701a232941ee83e10836071c3768f98838f)) (q (ReplayFast.packedGroup 6 0x392424d8093071a406213bcdfb00b200cc71f8cff1152385c2e9860325ae0cf4033803d1bb211a404f8e5d0946171c67f88a9037e385a133ccff1152385c7f781bf84ca38c204cc0991c6102be3768e6c807b00f404cc6f11ce101c61388e3080a31b94738403d9c6200f41388d6a807b087c03380411ed20acc01e850302561eac233849b005e040c0718e49013236ec02d900f08a900f60338f690c064b5c2048cff1152385c6fd908706ca0144233849b1c92017c0198e3f08aa00f43da40518082087c033860325ae0c0c01783b91ed2102467f8d011072024c7f286b7221500ce13b803300a239847f682671ad61284281851680a31edc0198051213e39b2028c05108ce09dc72485f100e237ec82c87bb0ffe1722038c5e704ce35ac028846704ee39242f88033009e33fc680812b00ca06fc7af8099015e38940468235046e42840818d0d06460f141ae8071241a36ec1599010815f00cc13080af1c6109de1338d6b19fe3404664849700a23982133c03304ea39841338e17213238c467f804f04ee37ec466849f84be389213bc03304ea39847f681750a2e09d473082671c2e33fc68088d284af094470b40518066014471880af1c2e09bc12b8d6b0efa3892057c5e700990146019804f04ee09b41308d6b1c2e389447f85e7213a057c11b4033806639842b48e170dd61d2c72485f100a2397423b84530f761ffc2e48e6d084a09cc7184051815e36ec37580630ad2385c2f38051093e408a499c27312651d2e37585690e96385a375c6eb1ad51ede1348e16815f02bc70b8569806609a473040af8bce014406980331cc233fc3758d6b126a019c05785b71c92182402d8e690ad2119c81790030f6e36ac404859723be39922b4cead0ad2048249ac0331cc20974712474b8bce33fc6808cc68dd700cc24ec2751cc100ce0198e491a0233fc6648d6b11a6099c70b40339ca61bac6dd805b0bb237640878935127a119c250849d1ad6397401981b10e96020249ad0490dd71bac031806d126a35aa49ece9b1ce124ce2e38e3091a71254660909c8dd71bac70b89331ad633fc469893584b63892499ccff11a6389402884a1012621fc1c9893184b238c2496c6a90df51bae1288e250dd624b413390651ad524b625082671ad5249e3fb8e688dd703c48b9443f8dd639b2000c001087d1afe35f830506c9248e2688f5a923b0de40b7491983be133c80390f28dc31bec37087009213133c8ca4905824e0d140d3818091ff010c81848f987e615d49e948f7855623ce83784b891db04d46ca883291cf1b2c7f2475b8e4614fc3ad838d0d8a193c32a8f570df506a61e6879b0f3a3b943b58589035207a2434c38710d11a8e8e186a291c315cc7d448dd87ba33aa38dc7270e3523661d88d9683331fdc0cc48d3804a426a466c025211d231e01290728f5701043d548bb8822356a45ac40111ed22be1c38d38840b15e4102431387660c4a454c0252101109e2138b4e911b1c947c1487f8bb64e9a43dc63b23ed21d61ed93b090e30784951486d87ce4ffa434c4091e15215e1f28f9e833318240cc48539e0e344218cc373063121361ed914e908f0094967482d870e3aaa34cc53f1f6119ce01292088c0f0e4c931458f87ee4b1a189c3c11d5d0c3666084c303ca078c2328cbb005e112c7cb42d5899e14a482142b5a74a1e6a144c79b1295088e6538cc083433dec84b87ec811f281483585ae80ff21b42c1402b818e4a52010c58f00420f7c110821d054e033c110821d07be0a9c0528a5b0c621ebc70888ec804300ac2c78221043a01fc52d82ab1dbe0f9c010895505aa087497240218446023c17480c71f86008410e8869105a214a047cfc30042087415a407f8056163c03f8631044208741448607108e00847e1808f12be1ebc05282a707c60684111408f84420874423808e85130a244b382e910e10a2610e8221108e0a2401083e3044620b442642b592be068641681a112a1023e1f78021079a076c318821f043a4694228882b10660db43a2808f25f6088c18683130f220ad415c8e7d0ce639e2303c2e505e2215a16ac2e710bd01fe34c858e8057163c015807f043e088410e86990c0e296c15583a707ce029416a88d31a361da433680ff097e26d43d4890c8d3319044d8407f8296163a015c58f0442087403f869900560db40f3808f082e0dec111402b90ea00ac1d383eb14b618c4228402b90ea079c20b821f0442087416b865f0ace00ac31891a510661d1468d80a5054e0f8c1119095115100ae110821f05ae079c20b8fc3003200ac10e82ab1dbe02940b482231a361dc441a8ef50d22456c7e848758442087434cc699004101fe03f858e90b710441e248538342216a426cfc313ba06844ce482d879a463234cc3e7259901fe11082f10d3221c41b08875079e01fc7a6884c8d33088410e88470d320f344164699843a088442382bd0d3222d449183611f864614493925b123a20ec3ce857522320c5c20c86af12120db440f4699843a0884423910f00fe087434c88f32342496c3ce484787ce237234cc21f043a0dd412c826506f6267c6848d071e02262203fc21f043a156c03f83a708120db41ba825904ca296c3fc899d0cee39f22c7c21f004e24d42c782e510a6251449682bd06c223e44a383cf0ab601fc2048375126501fe03f91a08ab7) (q (ReplayFast.packedGroup 6 0x152c3ed82628b6738b41a28df68b2f15d42bb8bbc8b2715cc13b8593076e0ebc7bd801b1db5164e0ef8d490ab115fe8e6851f19d115a61b891248ab7028c7c945038a06156c547814515e1156e09d813f16b9140e59e8ad1027a3132277c68f0233153c25d403b82324c0a00cc0190075139600c875a861b006418641a180320682270c0190ebd021600c808489bf006427744a380323e3a250c0191aad127e00c85b2893b006483d449b8032343a24cc0191039121e00c8cba8037006400d447f80323e92234c01910ad10fe00c8852887300647be44258032354a1dfc0191eed0d8600c8f5686bb00647a3435980323c7a1a8c0191e310d3e00c8f1286930064366433b80323c32191c01910d10b3600c866a858f006433142bd80323c22158c0191e0d0a8e00c8ee6853f00647674297803221c2143c0191d9509de00c8ec284af006475f424d803220b211cc0191d51088600c8638843f0064329421d80323a3a0a6c0190299052e00c8e4681a3006471e402f803238ea013c0190b89008601780198032034400c821f043a1fe40108675004e095c4d840278032087c10e87f9004219d42df85b9004e1c9c0a5866e8043087c110823905ae008211cc021043e08743fc80190dca3edc11c881f0806164c6c04239843e08743fc86db00310086010824d0516009a0dfc1f1074e3dea00cc1bf043e087400c823904cf09641328e7c8473087c10e89988033093412b82671356157c01082ed1362217c1b082bd136a243400c898f0812156a00cc351004226c431089a306da3a0c10f8019043a09dc0d18239044e3a4473e834904b637fc1588d7484ef228444b426784ae0d4437a8fc713610936126825785d60082126c95505be008211cc897072625ca111d351044506fe0df802683970e9c66f41bf851600820d7c3e519bd069676289cd1daa121c6ce412b818a15cc07786c8815f031495e409f8a5e3f1a03ac55f0afe444a02fc4cf0a4e1452028c4cf0a563f8c8128512807b197c04c8051007a03c402f403d899e14ac16c8075203600f4877407585b214ac36584091fc60b6c7b588d907560efc1e080748133133c29584631d71024e65186f11ada096c7134075850e4ea475a8f570c3a1bf202fc4cf0a56017c3658fdd194e01d4163852b00be1b2c7f1835906a6133c28884630812014403887f5013240d4049919881334ea430e80990b8a0f140188664813318742e288530cca0fa433b892c812740d437e8f630bba1a7c42983e880eb14ac267805f0d961444204865f05ae1d541e08cc080bf197c02f8075076e0f0416b4081879e391203ac65f00be33043aa84c080e3077c9f7405f899e14ac80d8eb9243d014632f873726b900f680d8db880730d741ac83c4806f017c6b1803700ea096c70e403780be358c01b90991ba200f472681b119de33c446980390a02138412d8e1d118e3cd402481cf024a50e44fc403780be00da01ec6ef1ca900e602f86ed006f358c1388e2a8067049c02c8734800b016404d87388003001473080331c7e000423f8e52800300dc0008d6a806f001424e4001800a39843db80011cca00e47128067006e39a40028e6119fe34042cb85e1008642a46d582370b6e0a8c14f82730c1e38c47248847069e400c90682cd1b7500de0028e6119fe340413a825d04d209cc6b58e251c2e38c402182a3049900060028e61006638fc13a825d04d209cc6b58e251c2e38c40008dab1e7619c44938dba80031094736803d000a39840198e3f19fe340483a824d1cd217b40008e49093200da000ce53000a39842f68033000238fa01ec0051cc200f413a8d6a807b001473087b7007a00e47128067000a39840218273126638c41588516807b00e47128067000a398401e82691266010c70b403d9cba00f401c8e2500ce087c0198e3f000a39842e58cff1a02406c691833d0812024c04881931fca271c0788dfb0a2a36ec02c84d7013e00bc6ec86b720a500f60028e6100861eda01dc0410a0600bc09685148073001412e8e60806f10e472e4005800a389412b80391cba1bd401b8d6b007239748468dfb00a2376409380331c7e00ec01e8e31034e139421f4051800a389484c8930807300dc6b5805f1c9242ac10e803d000a38940198e3f0a3601446ec909f1cda145c2e884df0bf6019409587ab0f6a38ec79b803880a3014401e80331c7e01c47188e6d0ba23ca2038c0371ad6017c724803d000a38940198e3f084a01c201cc0391b5501c611c8e6c80bf21fc85585db043a180424d86231a62214a01ec0331c7e22e472e847d1ca500de04c849f000b00146b58e53007a00dc03840558a8a075a01ece53022e35aa01bc0051ad63fbc6fd8055006638fc2408037007a376401d80810e923cdc78d80ae806f00146b5803d1bb206bc0d28e311fde37ea002c0331c7e00f46ec803b19fe22a470b805f000a36ec6d58e53006638fc14b91ad02421d4413287ad1c6200dc19d847d1cb9001602f8dab19fe22a470b80671ed2180c96b803d1bb2394c14b80331c7e04540028e490936407c7f280f104ce39740e581be84cf11f4417405f806638fc67f88a91c2e174c0338f690c064b5c204833d007a376401f82670fee0b1c08c8d2f20c620e40468e4908ce128c0c28e5d1bf6017c04f42679b7600fc033860325ae00f4729826704ee) (ReplayFast.packedGroup 6 0x347c1b686b9103620242a98d3b09d1154e2cf85a105d21932274c4e90e6a2172068c0d10aa626a2068c5710abe1eac2ba8429085e10ac21690550b060e6c3f287e91dd21efc38586910aa6243c9a889a50922218406280d10d91154e2af842f085a15d482a839b0b061f94774870b0fde1e941cf90d10b46167c2cd882f1a3e3fe434e44e987e621644a58844852710a4217855d09d106ee214842f0aba154c7d640e7839607ec7e1870f0376039c45188771f864774296871081cf3f0c073829313020dcc434899b0eaa272a149c0e71f860f9416790cb10d6272c149838113590a4e2b1836d1f863ecc4b083fd280a247c0ee85790c72069c14941bb9f86039c0dd8785123e15e487588a30f5a266c200872f1e791eb60ee8fc3085e10b47c083730eea260483890cb13951e161b6872f194106ee7e180e7135a06ec48f87651302461c4cd83771052228a3b2cfc306fa0dbc4518ef1133506ee7e180e7085e10b40ee85790eca034c8d381bb0ee91d962bc81dd1f86039c217842d098e191c89f883b037741c44e581bb10d60bbca15894083773f0c8cf80c5114647b443940e79f8606ec48f857901ce26b48ce83cf0e931e6c9b08ee50e13191c94791a68a931abc2dc40e79f8606ec48f857903ba152445191dd01ce0e3c29b8e2c8a933f0c0dd891f0e12272c2a4813f13020b3c893886a8e133ee47e181350376247c2bc8549139605944c08cbf1336077c295838b1a5a33022dbccc10e0a329c8fa814b0a52110430c45498af20774149c42f085a158c845854883773f0c14981350b6e26b48ed8405093a228c7bd89cb02ea15243b281ba8b6f0fcc14981351f860f3c20c879d0f3e13e43b385491396056445181bb02ea14ac2db90ee8a9310a421787ac85273f0c14989cb0ac61d2482f898088ff10a42159329080a3a7404e8f7b08fe012c71c85091c690a4e7e18293093a26b2149c4cf0ae23f0c1f993350a56432c348919513020f3c4cd841912ee0bd43ce85490efe1e147748db106361c24149894090e313847bd48578a5213fa3d0c0b10439072e0fd87a103964f747eb89b283973f0c42b887110d63f0c4ef872303960b7243bd06110fd21ce1be898090e321c42af86c310e6213c2dc891b0e9206bc48348738d864024391940710e5215e42b86c310ee4024391902b05d225a243bc87110ee1c8c492487790e20b7420882e91201215e0ef8fc3059e260438188691982272a414c18d0a6e055c81f47a183f61e84865898b0a56133c2b98fc313c6157c0ef8829136e21c4494919513420fb41b78977232e1a44318935109f63d946539006905320a424e892890533f0c43889e28f5710bc21681dd0aee41523d0c9d90f561a6c4c587a1136e20a439789e490533f0c4f1855f105227923d0d17907ca3f0c4f188711252418445888530f42337c43b485389ae06540a78e768f433f0c4f18871125210a421588530f421efc24889c508b609dc261485385d2347c4b689a104ae1faa414cfc313c610bc2169127072232ac43b8ca112da24a40ee85771052084a3d5c9d91f86278c2af8429085e139c3e588311f86278c2af8f6f1dba252232ac65519f507ee7e188e90abe07ea3afccc1061a07940f18ce301d61d7a0fdcfc311d222842ba842f085a215c45481fb10a622da0fdc1fb0f5522a642b88d51f8623a44508575085210bc215842d20aa160c1cf81dd0fd233f445b87bf0c8e476c43e849125fa236a42bcfc311d222842ba8857116e10bc2168fb520aa20b41b688a910fa20bc1bb88c90ce6233a454c18d1de233341a288ce914323d47eb88ee90e315dc43848978a8a22f243fc87f1395063e0c2818f093121fe43489808ba3038410540e79f86272c2e8898081c3039c070802090e30774216842f0abe4152434c5630e911746214842f085a158c34d85d090bf104c95488aa90af10bc216885383ba415241ccd3f203a34da416c3cf1059207e40f8f5a905f0f241be882d885e10b403f839f20a9207e2698276903b1ccc65c40d181ce03423e4c2ef128112761f0840509391ede0778e7e8f671cbc46e47ad8ac613a23d5c84911aa501445b47958fda12fc99e40d181c2034469d441b9dd21dac97d841b1de91df67ae84cf03ca078c3be819108ca43ba3bec14d0042112c27e475f889600823a8c57903ba10bc21685670f261d443b493188eb7421c44747558d9616e23a8c3cf085a10bc0ee878310661c2c1f987810f46168c2cd894b0bba3fdc34e474b8f4a23ea3a4c429085e444c34d8fa28e7315e43c9473587ca4422375c14906b91b361bb88428d6f10a42178565027a26fc98c467385fa4b22338c2fd070a4502335d1f50c621ecc7c2466388b6144c26084c309aa135c33a868b0562111c13b46018c021c32329c567085210bc09e89bf239918e60ee842f085a15343bd82008c1f4d5c10083f1136d180631891f48bdb1b0c7ee45e7a69e238a2eec3f10b46167c41d87750f3a473c100900d234115062a088f08ba70774217842d0af2130c83880d30eea469a2e8d0c90f29172e03c837f037917261ee8fae8b8f1f246af429d853a19ca024c27f07520c0c1548f0f009200822e2cee5106e18a22dfd09525da0d322dbc57103be116c2db45b98ae2077c29584cf1fba16de6538f5c8a9710b4217878089d7147c88984eb1066)))) (q (q (ReplayFast.packedGroup 6 0x95c4b081bb09f30ba443542579f86003c474816302a2095c207936f043a082224bc00f1f8623a40b2898102b2228c068851b12961e6c26784e723b2278a236ce0327ed003e2af800e869b2274668400f801e23bc00780d1085211b446d8ca70a3a238c1a6875f10910d3600780d108da236c7eb88f50a3a238c01e88c10aea133c1a684970a96077445b91db05d2235224bc3fd0aea0d3400780d10a3620ec3ba871304261abc7ed88b688db003c1a680d10a3610ac22d8fd708da23d4467857507f213a424b883b116e152c0c686631a8d13d6267936b26c613847c243518c421bfc1a88f7e869b003c068851b10fa148c28f88db11c6133c1a685ed11e90d36007887d0aea034428f88e3099e148c46d851b09ea22dc8ca88cf07f2116c7ee90ef0d5e05d4389883d0f1e0d3446486a90bcd13d600780d10a3e238c291917111b51276232817e892f15d40ee83ff0c72152c0ba883b254e145a144c9a90a3e22620bfc0b90196008204ec57326d6238497e806b0042128c04e8826801f03440bf800f0512125c17dc2fb0a3e4f744ec44978512157c2d1859f092e22c444c83cf0d861274440857700021ad43b18006893b1b0c42f44978a3e27644d486c3093a246c24b9008893b157c217842d03ba15dc1f887930c721e6c0d6919c8513157c14482fb093a4f7449481dd0aee152c3ba8f810eaa268217dd3dd11610a2628d828905f613d445842fb8a36148c17d84f58d86133c3ca851085f70bec4e24289a196157c217842d09ce24a445889b7131607742bb83f10f260a22273c6c30b7112562bb855f07e249320d0c41303410e8e3a088150d39003e068817f001d072e214842f0d36444c7d084ec801f0e8c24a800f1dba0bac4a4400f8746125400781ca892f1c8c4e941cb879e157c28d842f085a34f448d81dd0aee1e043c9879d1056274c361919d0e161c8c1b6939c801f0e8c24a851d0abe146c2d1859f085634f436180010d6a208c3de800f0aee15f4489845b1c85003e1e781a3085210bc215842d000e244c8308907222620ac3c98ce719c2125c0e54007801e001c217842d03ba0fc43c986390f3606041a28418892b125469e84e70aee4f7448744e79a7a157c217842d27ba26a44878edd20c2077449b89750f260f6434d882b0e15125628d89b713b215cc9a38f2d0a3a3b5c05c89c5029202141ca915700410e8e0fa8ff5075e246218dc69b09d907ee1f084050f4e0af4776417f83f6077c0bf81f5075e33020bfc1fb01a2146c0bf851d0636476c0c69181230e0fac41483a308b6157c4bc89a5132611fe34d8984874715d4217842b085a145c35787131076339c838439f813a073c946803f00410c6e28e90610aea157c18d842f085a25e4489911303ba1f3218dc5750abe0c6c4159113120e0e6e22d85d2863710bc215842d09cd09460ab820d227a12640c88083039d072e214842f073e0e6c0ee83a3120e444c34d882b10621e2c3c387cb09da04d40eb81cf06da0e340ba831b121609441a5417f83f615d42af842f085a05fc23f89a923b6072c48d447f834615d42af800f000e10bc21683f3079e11fc48d81dd0c72124c3c9878110461e6c41d87bd08321c4c1a2818088ff0fcc2ba91871052265c4be836f08321e8c3ed8585281e132c433417f83f6068c06885250f9e1f543ae88170ffe26ec0d185750abe10a400780070b3e166c215847f13520f3c249891b02fe06346f88df3092a18546fc4493885e10b40ee87810bb911fe8ed849283f7034428d81fb0a46147c23f89bb09ea124e48d83ff092513d628f9187132e0fe429189bb092715d42af842f085a124c3c0883b09d342ec38a44938856124a273c7930927116c673447f8aea157c217842d08fe07741ff87811076124a23fc5750abe10bc216847f07320e7c1fc879310561c2c34884e726a2244a273d18705f6264a23fc47f093a432c2678575120e244c22d85b90d96242c1b982f51f7511fe2ba847f0f3620dc249c5490e2511fe865847f05f625e44a589a485f7432c267857103be124c99a8edb09fa1a941d782fa8927133c0a881630922464c10e802108c243ba248c4cf0ae2077c77683b70ab111fe483894b121d0f1e22182b083f707ec4228edd19be449c44283c707ca2264447847f110242fc170888a88ff0fcc2ba855f085e10b40ee87930f3620ac8ce81c70e1a0c3c148879883f707ec2ba855f085e10b423f85850fc633b43c9447f8996226c9b588e1057b03d42c941fb8aea157c217842d1102072e0ee878101cf20ec3ba868881a307ec0e580e70abe034423f82bd0f56220215ec47f0abe461c44a84911132101424e9305113e21a415e888e89230fe42ba842f085610b482a90d1105a33cc67383450a12333223fc5750abe10bc21690550a6e33ca0ddc0e104161e8436440d18abe15d4217842d0f56034482a839f21a21abc893855f0736160c3f28ee90e161a443f487bf085210ac0dd847f109e12444898493123621a448383910a6620e2249c571099e215a0ddc135037610a42158ce119e6339c27a849310ce12444dd40d181a221a42af8575085210bc215842d20aa160c3f487bf09ce25d41f28cdf10c212444d2853308b634fa273c55f085e10a42ba85830fca13e427386910fde1e942169055073e434467e81bb026a068c2d1859f105a) (ReplayFast.packedGroup 6 0x147c1498771212a001c28d818b07fe0fe4214842b123625f44cb819d063510ae00781650ac20a4c3b8839903d602947c244299376244c4848992831705940078561085e10b40ed857520aa148c0c589c1031610bc2168165001e15d42b081db20aa147c1498771212a261c4e9840b8d524d420c5c42f085a0594007918b107615d438986af0ac2076c3c18833223605940078561085e10b40ed857520aa148c1498771212a001c28d872f0df61bdc1c8862112f1001e0b28575001e1584217842d2316076c82a851b1076062c003840b11320a2429189a5099e46544c883f909d1102e0b28575001e1584217842d23161f942c281db0f0620cc14987710f3a16942d180030b3e166c2d083cd07e6106476c8f23022a3bd4386817300170c544d7800a800f062c1498771085e10b40b2800f23161e742b081db0aea415421483cd07e6106476c81b3000e22020c5c1a3031610a4205800782ca10bc216800f231620ec49585610aea0f3400387630925102e205842f085a0594007918b07e61e741e6841906ea242a214c165001e10bc216918b0eea20ec344890e8817064c217842d02ca003c8c5857507e60a4c3b88ed9026a1e741e6841906da15840ed90550a3607420c5c429281210a4205818b02ca15d40078561085e10b48c587e50b0a20ec215886109962694922895707fa13a2215c1650aea003c2b0842f085a462c3f2858503b61e0c41982930ee21e7441d83cd07e624ac20c8ed91e461abc1b681152122216418a8882885310a40b28575001e1584217842d23161f942c282930ee21e7421583cd07e61064791811506ea2172215c1650aea003c2b0842f085a462c3f285851076264443083f9099613a44d2442982ca15d4007842f085a462c41d80ef21ca0fac18ed26d0e290a4e00781650ac2076c217842d0aea1532103c76d0f960a4a0f6c6c70d7a009a0e5c165001e147c35b41659f860c744e581ed114605944d6800f0aca081c0e589e307e6210c886836d06ee2604339899a875f18c425d431d9f8605944d6800f0ade0f3418e90390f390e6e07784c6863b3f0c0e589e303da228c0078165135a0f341f983810831081e7e181ed114605944d681cb13c6003c3a8891e83db003c2b38fc303da003c0b289ad0396278c1f981db085e10b43c1883f0e2a191c103891f063a258426380ef09f10c767e18207123e07b4216842f0396278c00781db0f261e6c3b48165135a0f341f981eb0832029418e8981059e21ac0768120863b3f0c0b2837b1359081e7e18165135a07b40e589e3001e076c216842f0f0620fc88c86af0a9a1dec3c9879b11f6081c307836d12c205d41a2899b210e0dec4c041ed9f86072c4f18579123e503c93e886b12c23f0c0b281ec840f003c7e18165135a072c4f183f303b610bc21687830a9a20fc3bd91d282cb3f0c0b2839b114505960078567001e3f0c0b29405123e072c4f183ff0af2081c31c876902ea05e484a899b13020c6e36588d084470e2c3fa41659f86003c43585671f8610b421781cb13c6003c0ed82230f261da40b288a30a9a1dec3c1883f0636272c26791db0a5a247c1ff92170c72469c8b6896102ea034c4a08f450e2e14520b2c00f1f860b3c0b242239f86072c4f18579123e476c451800f059e260484a876d0f0e04ec1e9831b1396133c0f0852b232a266c1b982f5063a1a44111431b9f86003c214842f0aca0ebc451813d085621ac167898127261db43e5831a8857003c7e183af1146159410387692399081e7e181cb13c6081ca02891e875f3f0c1cdd0eb13bd095e29680d083db0ba44d641cb9f86095a0b2d095130103462b7877c801f3f0c0078165139623a406883af114614840e589bd130207b44f18703059e21ac11cc573047107b60078fc301a205944e583af114614844de81ed0736247a1d7cfc3001e05944e5856303da247c47480d10a360ebc4f182071056444c4c08251059e21aa1d7cfc3001e095e7eb89de8397158c09f81ca8473077c9b588e10ab2039407584d70041081e0ee842f085a1ce20f7c1df26d6156447084d704ed07b67e1800f11d207bc3ab8fc3001e23a40f78165139604d40f683b304ae26040a781610676081c051821c83db04d47e1800f047226b40b289cb11d2158c0e5898102ae053c0b088a31dda07b4070886a8473003c7e188e903de05944e584051d3a3bb498281350ac63f0c00788e90396260407a83be83df3f0c007823903de26b42028871265107be7e1800f03de228c0078fc311d207b4062886a83df3f0c00788e9047207bc09a8165139610a42178ef913023bc44cd85630d3613b43c485b084af158c0e542399f86003c0b289cb11d2158c2b980cb01723b6c8f283a71302072c09f88a306b23dea0f6cfc3001e05944e582cf13021d941ce416582ca003c7e188e90ae208e47e1800f02ca23a42b881ed10d63b6c1f387c883db003c7e1816511d215c40f681f9075e3f0c007807111d108e676b89ac83db3f0c00780c511d106ee0f6849109c208e403790ee82cb3f0c00788e903760564451816502a23f0c00788e9018a05fc067886b1f8625044c0842b1f9e01e41138e0b00d235720ddcfc3001e23a42b881bb1e5626b20ddcfc3001e23a40b1815103760fcc1f883ef13c6247c250896083773f0c00788e902c605442b88497123e)) (q (ReplayFast.packedGroup 6 0xa0c156485b8e0609fc42d42fb88b64bf494982fb095521864308db090d350fc1f883fb148111fe23f8a1e83df15cc0f748678aee3d22430c1df0ae6033c2ef485f833e065c01047f78fee0daa42ec3f3238e46ac3f288599dd2211242bc3f30fc649a43f7481b9442147451146b9a38e1f9477483f319fa3ed42f992ad27ee1a1431286b9284e206c82691aa909f0cbc417d1c70fde1e941f983cf105d19ce1c3867290931bec915873288ff288c50e847f143521165119113143520e64ff851f14f520be20c838106ea27ca416c8410f4a20ec77483f3079e220c20c869106da0e04380862113f920a653391131499205e8688fb507f2296240ac54f0a29204e317802689d727fc53d8a57027e27fc53d84eb14ad0dae17e836a9023190c31d80268c47188c010480984c629e2403c3f3129512a69d5906f0951200e01292ee86430ff41904339854e0ee419c8cc48fff066c311821c8fe7444c57e47e9a68609da3ebc61b0c3e009a3eac4630d8e145a3e9c5230a3e324a3e7c13f09d51f362d486ac8f97133c1b081ed0f93112497946239a1a028a2ebc6fb0dfe175c31147c18aaa3ac465347bf89aa4f5428a468f89aa1a3a3d6c3f328591eae0c989c6892b444c41588331dca1f6c24a4765879232ba064c1910ec902de05b80c88f43144c8b785108f33132c72a4789844210fc30e92a48f0b327428e8c968f0715dc813858528421f8c3f287ef01ae3ba43d28837239e3b942c4888327ee467434285cd239600323c0c3971c651df61be851f00fd1a66267856f0d311dee23285168ecb061c0104763830e05240e8476188b612a23adc535004202148ab47598a6e40fa3a3c373112517f62bb8747042508c62fe82d88303010411840c981920082008c1810ec200420e5c4d303951d5e1c390868eab15dc2af83ff266e346c08a8107286d1d461e782cb234115362b3854c8e6b173439a474b8fca1fbc165874a8e831cbc894473f87a607aa2ffc6fb0bfe1c0239cc3e727f11cd6019900a8e2f05fc7964133816e153c1ae835902651c461ef86b7872a3eca34ec77322251a0e9a3842d8ae60af4105842d0d91194e4318ff122fd19360aa80c91d3904b609687d28c73173430ac69d10261692307c7051ecd174e31a80339006174a001c0030065001600180048bcf000c3ac42178006085a2eec00323d500460018010801b000c00645d380061f022d8c0031ff9169600187d68b47000c39f45a187be44ba2cfc6a10d4e0ac22a8c705059913c626384d3050d0b6e2b3909481f3329c27840f384fe0f9c20781e123c6486c958821f05b641e407c80f324aa1544234459b87de44322c9c76b1dd243b468d9261234915961bb92128aa7000c1ec83ff0abe16147bc87e30fca20dc77491cf1ede1c3434285f30b9a18cc3f9454d9a82041c08a94208a973c743f24407880e1c9c89b438385fa43b2149c383052513f63208f7e89f3201c82544ed844e0dc474044e1906e4a9a250c72721d101261108048892f1dd43bb877f0f1e4fb2249c61d0c7e1a0a248c39324bd10be398880a885b02e41ac43998ed60e62215c0cf1f0910a63928f4087470c449f5439980060f6c2b392fb03d6049c01a8f9486b70ffc0ee8ee5106e0d1c3c8429387ba0bf4876800a851309fc2048f011dc6486c4658243044108462b387691056081e4d791a4839705449b1418b8756436a0b2c39126ed003e1d390ae80171dd441d91cf26ae1abc0ba88d0800f0a4c90340038016001c00789b70006083c172896c801f000c1cc835b0e46274c001835b0e46003c0e5818b1155003e00780030d86481c1ed8399082605940c682110a6e4c420b2c00b02ca003c44c8289262e04f4103439980061c0c8d14293897e33420c5cd3d0007000c00389291fae2492005d3dd0015051e1d181468017001c005800323b624a2005c00702ca003c005851b03164f744588523138a133c9a8881126c5002e9ee800b001e001c458865313b1002e0078003000e4f7449481e1198219ac6534003852605942bb800f0ac2076c217842d00160f6c2a687830a961dc441987e51dea1c340b9800327ba26a217dc5d90945002e00783db001e076c216842f02ca15842bb8783106643dc00781650ac215dc216842f03b615343b881eb014a3d92001c00f03b610b421781650ac215dc3c188331dea152c3f2854d0ee207ac0f487a50ef616942d180030b3e166c2d083f1092a002c20c429382ca15dc003800f0ac2076c217842d07b615343c1854b0ee220cc3f281eb1dea1c3405281730c623d944ec418b800e0bec0b2400782ca15d40078561085e10b40ed87831066446c1cc800703160e5400781650ac210bc21681db0aea415428d878310660a4c3b8918b0fca10ac39792310dc210a44dd442b801e076c216842f02ca15842ba878310660a4c3b8918b0fca274c214c3db1a2d0e660b28575001e1584217842d03b61e0c41982930ee20e640f580a508510e661ed800e8317003c0c583db0855062e217842d02ca003c8c5883b0aea0e640c5856103b6415444f851d09d2226a1ccc18b000e0a4c3b8800f07320ffc1fe83f91102222c44a838b0856227c9c9819d0d961d6a215c00f02ca1584149877103d602942ba842f085a076c3c1883308534cec386418b82ca003c2b0842f085a076c2ba90550a46) (q (ReplayFast.packedGroup 6 0x30da0e7c1cf14f50cee29b818d0faa1b6c30e8fdb09aa10fa18ac36d0f59016e0298edd0abe3f5c02d851b0a661bbc37386f306760f1c229831509d5114e2ba85830fc63b9441b868908a62e4c5d587cf1541114e1f98cfd0c8e417218ac16d1c6e132c6e88e511c5637d40d3831515b10f1e28d855f02ea142426184c101a601ac32f91751f7a4bd4a1c806c8677016c36e8edd02da014c320833b098603ec07a83b5043a4c6c01043b5819a23da19dc6dd0a12118c2328f7b04160ec407a87bf229611fc010405b80a6016c0dac45b0c424fcc25283c725f9046622d8663043a03d4261405b9dba014c2af8fd7023206d402d8325067638dc281822d05560d3e77288370d110cee265851d0a462bf43c18aa485571da44158ed9167a444c5ae422d9766147c55141b582da06d41a786bd0d8e10fc1168f7b04160ec407d914b097a03349f0422d8d7a1b1c21f81950336143c25e84c1045a113482741b5a0ae06d419d819b097906d632080cd0555016e0b68dd31c9a132c281405380a6133c26d8edd0a560ed4282846708b63f7482186cb036a397c725805b0f723cbc29281a31fc214347e58dda80b711542fd845300b6389c2fa8dbd20b639aa286c7b91e5e14940d98780836b133c2958fdd0d96410c22d84670132136ca1881950336397c1078e4b1ea6389c2fd87b91e5e14943c081b3036a376c9c68d6c8a0b329c258cd0319810ed6029852b099e15ec1da85ed0e650ed62bd8053096214ac76e8ca701a2329c29584cf0af61ccc3618cc10ade0eec1da902d27521c8435284a289634efc399430994164e4c52641cf942a4f2452b405380a63b7452a8a792792284a0e2c51d14f104565068a6f2792293a029c0530a6e04540e2805303463b743ea81cf27e6145c289881109ae397c6fe8e4b061205c46ed81d10db21b8c7378e6309c611dc2f8873c8613033418492808953033425d41cf822a1f540e2805303463b7422d8465194e12a472f81cf22b211ec35e88111cce0aac2588e551c82132c2e787d118a24f245b042ab855612e20e7c171088e49940e742aba13a0aaa25ec277088d12a63ea80cd03861af423f8dad020e36f223fc811019a12fc25c887b089a009a235c3a720d9070e06688150a2a135440884ba822b071402981c3019202ec6d681151ca9070e02981c508fe070c2228089094d070e76e8053031a07140668dad08fe392c72f819303861abc361850d095239042358e370aea1e845d08713161e2e548fe8ba88387014c0e280cd1b5a11fc9f981111ada070c25e87cd0bfd11fe0c881870a1e116c231847f0192111c07b8e55099630bc1748c7e88ff03346d6847f097b070c2eb44a9808a11fe9088e54838b014c2bd81c50879115e22d84570fe212d223dc1e32685115e0668309097910f618185170faa0c0c28a84d51022155c40a915908b61194653843d088e0a1c3f4810a887b0c0c3ea80cd0612205428a84bd09aa2042184c045009e073a0e2c57b00a60634184845b26d64fcc0e280c901761ccc2f6843b8a9e0d9e260882709450d4e1d382a6838b071400a43098af6014c0c68191061202440e280cd002a3e2a184c18d0612032405d943886130714066801502090c0e3618732838b45743994053838a14cc02940619552147c5dd40539dba15ec18481c508b6014c0b686cb27e60184000833d08ce410472f8e4b0bee114c3da87b91e6e1f6418184568613071422d857b1dba014c9f9846702da1ccc72f8ddb1c964bf49b5864720b6389c2fd87b51e6e10ec72084430d5a39bc2718c57190a327447c8b6686071664342907d1cde0c2472041c580a63b740b6857b038a014c76e816d0af61ccc12acddb0f32140a0e2c35500c31ccc6ed405380c2014c22d86d3255619848c392010a6619649f987d709464dac00a868b0bc60d4c83484a904a904660b685ee82173ef425d40539dba01843698001081a461c9558f8324020cf4387816d0b3a157c41087bb08fe146c37786e70de6014c1aa806d10d205d421e86bf06ca373c2f4830308ca12fc223406d9402286c9e48a2280a701847c18edd08fe1bcc37386ef0da60004387833d0b3a20843dd88230f7a4aac333840d230e48040e286bf06ce0d9418188110bd2014c25f806d0a323ef408c405382da111c029846500ce042c6e7843d1b85042e281847b120a36d40858d58838b3e0c37986e70dde4aac3338505033e065c31188110bd2071401080bb097242747e94623860a4f522f4c66709462044226822d0bd111fe0b6847f0bdf0cbc1aa8dd288ff1b4c955866708fe145428b881509aa135c23284bf09462044223844d096911fe95586d3230e48040cf819708fe12fc7de93f30a22128c2a7882688ff111c06680950209111e31180bb00410186030845b0d8614cc8ae86591fba4fcc098936b2672481c13b86610946111c22cc7d7094901863878edd02da1b0c8ae8001104a157c19783551ba6376c37786e70de637546eb8dcb0bde1a1435a88210f7601846e1843d04c2373c79f8dc880c3374c0ba850910d2373c23f84590fc201846e4435586aa283c4fc813b14a12096412887110ee130c94f887290ef457479f88739caa387437786f31c9e098471548719dba2094726882502da21c42818dd0904b132c6288c91104a31fc1ce8af490e315ec291935490d7) (ReplayFast.packedGroup 6 0x180c77f87a9173d070e1ed81c284530c0c01b8d3102220ce40da822b0c3a08a429b80951c32398c1378d6c8453044405d80370a0a0e4c114430381760c0c53543218a3614dc299816b0b0e1f943b58b59190a473457643039dba00dc05d8111065239542658b59184e32146468c7f07fa0f6c2ba81c309d108a61928e5e822308a42cc8110845341048ae8110838720ec68c883e822300dc08881c30052140c0228512838704440da81c283ff098c79991cc838704442718036822304440d5c0bb14d504462bd80370e6602ec0d5811103fe05ac0e141ff8a6e10ea0e1c57b006e06ac08885370e6634f4106855f017610f40ba81910452034c0ff8bae835700dc24a847e822315ec01b8733022214cc21d4111817604440b5c4cb18fd04462bd80370e660f1c05d832506063b742c387e50ed6044437986e7000234c46778e2b038622bc6fa8455068a1d3c00a92f515b605ac0d541c387c61424261933925ba4112088c0951aca5094088807b1a362a3205dc321038600dc69880bb23c6087c320887b0cf6185c01340bb838600dc69885cf064234146818cc103863d0401b8d311e0209fc17883e305520ab411580bb059a16722e7c64310220b34991459da5fa173c13f859d041a008414391628b9f157c4278a808b3b0f8c782432183860c842ccc03723c634c419c450d88f60a1a190c32120810d2617e86cb08120e1c3d59091066a4de47c44321a2ba070e01b81c306420d24254cd3109260ce21a4c0290a6e14cc04a43218386146c178855f006e14dc190832915020d2419e86730d710d262af882e865334c436187190e3a0ecc36084a3102208ac76f43218af600dc39981c30de60c0c6988349064215ec01b873303861bcc37385330a6e14ac28d8edd05e2157c25480d30e9e4bd499c801522ee05ac4f58381065112a669884558986131c23184a310224b6a190c57b006e0c843994339887e0ac499141c3806e15ec0e18455072612a419c85058a4a34c428685048a4b1a9c30e8700867315ec01b81c308aa12a419c85138c821a641c981b50a0642743f88d2889530e4c3998e330a72091c12c8e2688af06348c184390eb111560e1803705e2115c0da8ca7095200a468184551cbd12a60da809488af070c178857b0e66340c72f8d0508ab330441c832f0aea0fcc41684e884530e4c1f18447045203340ad8cc5054d070e01b81c30d320e4c7eb86c31a6215ec22a88150a2e1f5421e881108ae1bea22ac037038634f41068d3103220f8c2548fbd1f1a115499188108953111c26380cd08a9070e01b86c30e060f8c0e184cf092a1aa49df807320521f740a984a8838700dc0e1843b8d8634c4190936b0cb217b422d806b1f7a10ea0e1c2f1065e1b0c381855f006e0c84a1383f122ee50fc0698175102a145c3ea847b08ca070c223434985fa0d22286c6c7087d141637d86ff0d4e185c21f45039a621e2432b9322869349bc1a441199f560462271c09500510ce61f18229019a056c19c41c5838a29ca25ec6ab0f9101ce267851100e63f8a258cd05096111fe29580370d52133c1f1857b0d324d4481487dd08fe329c0a983030e664efc2888073095334340108f4f03ca00e44f3449583c203e629586a9099e4d4481480f925e511fe01b86a926a21412233c51d176d115633384a308a7204490a43c7864200da19dd2fd24760b32190cd310d861fb490380f50cce128c40886a71fd6370410e43158ac215745aa42658a563f8c29586c70f95095606684b880db321c625939316b5014e16587e4800f141c003403780a600dc03684cf0ade19040da84bb096a329c681900680db00dc0298fd71dba09540da8e5504ca073c02d81150a6e01b48808e5e84cb132c71b82650a050aae37d86912559095601b80531fae3b740da8255022a073c02d833b0c8e0c542ba855f07e61c5467e851d141e47f4528425580a600dc0da8edd0abe4b447eb82550a6e0cec32382ab08aa140c2658f791da60ff428e8c2285573b742af83210aea0fcc7bc871519fa132c41d883708fe3ba415584e325590cee32084c710f619e407d861d03da12a212ac16d04a90c863cc8e36836b14cc0da405b82da0d546ed403780a63b7401b84cf0a5602642b78641036a4c9c653844b0892034423d8169087e1a7c814403780a63f5c76e805b0a6e0c840da8037022a073c0368315949a299c9e48a0a80db01b42af83ff062a147442e92a119f90c561ff8a0f14a247f434487751dca1e6c3a840378a6e06d42af8fd7006e45ac28184cb1c9a161428e87e317560d3c64340378a6e3f5c19d803709960996132831527921d545ca4315967a1254587426596ba1d545d940378aea14dc2af90270b0a191c3f784c10f4a353c18a80371c560994706433b8abe38dc2658e4d0a3a2ef41e3936928410c8602d853700a63b742af8fd7031a198c229846509521abc3658321022a073c2ba88170a3a299c5078a5107e647f488c432180a6016c29b818d08a6119425486cb0d5e198c9688edd0abe119c2ba833b0a06132c2c283211ee912a6320818d0a6e456440a84a90979140e63d8b532792310a19dcedd00a6016c23385370676140c2658d4e8a0714dc0c6866325a2509223fc4cb05d230aa233cfd705e211566438c4b27922d6a229c6410986144c07d80f509ae0ed401043c785d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11661f68c66888f20dc27440518abe014221fc561079a01fa21dc37d079201fa1f5c13b237d0f1e1798364878b104c077865b098a4aa219dc76712390c0e1b68592852f2cb43b28b2a82c308747bd40e190a6058405e80b101c20874105416190a605842e8821d01c207620b0c3e502c207c2130cc2704bf0b8c5f841d99dda0ecc05141c59a621a9c0134191a2c20bbc5e641198b56137a067c3d51fa901ae299862102324a62028c3cf00fd00de01b805100d643c2024c27f009101ae03580510e2200da035c06b006e014426783df0a56026478b92bf080609fc36f847f244a144425f859080d700dc0288165019e00dc028840304fe01ac2af84eb0aea06440e28583065e514422d8ee309860b4497e41c58fc61f947ac88588323083c028c1d900a200dc1ef87370845043694d8a6280a301440ec810c80a3014401b90df006e07649dd840500d6157c0c88f9b09d6071412f85830fc61f9477485c51089097e0ec805100d613f419741d9806e1cbc02841c593de29143e78a3c832300dc2c58050821b43a401b4051806e01448748051032214b4267810d00a206966538256832301ac01b805123b6033c1ef83950a6e06449b592fd1dfa191c7de83030faa05d4513928515010646035803700a2016c29b8395038a0982067d3dd006d016e29c92ea80a301442588051006e0f7c0c88051006e0f7c71380cf00b61084719840504be045697c8d6c80b700dc028806b07223b7402d40cf80a2389c0678e3304be35b49b58094819f4dac04a805100d600dc19783c707221bd42de909d194e21840d281148127117c30d80ce80a3076426780990a560144049810d9fba1b549a84093812a024c08641d9806e0f7c19d845b0a664afc95d81d9083a10149b592f9052d076636f86f1012619640ec8f98867701ac01b83df012a0cbc95f92bb01263a543778260821b02540864051a47a0142086ce951ee20432182c7071eb9033e3638610809b36c4067804c8453032411442af9186368a0ecc0652715035606b80d50b450126120804903b20f12024c30504860122130ce1f04b238b211fc209032a1ffa115c5d52741074e032806921dd042e54d91cf159901ae01b806b21e2042a0c8d0db2575042e01b810b032201ac37a8096832300dc0358097021614dc2998037012a0e441c5852b0a3601ac9ee92bb087601e49874113952a147c5b3410b806e01ac04b810b00d613f401b810b00d60f7c089861d0c2e1b8c376843f0d1e0ec42114113806e0e5404a806b07be436c241410b80d600dc04b8037072a0e4403583df21b64f74085845b25fa4dac9f985ab277a108c00a9339076608dc3ea88110551042e035803707be436c12383950a06025474f825b1b39034612f8e9f022636ba046c1c309d101ae01b806b0de63c5c01b806b0dde1bcc299853707be4afc04a92bb1d2901ae01b80d100d60234201816504fe0f7c78b838b0dbe0e547ee85570455023603580ff03a501ae06880370e5e3b749ee83df032201ac00a874f08b64fcc19d80631f1a02340108fbd0c620e5429c81e5048e4bf431d8811055e191c3eb87d502ea10741f5810b0c1615f411f928504c213a219dc0d1032201ac22d80370e5e4f741ef92fd09561b6c30d833b06050a5e95f82470126111a035c03701a2476c0c883df08b603ec9f9806b00764e2c04682a7008a0a0c22c406b880a01aa130cbbb03862c5211fcbc1187a2dbc10987732349042e7278e2b04c23872035c45b27e64a4c25584450db6186c7ee86590f8220442a784d700d60a5c08541d3a65200da0c8d36b01a300dc76e83df0322100c24a83950b32144c068827f0d96064c8ac81d3050e011c9fd40d1806e064476e872f092a0f7c20185990a261674069839523b64f7406893f30f8a239411f8e950bb60b322cec4bf214d166613f930b0122010c9704513872a100c08285130d96064c8ac81d3008e13da289c5912036130a24ac0370322100c1ef8095092a107495f809305a2406c26044959e8a16443048f1708ff0e2c36f8f6b250d064601b872f1dba4f740c880d308fe476c1ca92f7092a034665384cb192e2d845db80d10aea469c1ed8c910a0b1dd477284e38ed63ba43f18d16892b14e41238e2b1ac6097c70e447f812a064401b872f07be1254271847f0a07132c1738c2e89c7107495f84052671125604a803707161bc4241c247194511fe23f9271048d11fe74a823f0db6176c8498516888f005474a810d0db64eac28b88b52671095628f8c90832300dc9ee872f08fe0e54653819101a2131c26185ab1fd201a47ce84df04aa02420c8c1d503ae04140c88187008e111a23fc0951aa911562d58e9a887b087428b443b85ce2b1c55f905115990f1e6d0825b1d450f06563851d15890abe66080990e0a0f040128811055d0cee7de806b0ef50ca63eb84aa809b0a9c0268321855a178415343039fd219bc408886a84570c0c7ee822b194e0f120cfc241033e405a181c5550d1a0f12137d2fd194d08ae34685110a2a11947a842298a6a410a0d5c461095505ae17a813b27c9044624784831b0d00de08884b1006d02ee6138213175d00de1148599035602ec76e8321006e08a4088820f1a0a340c7808f41017645ac6988e5f0abe0cec7f98325072605ac2c287e30bfe1a9c166887b03da009c00086ff08c6) (ReplayFast.packedGroup 6 0x492429282f30d2248ba11fc1e10aea06d46538cc107ae158411f868d0b0508fe339832507221cbc95d823e851b132c8bd423f812a34c401b81e70a360cbc292823d10f202b415884c7244236ba07cc23f01f2304440c940f047e03e440c828d02562caa146c819078a0f3440c823f01f22afc60983f305fe0a320d0c0c51a7606840208124847f2064a07823f280e206211fc23f01f220641f7812b01de4dac2638b4515122cf4323855f0a4633f2366c7e50d7f148c2c1423f81f220640f080ef09864dac2638ca719820b8411f80c700561dbc2d584b9198e047a015c0c70c8251a4015423f97ae2f74557857503fd03e640c940f103206bc172823f01f22a1a287c3f309df0e0402840f9835e03e46a18b3681f306bc3398b2d07da078459c80f91666157428f8cfd05ff191c1cd41538c62092a098c2ff02a604c481443378cae144c158814b08924c9a11fc2e510321afc27787e108261c0c0d781e101de130c9b5850f19821e64196846308ca001c80490570782071469884870d9a08fc08f862b066e1bc42e3423f81de130c2318811047d1b363e58f888d7f461c0f080ef098e4dac3238ccf0ac2329c66083c119fa2b3460f86cd186d143e20980ef0986143c3cc423f818e03bc6e0823e89df104c3f592ab0da606743fb445388a6009a08ec0c70c8212e42cc811c8507031c1e6857507c643842cc83b9050613bc32386bf053113be063864125be417430b86db0dca13bc013482385c22c9a410cca706190a362b0857519fa4d8414c81b30519206601b8a2a902f4bf41e048038d524d2a26fc277092e131c261863d09bd1c76362871c8fff00dc1778bc28fe300dc33147ed9832102c60b47e985d227b23ecc56f0a051f462919104892f15cc13b84bb093a130a15dc523036a31320fec1dd02f2125c0fe82bb056e44c23e6c0c70c8223cc01547cb8082046a050c1e10e06104c7c390090fda02847f540c18ace084422893b701811f26148877e8cf744cc856867a863f444c34d8145063d1f16a058513102106160c293c0823b3e7408e47c1a2160d6408e47bf881242ba3dec573216d1e0e2b987828f7715cc11c47b982221ee2097cf870db6481a050c0a1025d04463dd811109091eee23e84890916362a23bcd9b1b4a11dc6c747b99b12366205fc0bf24151ed664482e518711eb6077936a8db30fc436c894a8a33032428c474d81160492001c0030e991e8693b81cc8c5320ec3ba86288f3303bc104478181e21e023cbd1cf107a1e3c2c7473d871a1cf23c4cc3b047a31da3c1c2391a891e06263855909aa0b323b7c0ef0edd1dce07784bb0edf131c08c84c28287112c25b4127824e050c00240118272004239dc0f126e108e606281df0472177a017c02f010e1cea3acc08b24a11d561dc83011d410ad615a84188d4709fc351435981d60082017d0e521fe0ecc0c1818906b200bc885473d83264b8a39dd0ff01de060c0c485fb805e046a270c4e10bf5006e00d81d48e6f14fc7fa8159031e0742390c08300411c762068f61212248fc39040558116015238cc17525d10a06140910a843714b481d42198432086c3c8471187b60f6454246f58e5e4ef2377c37b15111bb69ec919c85130f8c14446eb87b63c0a373c5c50ed11b8e3b48d1a8db317143cd46c1a516446235fd361060620ea35ec36f15151ae695d924a890b3af476884851b35179e09385e68d6b0db48ce458d8e4a14bc361858c80bf05d402f46b38abe4fda31cc6250c711aae35886b30c291a3e8e3868d84961f943b589ae8d170a14010464385ea190a333c2eb16fd198e0c891c080471c8c011466180f635b2321c3f50c85195623f894a8b4b1cec2d2464585ca2e3a1c1c3870705190e1bc86448c470e2c78b461b87c24afa2fbc3b121d9179637f836506c6185c91e432b84220f3c935835b05224692117c24d078617da0cfc68509d620620cbc6cb0812077c1f28387093e0bf46988757033e1aec013819706461794117802106660a1419544f587e215920d4c3cd0ac215dc1f881a90b0601fc27a943e8c230f2c2b2418b8e5e100c8af818b0be1182e3b580e68c070f2c1e48a2c8bf720dc77293570f2e05d49434049804a01222fbc387090506a61e685f7035246843b481ad204117e61e785648bef3b641e681a9036646822fac0f1251117c607885ef8cbe450a2f6cbfb01e2197c94440758a3a01d22f4cbbd173a1d1c5d345d18a6617422f1c13b0bc305d48df45dd83b61dbc8b645db907e13a22ebc4470ed1174636585d08bab149415845d1871622f22e7c7cf1735172622d87a88b7b148c61845a39536148c5c4459d9556148c5dc45998c7e48522c8c4630f510f061e085230a3e30aa2c5c7d315ee147457e42558af64d5429182548a532c0c28f8c9c8a130b8c60344f5834e2562035c45b00d501361f3804c88ab19d422a439d8a5213d2130c1550dd506a62b081a8842f0df41ce405d80ba085a0c8c19104c1097e174825e8323040c0c841199fd20462003c509000d05ae1e9816a86570cac40144fd8e5e13f22bec4010b91144e3828922880f1c8c32a406387ba101a01dc0630075127e204849e8a070f6c81c44eb8b9a1772262c3cd10a9126e1f88f6c842f17e410b449587b6363218bc3ed062d120e1f1849a88ff0fbc1f983f11721117e1f783f31495)) (q (ReplayFast.packedGroup 6 0x28f45e18553099606d460541ad81a2002c5c18c09157e06a459581ad03660314141851b0a46147c6058c0d08824d4492186a50c321a7c31b80268507002c55f80d117060fc42bb84ee8367002c3ff8a3c835b002c608410b847236c2005c10b01a206b40058a9b00c62b34397839107ba06cc8938a870ffa0ec487680e6836715dc44389ef006e2ab42a981b509962b120d6c0d1021613e4141857700161cbc1c885e50b62148c28f882f0f960ffc71981b3035a46fa2d8c5e50abe15dc2c185f90b6117960ef85732196157c2f283c10b6315dc2c1929b0fc63b9441b85b08bcb1cbc1c8840105fa17443658ca711a23f9c2f245b18d12307a27cc0d102161c7c00542838016157c9ee8b910aea13e4893917903be15d42af872f07220f74865803717162dc428f82630fca3ba40e386910506100417e86cb1ec2424419988cd0df10a0e01b872f07220f745c283f921a21abc36d842080172b2c0318b8f0b620a0c28f85230b621f2c28f852307220f7431687ed05fa002c8768b368f972ce461b866b18611b3e1c18b368c5b148c0bc8889250a1dd432388170d5215bc281935116610a0e2af85770b060a0c2fcc7e50fc60e441ee840105fa0e0c8578b388b6316c428f90cb186916c62af929b0aee157c2c187e31dca30f41ff90d126ae1abc0ba88d1183913e658381ff171615bc27c8583047e168a27cc57503fe2e2c28187e48507157c3e5410b81a217e4561810b150e18b47eb8acd153615344f783f105062ab41a78210821703442fc862d1586042c86583c08217157c54d857707e2221c0b3805122ee1f8c3f288371dd21acc44185cd0d9e2b340858cfd0d0a17cc31285b109f11b3e9618375158118b656585f981a218b42fc86cf0aee20940d483f1079e159459692c316722114291851f105d21162bb850e904b15dc597855f03fe308c2b78825107b140c36645f9a19617e41e0c1b5078117e676e86cf0aee432c2af85830fca3ba42fc883d0ae61acc3189413018a12ea0cfc633033d20f62af8c2918460ffc28f857c8bf3432c367857722f24b0c76e883d108a147c1f885f9183121161f887230aee1b0c16e840719f60144327836d038a1b6a41ecc150abe4a6c291851f10491b3e5c38fd7172211fc36785a30a3e102c5c546cf8aea13bc5c3462d81a218b43678644905f2cc42058b32904b30842058c228d9f1b3c61346458c8a2e1a367c1a9166d18b606886cf0c5a35345c788250a3e30d2412c5770abe160c3f28ee9104a1acc416c631015d2096614881987fe15f2367c6cf0c591f2e94d8c1c8d9f0f946a287030f7518b676e86628afb278495091aa892f077c16a40f981a615f44688d1d0d9e401426485ab0c5a3362068c497281e125c06880f90f961fe660487f7a1d630423e5cf1520c2290459787cb185215d43fb8037178d1fde8bd8c270fc3132c0da8c208f97350c613449781f2034424b87cb280a309a3e5c0d10f96125c60847cb8f96125c06887e1159629240fd803703c21fdc28f82d518691fde59b85610fee160c2ba8c3c8fef1f943b5917f179e15d40ff82d517911f8603187cb892e034407c8c26892f350c24b9405092e034407c8c09158606bc5978c290aea07fc19d8c22892f034424b87b3157e304c2ba81fb165607fc60686e583c216da24bc0d101f2302461485751482078401b8bc7282a06d416a832522fa092c597863122f2214c24b40d181a2501c37240d18dca501406880f918921f2ca0786e48f971b94a0286e501a203e46258575159e0cec0958c4503fe2cea3d6c7e50f331dac77482068dcb00dc37247738abe3392372c0d10dc91dbe3fc90671d290666691819909811b9616f82e714590d46299835081a30344a0386e48e6b2f7c46b8c628dcb034403186e48e3b160c3f192590fc91b9606880371a86198a22bc3870e39034622b80d08d1b2d4c3008b5481a3174c06845dd88162d4a2e9c0ef0986119487f8121032a121a068c0d101f207042ee91790ba61a3236dc6f920fe3eda346c1c10fe11776505803728c5174e698885309bd15fe76e8abc83830e44770411d8fb23212068c0d10ac203e408e83fd03821ecc19d839b0c8e33f41cec1b50649070608e83fd0ac250140e0839b0c8e33f43d6832483830ff42ba85610ade0e6c3b98647014a0f6c0e0433b83c20cdc1cd411d83c20e74077839b09860cdc08e82df06750e76a028c8c867750145f942ff8aea15842c187e51dd233f40ed83db04961c2c658873481a303440f082d5011b023454080370a11023601b8575011a2ffc0ff8aba811b15d42b0808d0b0645f43f2876b14f2235c4fe408d87fa15d417f832f011a29e217fc3fd0aea45fc2eb825485ab3304653823f873a0b52068c0f901a207842db8037036a08fc55e8a3b17f63004265857e847f07842db81b50b1619cc11f89ff15ee45fc2658ce8847f0b8c5318a7514f6235c09e833b0ed903462ba81e1006e19cc0da8ca7198208fc0688ab103fe2f8a068c3db07fa15d42b081e703b6034467e82330b06092c324864b0d621f947748cb10e1617342e940d19a6219cc01b851b064a0cbc1c8872f0a4a025495d82b1098e08f443c8d7d1d324884068423f83c206d46538cc10ce60ff42ba803704f608fc17f917d13e607fc52e42ff87ae158428d8325065e0f741c8872f0bba) (q (ReplayFast.packedGroup 6 0xcf42af8fd7036a04c42038399034600a429c824f190e2fb45aa8c6301ce09ec1ec876b1dd21dfc0f481eb1dea469417c82f7006a17340a3424f8aee14745a98c8117d631841ed80e704f60d6c27140298a6e0e4c1068fd707f615dc8d585831f8a034c3f184c70436130c77288370b3e00a433a84650d121bf453686cb049e121c31585c6826334c409843998aee101c19285830fc61f9477288370ed61a246438bf316b6235c577433d80160fec0ef83e5219615cc2af81b5194e156423d8557072614dc0ab833d03f2142c1cc45578ae60c948d58ef708d2034c8a445558b6e0f0c12b44fb87660e9c248d0e1006d1116063874d0055074e0b98d31088a04c6354852b0fba04c40e985b7065a02640a591ae83a70f8c01b90e1018e34340e98124888b05cc06881b5080e0422116c22d0a3a148c552442596f614745bc4407805600da1ccc17f2852130a1a0d1c70b0e28a42658bb8838b34c439186c3080e33ec32781c5004e187437b4317a8be12e2141c53505050c0e18180af0e0a09bc31e82b0851f15842ae8b10825304a43c8423996ce14745b0417381a2002c1728baf07f615dc11c8b590ac20a3c0b9820301a64dac19684c718fe3214323851d03fe33945768537191a08341c9831682e70f6c2b087751dca1dac774811d0fc605cc385428f806e0a3c5f84239975e08e48658c850aba0fec2bb81dd006e29ac5f888631f8a09ec1ec87750a3e1dfc7748aed05e61c2c1c990d4867b08341f2857322f2055c0fc80b902fe03243bd432d8d52102c267852b0ade13ec65384370ebd08e669883e51a8a02bc18182391022155465386c721450c5e36187031a6250fc8d5817501a61f5440a8515098e452419681c50aae128c24386fd0bbe4db2181c3e50f050c0641588331dca1d14100871925f50a3e2bb8a6b0ca62d62141c45b01164dac25380eb01ca1112128c5610aba2d9a11cc573047202bc3818f2504dd002e005806304a21fe2139c0c70e990946031828304e60942141c0d100c62e0c1288a3d0a9a2caca158c1084e71f34608425180c6094460487f70015094603182eb178505f63b5801080c7002c068817d00c643ac12883dd0726157c61e8575171e0ffc13991c3166e164c3ba87e526ae469c2c1817501a6146c0e881d5024209c404180b3084909ce01b8251a1d6094212cc51d09961602128cb8f04a2023c61a4251979a0e4c2bb825104b230f41ff82730a3614741388c2e84e70f6c0f385770abe16c42c185f9183909c6699808b026a17840ea425987ba30f45e68577038644fc32383030a3a096497e8a4284b3182c8f84251a0c22cda10dc3930a6e34c42ea84c680c7018c0bec00b01a209440be821b051e09c412c85390d323062138c0d1001609440be821b051e00dc12c839304e20f8c2c9879d062d09c68e18699166509662bb803723860c0419e83410506125428e919d0a7200dc60b825904e209cc02d808b0c4235e21a0c53916590cf6180853918390c0601b91c3079e157c1c9833d06022ce459b88570bce14748e343018aee1792147c17d01a2002c128821b08fe0f3c1f1855f11fa2e442ba828f1716057c35486070922439c1dc8301170a50748cb89770f8e4d8431886250b9a1e6c323862f106e009c49585eb0d621852147c575079e509c8e18b07092a1f1c29c941c84372e1c8b58341043614e460a421b985200dc8e18b2f02060a2c0e1913f0c8e254c04d851d25fa30820bec00b09f2002c0688251051e05f41cc83930a6e1b0c61a85af043640047b1439987c600dc8e1855b073230722adc8af02ea16243678774873300dc8e185770bca2cda0bec28f006e05f41a0c699184505f68e18b2f0206254c14583930a6e34c433886c3182a026c28e8c21249e128c97e409b87ee15dc2af8583287e46ac3f2817d0ed60e6404d8d1a851f13e432242518016023c147800b01a2156c1a082512825063e0c787a084a314dc12885390c322f2461b8b330656306230cc3cf0aee0bac5e78bc51632215c93584951de6220c8e5876902e5179e2f38b308bcb125418b434198521794a0a8bc7184e0d041c9853704a214e45978c150b62147461085e7811618849928cd28b6315dc2af824b0b061f8c3f2835b0ed60a5468d434192a615dc5208c270fc2154a147c0d10016156c5c38b71172211fca11828f011e2e2a147c0d1001615d41e7853704a214e45838b8503b6070c24a8211125623ec1a0828e8ab7023c2ad85e709f230d42d8853704a219c41f883cf0aee07745e68b37183a084424a8ef31dca162419f828f8f220a4414787ae8bcf13e433145e5811e308a2d8c4f9184d156e5c784f98e4613e2093c56107e215dc3f187e51dca1dac0934445888a0082093c5890406049c76c44f98726101c27c8cfb0c9e0712093c1271e4513e629b8d0a82b714dc128401b81160e3c02a936b0a6a056c072801a86070f642bb81dd0abe160c8be87e50ed63ba487681eb0e1a0bcc17e8295147e0fdc3bf428387c60fc42bb855f0b0610fc18187e4836701642f381e8835b0e3c1ee8201040605d406981cd0f42020c04383b90ab502a62b0855d166500461eb8f55015207a401a80108017002c0d68abf0abe03445c185770366449c59581ff181a15bc33585030d9a302a0d9c00b035a4f746098c1101a22e0c2bb894d006e) (ReplayFast.packedGroup 6 0x11d62ba850e83f303a41df41bd80020c2c655801a837306e40de411d8be63ba477a86851dd20f6c8d28ef519621e442e686250b49009632f92fc80030474000802515da2aec17781af13f904760008025219604740f3830b0036065c2af842711124a6c772851f0f36347c642402583f20004893811d0aee45e42b9830b00360acc69893dd13fa229c55d8b030abe154c1ec84cb01ce2bd477492fd26d61c3438582cd0a1a18c4348861f004a47ba0fcc001023a15dc0f3830b00364f7486581970abe109c1fb888903f24a6a08ec001035a0474865855f175e01841e781ad15520c2c00d8197174a0ddc36b915d1781047600081ad16fe0f642af81ad12420c2c00d82b327ba432c0cb8bc100c22eec5d285751f5a092c1fc87e50c6633f48688ee90be6071c27588be800306b4185801b099204745548abb152a2bb41ec82111dca16240ba8475160622bc57181750aee1b0c9df800115f612541a291a088eb0844195850715c50476264830b0036142c2bb811d164e2d641ec84750d961d5c0ba8381093504762af8577035207fc642811d0d524d443f286bf18fd142e0d6830b0036457427d450788120bf449c45059dca084227dc55f162a2f042ba81ff17761aa42b793510a061b345db44c98616059400d44998aee2bbc23182cd01321ea497e8ae90fc60c947d644878aee121c6318c6904c616443f144878aee05e44448ee50fc6098c64392850c8e118c14384c888eb15dc0d483f1084e1844593446998c6321c18a8179250a4a6c32392fd06490a1639a8b4681c70fc41fb8ada81470a1407180b50145119e0748754886f183428b43bb81e24daa191c5731dee11a2189c49f0d4e1a8419183130296087c31743b98ade4bcc1dc84b486370c6c573936115ed0ee6268814a871f4e243f2434788ea3b32199c6bb06450cb61dc83ab26b648ba049cd310126009a18dcadd06ea2b9a17cc68b260d086e1eb856103d1073613f83e3236106b6185820f003505ce2b780eb01ca121c0a1802082b70b8455e40dda64206ca05ec7d9161902365bb8bab11ae2c32018c34f0fc500a677480e6803700a401890eb005200c40ad800b011a4f7434c838f016208341fd81dd07ba157c00d835101ba14e405e878501ce05cc28e8bff07b643b413d92fe82e70fec2bb81dd19222fe463781d304f60f5c0e183470efd03765b782390af902f610685772356160c06987e30fca4524772876b090e27540d640b1841a055c89e80b1017a1264064808303990236005802902b600c483093dd0d3200dc2bb808d0abe00dc1fd857702e6086c51c886f1502074c101820101a603749b5817d0a3a29ca10dc57703a6218a0b9c3fb0aee284c5b788631f8a1de42ed8238811b29e45b3865317fd00c60ad80310052023400583fb02e6146c1c88d310e5e149415884e282e7157c8d580d307221cbc0b9408d80160cb410d825507f64f741c891270aee0f749b580d304061dd47728779107e02342748cb50b26515a10dc55f27ba0cb489383fb043650fc0698175098e191c6728b030abe15dc94d831b16a207fc639421b87f609448d5408d8422044a018c029001600c404641739a62131c2618173056104362608cd508c603e60a584ba806300dc00583fb0aee034438f80310b6e03e42af82f9287e46ac2c1817501a61f8c3f2936b09860d3c3b58ca714f627fc08691cd11a228542b9900481f300dc01885b70e3e15dc4318779107e03e42af8fc481f300dc28d80f907221cbc0da86470a4a131c260801525ea348c11a887881f344fc1718cb4811b00dc1ee808d099e15bc16a83bb07221aa42959443066502362af93dd011a0fec2bb821b05f246ac2c1943f01a61f8c0ba936b194e284c0ef85731e5a03e423d817f021a11943d4421b84363f1217cc5771072431c197421b87f615dc43181f98ef209542ed8528821b04344ff415b8052002c06881f90436056c87593dd071e08341ee869900362f0417c8351818e0494140833d810e1c8217cc3fd0aea0a3c5bf8b1517762edc13d83d903b6147438e421b806e14dc1c7906105f21cbc29286991a6206d410d82b1002a4cbc260844f08c6052c25c42f9a0c21a6401b853727ba2f0419e82f926d64bf49978f250b5612ec2a78fdd071e0f74874841d0daa0ec491742f988ce2eea0fcc0290016034417c872f27ba0e441ee81f9224e107c3fe83b109f60d4421b85050a3608b429286a9245d141669884e30c8e1dca271c67f0d02185c0a5443795562c5c5d38bb9086e1db43b38147177a04f448e4437a39a4bec5de8399826a200a0fcc72f0abe0e441ee8037073215d40fc8421076210dc28d8525245e1aa420344378b06397c3f2853321da2c3c04a8a830cc228020fcd0cb03f2101e0da822c83f315cc0ef83990abe0f746728647036a335413785df03f10e6639793dd07220f7455590db174e0de435c42f985f24f748938bc10aea2aa458a81ff065a2eea19ec575144e2dfc8be8b1485f300dc51382e316fd00c601891ae85ef1c0c2b7824f8ebe0c3416a847b086e03ac2438f9683d70f6c2bb91ab287e160c79981b282fb15dc0ff83db0abe160c2d8817d0fc9074e1ed850482e7187478885070a49051e69884cf0a5615bc04c84bd0296009c15887de826315cc05780c5220d00a600582e502e6002c0e983fb03ba)))) (q (q (ReplayFast.packedGroup 6 0x32ac0a7851b041e00043688bbb0c6214743328bb71a620834044845b065105f608180e882ef2ebc0da8ba882cb1b2c3d5411f9a621b0c08f8f72829f083c0a78b05162a32ac1778b0c829f083c0748cab029e45f42ba912b1781053e6558147841e2dfa08fd24f058d03a61078864800b4d5c00291a681c70bac50540bd84a2160a044c089050e4daa049cef51ede2c12046d01b086e3fea03bc077055e361203bc077270e3a0203bc26b11863a32032d0fd0312060c4b780ed081e021c17c400180020c2c00d822f009a00041f1830b003609fc87080010616006c026910f00020c2c00d804d07c609fc06382ad0c62132400881ad1552038c032830b0036000413f83e3009a031c19082ad002234c424c881080cb2b8c1ba9196809b00dc000401180020c2c00d8011006e1c0c208925507c6031c02683ad10b501361f1827f018e028c0e682ad0642119c010401180020f8c185801b04fe1244000830b003605942bd873324f60194185801b00020f8c13f8037018e0ab431880110352013486580770a463e145b040778abe0232026c01100020c2c00d83e304fe031c156863b0c620a9c19080a300ca15ec0b28733012615cc6d8804d054a01da049c1a90abe044c046c1a925362d441e7824a80230004185801b07c609fc06382a700ca15ec0b28733011a432c35480110a363e1440183270bfd0236000830b00360f8c13f80c7055a18ec0e6806502ca34c4229808d1b62053c243408d8022147c2344065800200dc000830b00360f8c13f80c7055a18ec19080a30af6059439980650ae636c4026886d00ef0efc0748d3103da114c37c8245046101960d684fa8023157c2bb929b0b06152c5a3400180020c2c00d92030002051c008851b00020c2c00d80bd00ca162c000830b003632ac008851b017a0194192819722f2023403b855f0126147455b82ef060627e2049c3cf0aee2ad456e926b0e1a18c417789f71d12113c2ec867d0c8e0c6a032d1790ae60f94698862103ee0c8c23084a50956110c259806500ce087c28b8235012619e436a86df246e18ba05ec08d0aee004428d80010616006c655807702ee02f457e945715de179457240bd8616006c00080110a3605dc03b8cab073a047c05e41779a620e1c24f83130d960d240a586fb0dfa0eac30e8675102502f60bb851d017a2ada0bbcab515ba0cac547411f836a000205eca9106562b7a046c011000206b42034011800201dc0d6830b003632ac00890cb0abe1aa426d8d312406133c29584bd19e6396c10f8e590e22047c2bb80bd0b060ffc868824b0fca32c42f986850c71004603b80010abe0c2c00d8cab035a480c008819702ee07742bb80e30b0650fc3f28ee902fa2bbc55e8ae5079e0234028417d81c615f20bbca9905d62a82008c55f0e22047c2bb85830fca1dac774870d00222a5c4d78abc8023157c2bb85830fc63b943f281dd0e220ffc0089357234e32c45598ae9151a01640be411f8e222a64555868f150502f62af8aef115a2a5c1f881ea811b1acc19f87c88023157c2bb85830fc63b949ab91a700b20ffc3f2876b079e01fc42b836d274a2a2c56f889100222ac203bc0010616006c03b851f0a46023405e90cb023e15dc1f883cf0aca065c0da8c6a823f147c0d6830b0036157c48b819f03560f3c08f40bd811a01dc291851f0a360004185801b079e02f42bb81a907e215940a38b5d02ee2d2a05ec51f035a0c2c00d80bd0356146c0e2840b0b3906ae9018bbc817b06b428f8523017a157c185801b023e067c401840b026a2c3c1c08d2a833f146c11681771745047e1f9857506ee347c4bb919726c21e6c2e68625106e1aac88c40bd922e22cc3358910811b01dc0de8001011a432c1ce408d835a06f403b851f0a46023428d80010616006c08f81ab017a067c0dc91210cd632020dcd20318d102f628f88890eea3ba43ec80bc835707145ad40bd990e197405e411f837a01dc28f8523000206b4046851b0616006c08f819f0ade1aa40d5840905fa0e1c24f90af0ed220ac1dc844110ea2d4a0d5cb470cd631820cfc51b064a318c0bbc621070e0c4c81b411f837a01dc28f8523000206b4046817911124a143ba86471dd202f43ec85dc817b2d5419291a50c4250ca046cbab08162ea203bc0770aee02341f884ee811b01dc0de80010616006c2af929b011a02f4901819718d102f604680770aee157c2c187e51dd21dac94d81bd00020c2c00d80bd02ee448408f41778abe160c3f287d916b502f6000828525862d6c0ff8c86811b01dc2bb855f0b061f9477487e31dca4a6c0ee81bd0616006c1ff8cfd21a24d5c8d386af0be605d40bb80d3017a432c82f936f077e02345ef898d18c60f640e3819f049502f6357830b0eae02f208fc55f17be081c5a340bd9dd21dac5ef8b47023a346c14a91a4811b1024120836a80ef0c2c00d800100ee45e42b9865f098e09bc286407780ee06f4000830b003600f40d6830b00360234901855f162e2ef498c876b0fca06d488f8340811b480c5d84077837a00040d68575011a01dc2878b7680ef157c17581ad0616006c03b8197173d01de0d6905f026a15d42c187e70ece0c2c00d83f921a206e403b80bd014603140fc811e817b01dc8658a1f064601ec5d486210a6606aa046c1bd0abe15d42c187e50ed606b423a80bd0119) (ReplayFast.packedGroup 6 0x2245bd8b05142e44e45bb814724062e042ba83f303861c5488c85f3012602ac21240938aea2c140e1871507b6160c12587e50c4a3ba4049869305fd022602e800d0abe000404480a70136280c5918b2922722c7c1e7839301ba471c28e817d164103763f18857274a2c7204dc0a701120174006855f05660c2c00081a307b604a404d851b01d224ec60080dd0d5e0e4c0b28d3117c649ac385870d0d2218c40e386fc81d306b4185800103460acc2af800d00ba022405381290136146c1f884170aee15ec0e181d3092a14742c4919d02ea0db42f691cf0d5e0d1484380e917c106b6000800d00ba022405381290aee28d451d81c303a612548e78589233a0d140b28a2e8253447c6558a30814f0174593808900ba00342af82b3061600040d180a7013628e45ff851b07e2105c2bb857b0386125428e919d06da301c5fc8127a39e1abc07440a780ba000489c8bf08113017400680890e76280a044c05d001a157c159830b0002068c044809b0e76029a08fc3db0ed63ba496a81e8814f146c51a851d0726047c519409b87e20f6c2bb81dd0b0645dca1f87e50ed632c409381b28113017400080890a3644e45f683930a3a047c5f5408987b615dc02e800d0abe160c3f2876b1dd207a438581350d221cec4288a3101363484517405d841e0004044805d22720bac586405d814e447c05383d701120174006855f041e480c3478a28814f022402e855f041e029c3cc87e5238e2f02053c20f0112003439d8a26811301742af80010aee160c3f28ee9014e02241ec870d22720bac31885770b061f8c772812916b60ffc3848cfc82531974391867e8113157c02e808881ab26bc38640a780ba157c2bb85830fca3ba43f18ee503ba0c2c00081a307b23dbc386808916ce44e43498b5907e245dc02885890522016409440898aee1eb42c1405d801a083c000805d01122c44500851d161e022c06a8b148113022402e800d041e00040538a2322722eac9018597177a0fcc10888370e2a191c88e40a780021474053913901560bac5d440ab82fa0002053c51b0002206c1c98cab023e059450f8f9b0bca2872044c05d041e2eec107800d00ba146c28e8a27176e00040458d310bea116c0d6405d814e32ac0008393011201742af83d901562da45aa8d3102ca07345a540ab87b2029c000839301120174006855f0a3a06f40e280ab16c634c40b28b49039b49ac7b7870d0d2218c481a81c78c3a185c196821f102502ae000851b0155071628e81b5141906f665580011416060e0be8b5281ab188406a40a780ba003450983bb0471022602e8411256e00041c9851b023e08e202ec00d00ba0224053417d8c42022c06ac45b19a5029e6558001072615dc0ee855f014e03540be83f104223b9441b85890406034c0c181b9a4da44fa0c1c21107ae0c2c00081a313ae06cc3b587710f3a20d40b28419234a31cc148872882fb32ac185800107260f5c2bb851b034615ec64389a707fe037435780e902fa1dd43b58ee91eaa48cc77a91a5014a04d43488631062d05f69ab91a70c1606ca074c08b10920c0488d40dd9fbe436406e91ce81ab299c53d82110656060c52e40a7800215dc28d851d0386074c05382eb195602ac3448c808157022c3108cd3041a1184055408d82ea0232055c0a3231e0082053c577092a074c655830b00020e4c1eb81dd0346029c1f882110b121064101817500b202ac47681d0814f06d45324089a406017600680a700ba00041c98089190a327406a8210811303a4044417b81ce130c22d8c8081d31474078800102ca035c9b58785065631ba06bd36b18fd0356195818318e102ae1eb8ef5234a1a4c1488128814f44e400040898aee14740e18a8114e60ffc274405d8e7600041c9851b14f2147408f8a72801b157c074808900ba003465580a705e22c7a053c5770b061f94774876b0fc607742a683db19b62fb40f4870b0e1a029c34b84dd0f26189c31a84af1001003602e80e90aee157c04485830fc63b940008393001a457459483ff21a24d5c3578175138e2c7429b85b2801b4574074854d00ba157c044800107260acc0b28bf107ba15dc2c187e51dd21dac3f18ee50002068c77a91a507b6346c87685cd0156029c17980d517d22f8c1ff90d119fa469c9ab869301ae003206ac5770b061f943f181dd07ee50fc8d58cb10f2205ec06a827c80bb03a42bb855f0112160c3f18ee522fa0bbc0be805d19562d6c0cfd369234d01760be808901d200041c9853702ca15dc8be855f084e0fdca1f857722fa160c3f28ee90fc60acc1ec8f6f0e1a2dbc5b386970c6643443d491cb00ba406c749417da4061044074857701120bbc8be8b5907ba4372044c51b01d200040be819f16461474590820d08b6022494c8b26833f45740cf857717fe301c28e81d317f2433c8d3419f8a9a15dc6558bed17e614740e183ff09d22faa0bec17d033e32ac0008d31041a146c11c845b01124bf40d6c4a709561764166419f833e0bbc5ac41ab85de2d520cfc2ef03132d5428e81b516a505f6074817d225603a40be8cab0abe0004698820d22da1dac368863101ce19943c287d708b60224669417d8abe45b43b5857722f64574265854d02fa039c646418385fa1efa0bec0e7029f06d464040e98206083c0a780e919562dfa0a7c20f02fa32ac58a810302fa)) (q (ReplayFast.packedGroup 6 0x1c8c90180150e9e4cbc0728171015903562aa81ea814f02ac045806d00a6034c07880d50aee04242b78173014e038c10187d90ee9042600681091fae035a084c0d3001a033c07540ad9b5a376c0a280ac81d715840ed800d07fe469c8d587751dca1dac7748cdb01d64e4c5f68311267e1c32075c11f1889035e64393c9189502ae045806d00a6024c0068bf1175e31242bb93c9190a02ac535917b0996035a055c0ab034903962bb8c450016074c92b40e387fe0fec61440ad94ce02b45f640db80164e4c61140d78cd631fa055c0e501d605cc0a684410a7a134c7a1408b80da014c0498b0d0116282c05580d716b6480ca3140d79416003459d8b1f07a2034c1ff91a70eea3ba42af88672226132c34640ab80da2d62045c06d163e014c07882df165d01b606b806d015615dc02980d307e2080c772879b1de61534045800d06f628b206bc0ab00da15dc02980d307e2141410140ab85d6024c04582f1142d022e0368053011615dc06983f104061dd4772879b01e21d440fc408b8156022a06ac093021202ae078805280db01b405582f1140502ae17780e280db014c069800d00da15dc1f882030eea3b94774879b0156035490180d705ca0a5c27291131665035e00681e9163503562bb80d307e2080c3bc883f1dca1e6c3ba8ee903ba003407882eb16362ca458c83c90f8e44fc15c877f0abe0c3c38540b5a2262d2a055c05301e202aa036c093160a014c078812680a702d40368093001a0354995805316ee2f4c5f9855501ce4f345f64053812601b406a932b22d602d42b0805301ae036c8b6917b0ed6132c0bd40db8126014c03680b501aa035c995800d14da15540738a670ed60c2206bd32b22d6287c8bd84cb26d62ea206ac06d17e202d4036805301aa15dc535917b0996035a06ac06d01262eba05ac06d163e014c50580b526ea518205acb5900db01b406a854d0169035602980d526ea504a06ac05305d628e205ac05301262192036c2f100a60bac501405987da0162029c06d0aaa014a045c093282d01b605a805300da146c17b808b0349000e06d8002816b014c036851b01460354410406d80a6047403685610aee160c3f28ee90ed600342b780cf19b6029487a84ba800b0ffc10c800480db2d64029806d0a3615bc41080d5088202d425b408b811611048fa84a70232131a06ac08b08824d9406a84a6824f0b84583411d80a6024c58a866b03490306381825680db01b42af80c081ab11740a640c1838a0732036c0930ccd014e02980c1024e01b45aa8bed001a31149ba8c2307f607749958c87069e0e8c073406d80da014c28e80d5001a4f249b58c4281ab01b428e805303060302036c053024e15dc18a800d0b061f943b58ee900da31145aa8bed07a60352036c0530182049c2bb83150b061f943b587e3106e0774006817d27262f4c10d83d7027206b4005827b07f64cac036913f04660d6c08e41ad801a014c0938577062a160c3f18093035a1cec625417d801a2cec99581b916b5049e049800d03ed03060298093190a030428e80d681830c5400681f7190a15dc2c187e50ed600345ac93931891014e29b80530366071c1e682eb024e05f41bd87c701821e6a0bed3c91fae3002093c56107e200345eb932b17ba049c00589030a3a05f45ea4127801a2f5c9958bdd079a0fc4103851d17aa022c3c6836d001a2f742bb857b0386049a103c3cd0ac20fc42bb800d087e160c1b687e310ae4e945e84059879a01620f4c2e10015071e00682eb16362c8c65b8ee5106e4cac3448b2880130fc42bb85890012080a0d9c0530a6e06cc0e382eb27922ffa060c3f10aee20dc18e405985ea0302004c059099a1f0c3a9875d0011071e0068c57038e1474006936b18a1073600681bc838f0f342b083f10aee10fca1f858306da05d43f2876b206607a20dec2eb17b506ce02981b305d62c8c28e936b164106ce0e681bc80a7024c00681c700a6081c10693c916f64dd41708b8a80a7024c99580530365081e588851d040d08365cb851d26d62e520e3c093037e071c9e48bba840f4dac58741f985ca002a0fbcb0d03d72e4c9e48baa839b157c0e241c781262c520a9c153097506e68288b54835b20dc00681b91725014e049828f035a071c8e3805312b5071e9e48bbc835b024c0d641c587e215dc1e4837b00fd06fe0068b9a837b00345a141b3801a0bac5b941ad85d62c120aecb3d149e45fc5ea40938126051e0f082d48253057422585a681830dbc06040e9802e05541cf81be81271a0c69e80e90252476c1078093028e15d40c48bed184645fc8bd83fd0ed2132c41b81ab89d231ea0a3c147190d024e10791db01d2503c52280931469062617782e91791051e60082e1186d04a6074940f1646283c8ed81aa81d303a410793c901a103a6074820f01a2476c5ad8b5903124142074cef1041e034420b940f28c604a42ae8a15141215d43b280e90f36147441b84e9141904a61f783f3167103a61e4841700fe518c1b78a0881bb0bb450a40ab90462cda053c1e309a63372006c30b001a006a04dca6f246229e2049c2e114cd003e0078382811f1f643f24089905620cc772874504023b940ee8203043206ca006c001011e0034830800080bb0fc41e585770b0601fc02e89b90fc501761e585770b06215c213400d841e00042af800d00ba) (q (ReplayFast.packedGroup 6 0x2d0c59b8371047a016c70d411b9ace030c0f8864d0236052408fc0ab06b1047626b82288233002476e8b5902320b9459b4119801204460638ffe8213159c08f40e38ac6449206ad2830331033e28d811081770fc407140b987be0e22059c00b181d02b614580088023068c008401b8616006a031c30b00c502ae0598280813715e42a9401983920062045c197069102160f0881e8013002411f81a50011004e58a8a271782132c2ba917a80130024875801317fe00348758008801b00340098009010a23ac0458c0722264144415851d0b922fe2042c01301164f24593407f81563eca03bc3d301590036009807f012600345b98009072a1cbc04283e10c26436c5b88b75280208f41b88e99241a092430b8076810b024c0068b7327922c1203fc01301262dfa009c07f0012003404d83e111d6004c05d80b90e5e1adc86d94011c3208542af80cf010a132c1138c4d257618842e140cf844e316205cc013017601fc004809b11d60f841ca855f139e32740428573268e3cb405c84cb1db632440a4875a8177002404d83e1072a01fc049800d172e02ec39790db280213b45d140bb80fe024c5dd401380fe002404d83e1072a004c0068a5114f21cbc86d940109da297204dc07f00260024049800d013603542bb80bb019e45fc8bd876909963b94109872f24921b44348863124624e5c61540cf8176157c067871f16d1033e1ec88df0e5e0e5404284cb16ba033c99840bb8aee2d9c8bf80bb0ed23b942e48213193a44ac61a40d58abe2e5c5888bbb22fe49243b586910e3e1f9491885970b0a132c053409b8abe0e545118a790e5e14dc9ee81cf00523dbc34886e10135033e44b86910d5e035205dd17b0996324203fc07f036a002405d807f072a15143b180ce81d7100c4c140cfa68e3cb405c875a817700249ee800900fe02ec06780eb2792002403f80bb019e03ac5b791130b9220aa075c55d001a2d0c8b6876927ba172462f40cf80124f74006801300fe02ec52a81cf14264e4c2e487688177024c0068b9b27922c52056c55d028a039203fc009001a0e5403f851b015a0f8405d87410e5e184c2008e332802091c13340bb812601fc28e80ad0a3600241ca876311d600345db8c510f0a444c41587a9093a3cb2056c09300fe147428d8009072a004c00680ad0e5e4f7471b8e29017632dc772883726ae473c0ba86af0df61bfc30e86ad0d0e145205dc00d0c160572056c51d18a2029c9ee8e3716c2182c9c9407f801202ec00980ad001223ac00680cf00fe414464b407f8126002400980ad001a033c07584cb00fd03ae475855d1f361d0a067c2ed14a902ee39785371cbd02b60068013001214dc1ca80551c5a383c135825304da359470f8e57228e20146e64055a162419c0eb4013801243ac004912700aa02b4004800d072a033c638822706e238240099067215a3a52055c3ab01750156055855d015a00241ca80cf01d6015409a93c90ad2109a075d3c9047102b605580090126003405685770a360e549ee8b4318be315c1ff851d04e23142056cb97072a14745ca80550eb2061c05640ab80124f7400490eb015503962bb838f0b05035667c870a8157002489380aa819f14dc1ca873d03261b2c2008805010e061427b40ab819e02ac29b8009072a0354075805b001a0392075c5770abe00242018fb307563d648dd40e5844e36a48568e0e81ab033c2bb80ab0a6e00241ca855f0b0638b43f282cb16dd033e05580090126035429c83d1044e033c16f8b0681ab0e542018fb30752330c58a83d1044e033e5dd8ba506e20c7a055c0090abe003405583d9019e14e462f8b430b623102067c5770a6e0e542018fb30752330c2c187e309c2317a05dc0f1218902b60b880470e9902ae04981be814f385458740858aee17f42a9406d87a2089c036407f9966161a029c57500fd00561c68736801302ac02980150ae6077c04980ad002a077c16a8093002a014c00480ab14d6029c381857303be337426a80bb08f614d422d82fb06ce02e404240bb8abe2ebc2bb8c8504b231fa053c0ab00a600542b981df0126029c056ccdd0cb61354901810c814f1f8c77280ab0012024c053915d017502ae004801503be00340568bd3015620ac06740ab8156002404980ad16ee2fcc1ff8053146245ac772886304064da45e340cf85aa444c5f640ad802a077c16a800d01260054029800922d602ac06780ad01aa157c2c284cb029e06d463d8c4301af00a488940d58abe16142658176815b1f8c772883701aa1a243f28ee91726157c8898f6f015a2eaa06ac7e51dd21f8c77280cf22d615cc5d88c4b10c6157c8898f6f1852321c34881590a7e13fc280812909a2112410f84f0819f287c53680290abe20a47b780ad8d223f62055c0ab001200540ef800d1892323416a80e7195a3212055c093175e002600484970029022e0068bda80130bc41758053002a024c0d18a17146a15dc0048a3b01563eb428e808b1465002651a855d0aee003451686030156471c2c2851d222620ac9358ccb1dca0022055c00d196628b2053c0531d090276772879b0ec9022e0ef857319ba1354381847b0d86027432c407f87e601fa036c37127ad014e00a8cdf075634ec0a49347018a467c88587c1010a04c200ac0ab011601b40298093001a029c06a8555001a033c06980eb01ae) (ReplayFast.packedGroup 6 0x449ca1580af0c62042c62582e117b90466001805b152e000c02d912702322bba084c00d0036052408483fb00b6061c62f819387b6157c2bb90fb0ed21dc47728835040618040698820830f15dc0ff817380b632720a4c3fb001a006c084805b02922d143e7810116d105260ef9127015e18c409c82d5021504e602d8c5e8217157c02d87cf08da321a084c00300b62c0a080c2d503c60f0c0b9830c814f0f243be402f818a3e12006c05b005e029c0058b91143215d405b8a9b0f9e2e2c0068b07006e2dc4335828d17110036053802f00b6002c05b8a9b0f9e2e2c50c800d00d22e242d187d100f61fbc3d28655170e1cbc29580951b41029e017800d021202dc00d855f021604e40c2857507fa064c01b80a70cd60524080909522fe2dca080c5750ed220dc38a8647020105260a4828d1545029e0c281930aea061c0ff8b7b172e0a340da80a6830f061c54e4193830a15d42af89eb143643ec0ff876b14461f9433585830a4628820c2c05b14522aac5ce90fb0f9e1dac5de87e50cd61f445dc413994022a0c58487cf16221cbc72a84cb00f22c3c6b684fd268a3e12085c02f0325042617381df005e02dc00d89eb14361f3c16a8a22805f0034017803700b616dc0808d031ae646ba080c5b7098e13040f2806f0201018e32091f4805f003408581850212002c0318139166615340178037001205b4563813b0e5e376a09cc00b006e00243e793c9150d045602d8139167104260c2810b0abe15dc00683fb042603647e285fd0eea1de4265876b107e04240d687150c8e02dc00d816d03660ba40d5872f1bb636f40d88114835b016c5b48c930a9a45fc64384fd18010426774851f003600dc004810922262a220c2c10b035a003401b8009030906b602d801b039d042e006810b035a06e40df895d28562f240da809b099630aa0dfc0d7001500c601882628373003408581ad07fe15cc0ef857704261de441f87150c8e043613793f5021906ce97e8af0835b016c0d6800b186e1f3c01b8009159906b602d82131dca1f8c0bd81ad15fa1f440da8c92835b15dc02d8fad034b06d42c5410b801a042c0bd818587fe157c2be8171836a0cba085c05b14f605ec00d89ff0f9e295a009c05b0ac215745b4400d80b600340858497006e2dfc11f8013176d042e0068bbb016e006c2e78aa8801b006c085800d02e2259401b8bcd030a026c265823f185d0616006803700122b2c00587cf186905f60058ac30f9e308a0b8c00d00e7016c61e400d8abe042c1098779107e003489f864701b243643578fc50a3605c416a84c700e6079408041719f8a084c3bc883f07f615dc05b84e904a9003608582131dca1f8c02d800d0ac215745b78c9d02fa2c0c3e88c9708561422006c05b1f8a17f42658c97047e016c64e8529006e00320aac23f16c5042e52a810b006e00244fe87cf14f20b548b8852b14e6148c67a410b9502016e7eb81710e76016c068801b1736061400d805b0016042c1f781dd0aee04b40d48b430abe0f3c27a84270d86139c2068c570a3e098c0289177287e1f6c1b682b702ea0f1c1d2412d80062b5a085c05b01a24f74381810b0006006c5c98acf0aee1b0c17b8c4503fe2cec3dd8db10259042e02d93dd02160044624410b80b64f7400d803700122b3a02dcfd702e21cec0b8940700b6042c0aa8561221a0fbc0d48b8e80b705c417b810b06164f7402d410b821605540b882f703331f3c5b34193806e508a0c2d3dd0fe105567eb81550216000c54a93c905ee2bea0aac185006e00240aa4187a7922a920c2cfd727ba061401b800915d906160018aec82ef157c1f883af08d905c69ee81708217139c7eb86c302ee000c185810b025b15cc06281df015e04b425b8d451f823b1a085c1770ae61c0c085418393ea1f3c533401d803a00220becf4b001105ee76e800882ef4f747eb8171a2ba1fc20aac9fd05de2aea096c4b7025a33720a4c009153104ce416846c816f00dc004404d809a27c200ec133029209840aa801d016d04ce39c829f07620f9c0f881331db505560aa814904c209dc0ec415d8806197c211935909c60eac2da922480d3188465e84410a76072c252806902fe3e12074d183085a0634074415ba2da4e4c60040d5833a0e2c06a9016813307842b783050132133c295826506c240b20acc76d0ece172a0a7c6c325e104c67e790b103e5049e2028f7a804303248a68020802f000c000800b2856005a08cd42b02b5044641693f681b72b3447c8a86815b0b1489f401785c22aba001c00900060f7c1ca841d0766031c15686b7054e0d4400b801b21f102260e881d501060532001c0090222000a02dcc8527923122001c0090156049c001402f80164f246114003801204640988089005e15dc02d8561015a040c001814f0b05000e1ed857703b61f8c3f28ee50ed6036c97d8d1b07f600d410c82010006080a0a7cc850a3a31fa044c00902220222093c1270505022604480090232016c172800b279230d2044c009005e136ca05863107e2016c1e685770ac2068c8d2845106f6022209cc00b279230da017c00902220024098844500b600bc00d813927922e6a09cc445005e2eea098c009018e0eb416a4127802e047208dc3850905016e004805b02331904a05844480b7002408c83df0236002408c80b9084e0f7c1ca8fb30036))))) (q (q (q (ReplayFast.packedGroup 6 0xdc0c840858016006c0fd812b001a15d400480d103c2290440387a30fb6098c16a8a4480370024565800b0036002440780931595006e042801a815f024c55682ef158502160818009016e2b2a00dc01b0012002c524807381a2016c001839b1586191c06d406b801202dc4f7401b8012002c00e8aca801b01cc004c00b03c20b540358009010a002c0fd800d0036040c1fe857501a202bc28f8523006e02f40ed90fb07a61da441b84e917ea035413d90c118d502f6291851f01f102be0358009001607ec2af801b020600342ba80d10b061f943b590fb006e1f3c1718b22810b002c0f082d50016002403581fb0036003406880850aea02f413187d103460ff40898c910bae43ea042c00b001201ac0fd80d10fca1dac87d819880d7002c0f082d50012006c081806b001a15d400580d1010a035c3e88263006e062405740f9836a2d7206bc7e50fde1dac3d290fb100e1f3c5aa40858036040c01b825e80d7002c0a38009001a15d4035826300361f441fe800b01a202140538647053221043d28807015f06d463d40a783c213042328074810b016c00481a30016021428d825503de4bf49b588e108b61c1c337860501ea10f2042c00d0aea059c035c00b028e00342ba83fd0fc620dc38a86470016078403584c701f601d6260857304de11ec231855902fe135407c406b801a002c06880090fde1e9440380318f9e321200dc009034600341fe8575001603440f0801b03f650142af82d5005243ec3b4876b106e1f9438a85830c8e4bf419740298f9e283a00dc01b001200341fe857500160344018802907360cec3238299107620fc420876b0fb61e9487d8263100e2d52014c031003600240d1800d07fa15d400580d10616078416a816d06aa00a46ed806b065d00c600d8009034600341fe8575001603440f0812b05aa05c4014c1a30306157c21d401b801200342ba800b01a2078400d81fb280a0b5450990fb0ed61f94404401b801200341fe8575001603440f0801b0ac243ec886876b0fca098c16a8c848037006c0058009001a0ff40688a130736191c14c88410f4a201c5ac401b801200341fe8575001603440f0812b05aa29e42ae80a714d50026042800900160784014872f0a260cdc2714009805200240188103001a15d400580d1003600dc0da93c9156e0a34578401b80520024018800b003600342ba80d1152206d454784cb00e900a6004801b001603440f082d500522a52018c0850036002c06881e1280a00c4004c0850012002a042c08505d2006c06b800b01a2078454693c9015d035e0428103016d021600d800d07fa002c06881e1002e02141cd8647053220ec7749113015e23e454a833b152102be16a8ae8810b002c068801b002e0784018c9e927920b544fc401b801607ec00d800d07fa002c06881e1003a0b54174857515d2444c828882b088e0c92015c33700d2131c65380850196050a00dc01b03f6002a00dc00b025600744fa80370fd1003600d81030016034400687cf00b6078401b82d505c6300200dc01b0016034400687cf00b6051ca028a7a803700ac00580d1001a006c00580d1001a157c3e7810100b6321c2cd8b688057002c0fd802b0016016c095942b28a900ae02d800b02562a0200dc55f00b628542cd8a6c801b002c06881e100b6003400b8a9727920b5457e4009901e002200bc003016d0036005805b02f607ec57782e10afd002e02d800d0006005c00d800b17222a6c2ba802b160e158487d876b0fca098c2c18b8b0cd6168a015c01700b6006c5c88575001a000c54d800b224e2e1c23f865506fa1e8c3ed8263171600bc2d180508037006c080800c803700c40158575002e0034001801b015e035c5cb81ff1611035e2af85750f9e2c4416d876b0fca160c2038bba815f449c0578b971726147c1e780bb905a092a057d1270abe0ff43e78133175500c60158017001a006c0808003153a0ff42ba8aa5222641444158447045900ae00b800d0006006c02d8b9d15561f3c0808bbc802f003400b802b0202157c018800b0f9e0f54073876b1dd24254386882d166500c6001800b0202039c6568ac68057005c005800d0006016c566855f07aa1f3c61b802b167204ec072866b0b7900ae02d8017001600340018acd0f9e30dc2bb9127017630a41be80510a4600bc6184017801a006c0848017005604042bb81ff0abe00c4057834f0fc60aec2c140af8c1643ea018c57703fe157c073876b212a315a015c1010aee000c00d803100562b4c0e181d30d1100ae1fd81dd00064f24073834f062206d49f5802b156d00c6001801b15ae000c014d3c915f5005e084800d0036005c06b81010aee00a40578031167d02be2af85770f9e06d41a78b5d0fc61afa014c55f224e02bca15863100523f54125870d0a3e332c62240298abe0f5401440d78212003400b801b01ae2d0c893810b079e312206bc1010f9e0f540858b66802f006c08c80170202035a00bc00300362a248938017159d0466001812d01ae125c54a40d780060f5408580d71521042e2af80af0c6200a6014870c82130fec006801b0212042c08c857703fe06a41ed855f0006016c0a4819318961cbc258414980b6316409d81a501c90466001805b15b24f2457e856f0cd6329c127410b801a04241fd801b0232040402d810b168a1f3c5b4410b80b6) (ReplayFast.packedGroup 6 0xa401785610aea0044018856f0cd6140c3f28585099602640738bb680634f240048afb21f61dac073825526e60182017c0290016005c00d93c9006e00bc01890fb202a1dc441a91a50c6246bc0248ca719820cba024c66b0c423efc5334031801200f44fc402fa79227f487d8771106a469431891af015100a600d8017001600440048029005e06d4018851f0a4600f45ae4031994e0044547851d09962a4403991a3150500be008802f0a3e00c411f852316c100c60088b66805f004454a40298016005c00889e90a4600a411f8a0c8037005c005800900364f24017803d00b60692017c05b02e619ac5818523192d006e008805b28ae2a5c291815480270eec5ae400b8012004c00d8031009215d400581db0ac20f4c2c187e30fca1dac87d873f2726029401783f905ea33f43c8864704f224bc029402f800642fc54f400b809200c400d801300220024005802f07f242fc2af83d5049633f431886470f622c52017c011280a2c2a005c55f0026000c00d8049006201742ba83f9005e0dcc0288009081e03b4104801107aa160c3f280d71dd215bc267852b00161c2a028c01100a22c32017c011005e2a3202ec57500222d1c1f9802f805e0142024c0310026002402490bf020201d2024c0130062000c004805b217e2aaa018c0310abe2062018c5770036004c001801100b600c42b083d300ee03942c1813b0fca1f6457e403180b62a5c4a18b508037004c0818009056600c42ba801b03b615841e985830fc61f943b590fb0e7e46449c980a5028204dc0028049280a014e0018aa50ade054a024c0090566040c0ed856107a61f8c3f2876b0e7e46440a08137000a43ec00184310e962a82002cee50009006e018801300360124a028053071615d4008855f0f9e0f542c18b110fca3ba43858691162a1cbc9f140538006004400490bf15050126004801b016e00c200dc01b0202004a00dc0310aea004c001855f003601242c140318026040401883d30ac2004c004805302760394218807480a7000c02d8afd00ee10c4555403180260404018401380a615d400980170022157c1ea85830fca3ba43858691099e15bc295933525e6013c0b481e305a9014e00980170022014c2b084cf0a5615bc37587e50b0615dc04c818480a7004402d803701ba2ca200ec72f02b9004e0098575003a00442af80130aea160c3f787a50fca3ba402980b507f21d9467e8017006e191c02490511522283c59183d504962d9c318872f1efe19ec04240498022035c546401380a60044004805b039e00c400b801d002615dc3b587710fca20d42c38049099617a49b98e3680a7014c2ba801d00a600442af8017003601745aa822316cd01768288053802e00c4004801d002615dc3b888350092472403a404980b61fca018c01100b62da43e78017152d00be1be86bc803b00dc00b80110ac2160c3f2876b21f646449c9835522fa2ada00dc3c90022014c1be86ee802700dc00b80110026016c87d815b13fd00460048031223e0074008801b1dba06f40189127003600740088049005e0124018912700360074008805b1896031476e8fd5049618c49218070809300c4893801b003a004402d8c4b188a147c3de8fd5017500be291802f188500c60248009001a006c00e801100ba3b7401882ef17b500c624b803080bb125c00d801d002204e402e801d0022006c5cd405d8aea006c00e80111892315c13180af0fc500c600e801100363b7409c81e70012286c5288a2d0aba147c02e401b803600c203ac05b00e900c624b803080eb1f3c5de403180ea00c41e4801d06fa002405e8575100e4d843d186470fb6098c93f8bba817b00743e7817280eb125c00e803106fa0f242bb807526c2191c1f8928f283501d600e857700620df41e491a10f461f6c131857300ea03140bb407580b629ec01b82ed180100c60048075086600c203ac031224e007401b807503be0b543e782ed17fd02de1c5855f0aea160c9d287e2810b025404240af8ae617243d48ca708ca11ec38b40a985aa29e203ac4970062449c00e87cf14f100c600e81df006201d42db809383460e72042c37f00f2024a03ac031003a01d404287cf001202a49418baa8153157c00483ff26d246aa038cca700e1024e1138d6f1aea1bcc6b8403183be0b54018801c80eb002403a843300b6007403a87cf190e02160ef85b680eb00743e781df05aa05ca00ec01b003901ce2af800907fe4da4433406b80022b5a00ec01d02f63b741768aba8093083c004402b84fe1024307821f04fe10243078f210486012411082a8803b002400e8573018a077c0788827098e15443c0401d82f627f400dc009001b197c0ef84c701fa01d2005c69120590026004800b01a20784006801b003a068c16a80a9022a15d401590fb0ed61f941e085828057007400581e105aa006c00480d10f9e2cca00ec00b03c20b5400d80090016034400e9405006e024c54393c9158d0076004800b003a040c01b80ae803b006c004800b00e601aa00dc00d001607842b9802b0016006c0fd800d003a0024068855f02fa0f241be80850782014a042c0090016034402d87cf186d006e00581fb0012002c095801d13de2b0c01b8db2801b002c0f0800d0aea006c04282d50012002c06880b70fca1dac87d8b36816f00241318c34810b021400581fb0256)) (q (ReplayFast.packedGroup 6 0x3e0c530876508361e7203dc56707b6016c03d876b1dd2346c38680a5053618c451c908505ca292203dc05b07e202841ed87750f3a3bcc1b68089040201ec0898a8080f7105c03d411382ea16340084089882e15e45408f831e82298433192b3011227f2050c01101421c9454040a180221cc403dc05314f24f2402d8a6b1d0a0f8c03d919d0dda1e6c2e28a4880f70ffc2bc836d24ea20ec3ba86290e264d5c5248345045e2982029c0530021003e1c382fd0f36003c3ce402d805a14bc23780d5005a01ec04f8b7f0a5e2ffc9c987690eda3b943c3811301422f9a089c88d0d96301c9ab8175102a459a050c2f506e62132016c07b01aa04ec06d80df0142035c9c9876d0ece044c02e85210059044e9c9876d0f0e079434d811302d601cc7c180e4814302840898fd700e5044e09d92fb0ed23b9480a92c101ba174407240a180ba04ec97d876d0ece0284016c37f0059028609d92fb0ed23b9428d8fd700e640549ab92c101ba05d407290130716044c80b407b81aa056406d81e500f65014050407b81ce01ec0da805c80f703540f2813b00f6461c07280a106e642d420292c482b3056428d88f082db1a6c17a83731e4d05660b6852f01b603540f48159280a039a0acc13b02b24bea0f4c0d503ca028606e830b01aa0fa480a80a100e505b606a813b0616068c6e9816d08de035406d8e5f03cb1c8c3978073202a037206acb27013e03520f1c13501c50766393808483af372c6b0937d271901b60d6813307c2075c05a8edd03ea039c0bb869b222620c43c3806c83af4f740d681330e8e05dc03b8133035a07ec0a385490f2d074e3938002839f4f240b8418f85ea04ec9e8415785fa44f40ab91c307ca063a0a7c0dd1a3e0392044cd3119f60b740a784a307623542043c09b047a05f2041c52d0111006605582732106020c043833d039e16b42dd83070192452c0f68018839f09cc0e79083010e09cc06385a903a612dc1b48257089d074e84180870156153c23187fb0a31073e06383ad0f8a204406384b9213a4b9208dc37b00b6046c0e6c3750125044e01e8d2280a3044c2a18050800300049e541cb80021ed20e4c0010f11071e000881c838b00049af41c3800232e20dfc001277106f600092ae8373000490e41b380022a9a0d8c001157106b60008a5e8357000452341a980022f2a0d2c001171906660008ac8832700044ed4191800229a20c4c0011835061e0008b4c830b000461f4183800231b20bec00118c905ee0008c8e82ef000453b417380022be20b8c001190505a60008c3282cf000464d415d80022ed20adc001162505560008b9882a700045d6414980022efa0a3c0011449050e0008aea8283000463e413980022f62099c00114a504b60008ad48233000462a41158002311a089c00118b504360008c5c82170004570410980022c0207ec00115fd03e60008a9281ef000457940e7800228da072c00117c9037e0008b7c81bb00045f740db8002300a06bc00117f903560008b2481a300045ab40cf80022db2062c00116bd02f60008b40817700045b240b78002284205ac00113f502be0008b348153000461c409b8002309204cc00116d5024e0008c74811f000464540858002327a03bc00114fd01d60008c3a80e70004602407180023252035c00114e101860008c4e80bf0004616405d80022fda02dc0011f86316a029c3ff0af2106c41d8775239e0804357805e80a300044788c5a809b0fcc6bb402b8c6218fc06f802a80933a0c15540378002309416f8bee8063031c8f040218a6e23c400dc001001a3b7453e934700360092006c4350a6e3b74074800d22ba009200dc57326ea03f407b850d077a0082006c0010ae620740da853703be00340868ca70036156423d84d505621874413817f08ca13ca017c7b9019e00bc24284811d8100be2468eba805300045f78227188d00960128001244500960008a69146e0b84523401d8002291c1728a688037000463e82e91859005e0008c88802700041674011800229f2005c0011931000e9ed80018006005c000400985120f0c08d400380120074009800b0aea006c008800303fe040462b40138006004a00dc0090036007688f801180120074941802f002200a42ba8031051a00740018009006e00945ca4037805e00a400880310c1645fa018c011005215d401881ff005e00dc0018bd70cd62f5404787d0806300a4008802f0aea00dc00b801d00060024557828d004a2b42017c0110ac200a42ba8017000601340ff8a510ade19ac41e8a4e802300a401b801d0012000c00882b3118a2c6c018809b005d00c60018011140e007400484cb0cbe4bf459e402fa5062c22014c037002e007400180110012016c52b8b4515b22f748bf876b0fca197c3e892fd18a50076001801d001615d400d8029006e2f6c146866b18a100a60018a54803b006c00585750006315c0ff801700d5006e00180111685004e00b8ad6801704e4001c01b0012447c00d81010026007487d876b0016006c001800900520eec07390bf045900a6004805b07761f4a00ec01b0202004c9e4801b00062bea009c00b00360074291851f020200440098008803b006c00180110012447c54a401b8016002400b801b005200bc018803d006e4f242ba80090092405400e809280932adc146865f036500c600580170036) (q (ReplayFast.packedGroup 6 0x4c0108089002e0bf402980ab02920fc402080ad010203f405d80850af24d5c8d391cf0e2a05d435789c7057e02a2055c2fd00a64b22053c2b30395020641d8837014d0106009802101120bf40298041013202b404080850e664d5c71986cb02ea069c3ab92fb0dce02a2020c013004244ec00585630112005c1e780530082021436581970152332c065870d01b618c406180bf015611ac42f90908197065c054801300420224170801680830f940ef82fd081a411436992ab207a0d94304804124790206009802101123e0c955866d010102ee33880fc815b1dd477280a7a1da08441f180da81130224393841e8113021404494050291022614991270131013e029805b07aa1edc0a481dd011210044c1804f013202a416d83fb0e361da40428ee5106e15e4365820306ca0bcc056879081131edc0a4805b07aa005c04480a1802e0fc41be8053010a0ad436c80a8812f0264009805b0276040c0d1805306fe01e40eb407f838e0082029d18701420e2c00b836d00fe05241e780850af2014c357838700b640548b280a680ff01fc1c5801680ff01fc0a483f1012e0d5c1c680fd070e016c7e48217014f02642dc800a812f025c050c38d01f9025e457805b0113085c9df800a80ff06747f5407b802603a202ac1910ae6004c2b780e880a301ec050808901c63642027c0470e624d62023c2230c4642cc027838b008e3a0c03f86dd00aa014407e405580aa0d0c704407f9d6e09d41348d8520ce3a02028d0b3008e013c1c58e830ede0d7c04b83430dba38248588fcc809f013c4b7840306da260c02386af21661b148758051010a05248e7883b05960262027c36d012e42cc39781c4808f0e2c03f84091f660ea41b1836505a2028c0918121007e217a020c2c92079009e90081c6803b001c07d8573036a078465380a708f61564328865709aa052c01380f509bd001e07d81fb017607840e3870308260074003857308f63f9c66e82a309aa032c1b3401d81f607ec05d81c70f2a03ec0fd80bb038e1b0c1a6819b20ae0074288854f02fe07ca00ec01d01ae047402083a701f6011c10587a70579011e1d393c50f4e0872020c0fb03f602ec0958041009e04f4023845b036a1d849f981c30c3e1ccc251812e808f011c00e80d7023a03ec0fd80f700c2050410b817a808f007405d812b0082013c09e804701f607ec08180d7029a03fc0ca414d8fd60e5c0de8d830cd211f42458d7e827b14cc65380fb0ae607847f38f7a8257007406b811d278a058208ec0fb0a56058c0a882770ae206ec36440fba30e03ea070c07100ba0fe407040fb81f600740f0811d02560b54005412ba79203e43a38186823b03ec00e92830dca04740cc80af031205b40b4411d85ce02ea07dc0bb01ae03ec17380b281f7035c941805a81df04f408c40bb81f604ac0a680fb280a05ac07787eb01ae007408e80bb01f2042c07e833b06de0bd4891817281773f2404c81870e8e0cec05d414d81f650140b580ef0fd611641e281be823b02f40c2812d00b60ddc1f6833b1086046207dc01d016a035c09981e1230e06b416a874702ed03863c883df24b9035e07080d70026501c01040e19a86035e07d815901f6007406b80e10332447c07e40e181f603bc3f59405003a06f406b80fb01de1faca02810302d606fc070811d25060cec057884302d104760f0809905aa210c00540d781f65014081816b003a035c17081b081af03ec0709405020605ac07787eb023a1e743b581e105aa0b8406a91cd01ad0476170814e81f707041078013023a03ec05b411da0be064407d80b7026a00848658177003a02d433981ad1a3e0ddc3cf8767036a05bc03540fb803a02d433981ad03220ddc22f81e110860b540bb40f5889a4712074c115039e034200ed183003a063429b81d503a2010407a835d023a10e407d814d01d2503c8a3401d831a14dca07927d23b6079440a8531003a476c93e818d03ca14dc40a85310371079636f85370b2a49f4a0791db032b06e400e416b8ba606420acc0ab01de439487f83b3032a066c10e91510bf5044e1bd812c81c702842398d9e814301ec044848908e2364a044c48d09160d1a040c4570e6501ee23b8da5091e11e47644039807244d2024c56707e623ec262879d0d223ba4024870080a70fcc360402180421e7400880531dde284a029cfa7002100860448a6b00220084540888d0e4a298468f833113f900860448a6b079e0fcc20c802106ea2982010c08914d60f3c1f984190042289c778838113f90086008856b002201ec4fe90e30042284c0298a6a804301ec01089fc80f701ec008808114d6028453083730226284c861813501c642f453c4113814229840bc83f7010229ac03d80110ace04ec2df91bf0d5e15e43958a80814300440408a6b0e620204535801100f614bc365838b0ada1bec509869126fd0206008807b07e20204530894b042e1e6c53c84cf0a4e47644468a80810301ec1be817905ea0f540088e4525662a043cd84290582292203dc05b00220224535807b22aa014c509407b802227f4040838700f605d429786cb2026405c8438d228103298400889fd01022a042148a4901120b94535408181120204535407b811201ec5354089885e004203dc07b15024d5c772879b0702467203dc88d0021014e03d80a100224f2453c80531502) (ReplayFast.packedGroup 6 0xd40c88133000a006c05a837d079201340a391a10f361e2c0018035000a006c05a813311764484357858f035901361078025806a0092023c01d028d00d6002861b0069005e00b80470e62202c023c0070006016c07b80650eea01341ee841f208e011c0ae92c100a50136003804d26b2011a026c00300c2016c07b8059009a0b6c3b4813b122a18c43b6878700ba159c2e0405d80b201341e9805b01ee076c02e85a107be011c17a818f044a0384154802304f2430402f406580b603dc02c804d0ed6019416d806080cb001c02c804d07ba0e442fb87fc80b743a4398800680b30164001801700b23b7402e872f0c260b7c02f4059885e005e00b81411016005c0a0872d18fd014e38f8070802f3f0c00b4041872e358200bc01705e201aa00bc0030082016400b804702ca006402f82e100b9005e00b815d008201641c980b109f20134038832b00ba49d43ce83751de5005e020801700a50166020940f00c205741bd80410a6e0fc41e784190f361e74774911302f63f5c26791d900e1014e172805e8083014c02080712586000a029c0f700a6013402383ed06ee210c080817a80a703dc0238377008201c41e781a102ba4e3c27a879d0a8e3ba40884041803a05742bc83f3079e01041c080f6809f0e041bf81148003000407c812d028a05ca000c00101de02f2026cfc30189011e0c1809f18dd01063a48418806b01b4002402da74602f2010c0071dba008400c8004804343ac0e1400f9dba001600e800480130b7c07340058066003c05b8077028e00840d5802d0322001400480e7065605940d6400980ee06441f186ed00121ccc681824d00690026004803586ea06b2002c19107b6159c0ed8133008201347798d2b0f3600d409b8004808304cc1bd8190805b43ac0014021805a43ac010402d85660652007c147016e02d401683db006601dc0208191202a3914099800f0359010602081330722011c024d3770355011e1c882b300421cbc20f81ad047a0de40bc8e1b226a37ba020c57907d605d40bc81ad08020e2c365836507524afa019cfd70005003e00783811de500b60a383f707e20ffc0d68191273201da013c0c70242034407882e5015d005e03280ed0245005606f81fb01a9002e0168138800f1cbc001c01700160c2c001800b0066036c1e880150126009c07e800702920fdc1b982f503fa002c01980db07a20054049802701fa001c0a4817907ee077400b837305ea02a42018727010a4a149ab86470eea1ddc3c7834b21721dfa019c033002e07640138015012603f4003814902f20fdc0ee801700160dcc17a928526ae191c3ba87770f1e0f541a5877f04760b0c47280a88067005c005830b0005005e05380a90016005c1e4801501260fb401380fd12961e6c3c58007029239142c792910109002e02d800b004e03f400a809306f200cc1c883dd1bde3ecc0548015012644d49254033804e03f400a809302ea05e409381488017016c01380330132005c07e80410f3a1dac98c92fb0732002a019c01300421ef40194041804e03f400a8d1f012500ce06d82eb002d009e01383950066008402381c6806701048ae8032808301040544033804e0e540428537002e0f3c93e8149002a024c1fc802706da1064270879a804f013c0138033008f040c00a8093002e004c02d800d05ea0dbc04c91230182002a013c0210066501c029804f008e052404c802700b6005c02482eb01b60f8c3764049809e012400b4053809e005c00a81cc808f011c013c04f002e0f3c00a809307da00cc17a836f004e026402c80db00a620ac418878705c202a44b1814903ba1e441d086910d363f640054059802a024c061941107ce07c40f1800a804f005c0ed801501260164013404f894200ca024c0a900320b8406d4047835e016a019c015012602141fc80330152011c93e814903ba15e402780170e660f3c02480b10d46016c06d82f506de014c4158831106e1e443c3911907421abc9074053a226467c0054049802e0f3c93e8149002a024c04c926b0656469429b804901b618c4465811a809f021401980a9008e49f40a48579002a024c1fc9139080603ac7d983ab0a6e013c4158ee5106e1c5432390c505ae034c77e808d0409013e04c805b1dea444c348800b014604a40648082808f00cc0548015012602141fc8021008e49f40a48579009e005c20189830132080c3ba876b274647c406d404f802a024c00991f9013a016a023c021006602a40428015012600740a481070026016c03f8403130602641e9934d0dc5010600c80528067014c00c82e70041009e00c80da802b00540108033002e0ba401380a8802b010402d8033002e0f248c38149008e026400a80fd0142085c00586d30b71005602380990082461c0a48033002e016c00a800b222620d43d2837b2339011e8c381490066005c1f8804100b63f249e480fd11ce002a019c033008e02a402780fd0172014e16f80da809f461c0a493dd010a15e4019804701520fec02984010082260c04c805b0bc6013a019c08101fa00cc4258098806700840e191870292010402d805303261c9c0428567006602a49d293a30ed245b406d4033a42e0364171877521ae3ba4324864b234a3bd42e6900b0d2a00ca040c021012e0f84200805308390106009802100a6020404c815701fa0104a0481488103)))) (q (q (ReplayFast.packedGroup 5 0x43c2018c031003a056a018c01b030e02bc00980bd05ea000c1ea80310042035413d88a5008d00c60578187002602f417a80f906e600d2016c2f10009007e0c3817902b5000600080bc80370e2c3fa8002802f1c3c019810900362af400b80311605005e00b8aef05e227fa00dc01705d62bba00bc42f0211004632f90c48013461c00d8009037a00447158017003d00262a08008803710d401c4011820600e400840179b4e043c01d8db6802300941cb40098022006c00481031f86005c0128040803f38ac08b8d608023004429788f10021006e08180090129004601c81bc8013002488a80388013004429b801f020a006c80d93950011006e02c801b009a09fc29b8011003e041401682d707620e9c153803f1e7200e201fd06f213a015c0af8393066900b625f80090456429200fc059003601340088039020600fc00f802d05a63e2a016c103009a006c13f92d9005a499201fc067012200b60228f38803f09fc16c82d7287a0d4a008c10300b600fc02c80390a6e15ac00f80cd0096013425a85950cee004200fc10300b600fc01c8537009e017400f806f050e1654260802d001101762b58fbd194e143201fc03f24c9016e0818d55007e3e440484059901a00e2029c2e705da06a201cc0390005014617680d4807343ac0dc82f10006040c00680d1009e054c01c838d0a6e480c03d808f274a1da4415821125f63bd406e81350d22018c094907680730bc4019804f02060094006815301a20454047803902e24e4c3b48ee5234e034c2f781c6809f014488a804e80a30144107801a80a32034027c00321d6083c0dc404d85e20bb45f840498eea3b9493a879b0d69011e38f80ce806319040184039806600f40e3401780fa005a006c103001900d61fa81fc806731e4019402f85d60b940d4402d8e4a1152012c0130009006e17882e7184d004601784ad002d00060098001003a0552000c0110026079c0d180030e3e043400080b3005a04e48f887691dca067a000c5790026079c43187750ed6346c97d91f1014a00049cd81388023004c1788114801f013c0898142801312ac0288016800b006c002801105fa0f940ef800f01ce002416f81ab08120cca004c00f004a00240d540258036004400283e52276022a008c0251fae0042012c1ad004a000c00d8391006a0acc00281fb028e0f940ef872f21d6108405a83b3076e05e41bc823d1c0a00e474c40358092006a012c02501ce0bac0c84025803600149338077000606441e78025035a006c00280b509ea051c0798194804b15e4023401b801e009403b8035000a064400d80b5026601348b28176809b125c0024025804a) (ReplayFast.packedGroup 4 0x485c06993750135005e001810305e2015468d91f1014a4b2c06e4011802200740d94011802e004200fc0030c824eec1da8237003d00460118109002604b40018223021600443b4882b222605cc2b78875092e001a008c013025a0f540018ee506b6469c90b827901a600440cc40238006040c0a1800105d200f40cc4015802a037c0f387b30015008617281a4801f01d418c8188800300740128005001e001c7eb800102ce05c408c9015004100060118001007204b2011d3c9000d003e0168171022a00140068143027e015434d800f1db6375c0f983e7054200a46e3400f805a04540b8869b07aa3f5c002800d028604fc0478153001e008c0be92c105ea4f9a011c02d0046026c002800d278a04540b8869b0286060403c8d69213e357401483e704fe00ac8444023800a00b408a81711fae023c0a9869d242d008601c8172803f0e9c866401b805e00da003c01b01aa007c0038026803f001c00282f101a1006e00382eb01a1001e0038005003602bc0c580028037006c16f80d48037006c86f80028037006c01080f9006202f401180af0066007c06740318dea000a00fc18702b6007c96091030c85008e01880cf0046074a018c01b030e083c0ad83f7004203e400f8403017a0dcc17a92c10eee1e3c1a5823b1dc5001e0188051000e)) (q (ReplayFast.packedGroup 3 0x4eac02492c0801b00740058001000a17c495d8415072e003400886f1095100467cc8cf7053900361cb8001000a17c495d83ad024204942cc800d0de21ba436f8f990086211c08f867d09b20ac2006c4a9072d002600080090009002e0018001000a0064004c5f100350006001800121d6000c000800900261cbc249801e80130024009801105da002a004c00300021cbc3098edd00a5000617880010012054a000c2f10006040c02a800100260454006801100f2005c3ba876b05b6001c76e8069026200a404a8d5c802f0bc4019808f0206000c0009217007a026a006c00d000e0bc4019808f0006005c3b48ee5234e) (q (ReplayFast.packedGroup 2 0x437c0008005224e43ac00587cd000e066416f81b0800f001c005800d002a01cc07281b702710036003800d05be02ca006c01d05be089c00781a48017000488f80048013002c00480028017000c005942b000e000400285f1257606f40068e1b1b0209740e480871c5e0b940cc818904b600746b080430042) (ReplayFast.packedGroup 1 0x614bc000400391e20006001800b000200143e68007001a00cc004400d9a62002c1c382fd24de0ce2005c0070016006a003c71f0446)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32736 : (runProg 6 (evenMask 217) (s32736,get4 s32736 0) p32736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h43 h56 h62 h64 h80 h84 h102 h103 h104 h107 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u103 Z2419 103) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s32736 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z747 u16 16),Z4751,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1580 93),Z5493,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2604 113),(R Z7331 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z163,Z4055,Z163,Z163⟩,⟨(R u93 Z1076 93),(R Z4900 u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,Z5716,Z1831,Z1831⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7521 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z347,Z4199,Z347,Z347⟩,⟨(R u93 Z1287 93),Z5050,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2186,(R (R Z6344 u16 16) u80 80),Z2186,Z2186⟩,(R u124 Z3104 124)⟩,⟨⟨(R Z536 u43 43),Z4451,(R Z536 u43 43),(R Z536 u43 43)⟩,⟨(R u20 Z1430 20),Z5221,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2457 u16 16),(R Z6831 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3856,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4774,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1655 u80 80),Z5532,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u124 Z2671 124),(R (R Z7417 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4102,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1138,Z4926,Z1138,Z1138⟩,⟨Z1860,(R (R Z5970 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u124 Z2976 124),Z7612,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4237 u56 56),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1335,Z5092,Z1335,Z1335⟩,⟨Z2257,Z6424,Z2257,Z2257⟩,(R Z3263 u111 111)⟩,⟨⟨Z559,Z4511,Z559,Z559⟩,⟨(R u29 Z1477 29),Z5248,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2500 49),(R Z6868 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z979,Z4815,Z979,Z979⟩,⟨(R u102 Z1749 102),(R Z5594 u56 56),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u102 Z2776 102),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u102 Z286 102),Z4135,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1160,Z4967,Z1160,Z1160⟩,⟨(R (R (R u103 (R Z2024 u101 101) 103) u104 104) u111 111),(R (R Z6042 u16 16) u80 80),(R (R (R u103 (R Z2024 u101 101) 103) u104 104) u111 111),(R (R (R u103 (R Z2024 u101 101) 103) u104 104) u111 111)⟩,⟨(R u124 Z3030 124),Z7748,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z476,Z4351,Z476,Z476⟩,⟨Z1364,Z5122,Z1364,Z1364⟩,⟨(R u124 Z2285 124),Z6576,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3326⟩,⟨⟨Z595,(R Z4575 u56 56),Z595,Z595⟩,⟨(R u93 Z1497 93),(R Z5309 u56 56),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2518 113),Z7121,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4007,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z998 20),(R Z4845 u56 56),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u107 Z1800 107),Z5653,(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R u103 Z2827 103),(R (R Z7477 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z328,Z4162,Z328,Z328⟩,⟨(R u24 Z1203 24),Z4997,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2151,(R (R Z6309 u16 16) u80 80),Z2151,Z2151⟩,(R u124 Z3086 124)⟩,⟨⟨Z502,Z4403,Z502,Z502⟩,⟨Z1407,(R Z5153 u56 56),Z1407,Z1407⟩,⟨(R u45 Z2333 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3427⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4696 u56 56),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),Z5444,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2555 113),(R Z7214 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3821,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z771 u80 80),Z4756,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1590 93),Z5510,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2614 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z182,Z4066,Z182,Z182⟩,⟨Z1091,Z4908,Z1091,Z1091⟩,⟨Z1835,(R Z5743 u56 56),Z1835,Z1835⟩,⟨(R u113 Z2933 113),(R Z7551 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z357,Z4206,Z357,Z357⟩,⟨Z1304,Z5060,Z1304,Z1304⟩,⟨(R u107 Z2224 107),Z6352,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z543,Z4466,Z543,Z543⟩,⟨Z1445,Z5225,Z1445,Z1445⟩,⟨(R (R Z2461 u16 16) u64 64),Z6841,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,Z4783,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5541,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2688 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z255,(R Z4106 u56 56),Z255,Z255⟩,⟨(R Z1143 u88 88),(R Z4933 u56 56),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1868,Z5978,Z1868,Z1868⟩,⟨(R u124 Z2988 124),(R Z7631 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4251,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1348,Z5101,Z1348,Z1348⟩,⟨(R u107 Z2270 107),(R Z6446 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3299⟩,⟨⟨Z569,Z4527,Z569,Z569⟩,⟨(R u93 Z1485 93),Z5258,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3979,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z984 u84 84),(R Z4822 u56 56),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u102 Z1755 102),(R Z5604 u56 56),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2802,(R (R Z7459 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z290,Z4139,Z290,Z290⟩,⟨Z1187,Z4974,Z1187,Z1187⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R Z6110 u16 16) u80 80),(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,⟨(R u124 Z3034 124),(R Z7770 u104 104),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z486,Z4367,Z486,Z486⟩,⟨Z1380,Z5128,Z1380,Z1380⟩,⟨(R u45 Z2301 45),(R Z6604 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3352⟩,⟨⟨Z606,Z4654,Z606,Z606⟩,⟨(R u29 Z1501 29),Z5424,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2524 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4030,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u20 Z1002 20) 24),Z4854,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1819,Z5662,Z1819,Z1819⟩,⟨Z2831,(R (R Z7484 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z332,Z4171,Z332,Z332⟩,⟨(R u24 Z1209 24),Z5005,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2158,(R (R Z6314 u16 16) u80 80),Z2158,Z2158⟩,(R u124 Z3091 124)⟩,⟨⟨Z506,(R Z4407 u56 56),Z506,Z506⟩,⟨Z1411,Z5177,Z1411,Z1411⟩,⟨(R u109 Z2356 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3451⟩,⟨⟨(R Z694 u16 16),Z4733,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1552 u126 126),Z5453,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2574,Z7245,Z2574,Z2574⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3845,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z776 u111 111),Z4763,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u93 Z1594 93),(R Z5517 u56 56),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2626,(R (R Z7405 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z190 u84 84),Z4073,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u24 Z1099 24),Z4914,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1840,(R Z5770 u56 56),Z1840,Z1840⟩,⟨Z2946,(R Z7566 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u24 Z365 24),Z4213,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1317,Z5066,Z1317,Z1317⟩,⟨(R (R u107 Z2236 107) u111 111),Z6378,(R (R u107 Z2236 107) u111 111),(R (R u107 Z2236 107) u111 111)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u107 Z547 107),Z4471,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u124 Z1452 124),Z5234,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6849,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z930 u84 84),Z4802,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5550,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2734,(R (R Z7442 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z275,Z4119,Z275,Z275⟩,⟨(R Z1147 u88 88),Z4954,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 Z1968 102),Z5992,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3012,(R (R Z7711 u64 64) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z447 65),Z4318,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,Z5105,Z1354,Z1354⟩,⟨(R u107 Z2275 107),(R Z6532 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u124 Z3309 124)⟩,⟨⟨Z580,(R Z4538 u56 56),Z580,Z580⟩,⟨(R u93 Z1489 93),Z5267,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2510 113),(R Z6984 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3989,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u20 Z990 20) 24),Z4831,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1765,(R Z5613 u56 56),Z1765,Z1765⟩,⟨(R u103 Z2816 103),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z294,Z4144,Z294,Z294⟩,⟨Z1193,Z4981,Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z6238,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3043,(R Z7797 u104 104),Z3043,Z3043⟩⟩,⟨⟨Z492,Z4374,Z492,Z492⟩,⟨Z1391,Z5137,Z1391,Z1391⟩,⟨(R u109 Z2316 109),(R Z6672 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3375⟩,⟨⟨(R Z614 u80 80),(R Z4658 u56 56),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1505 29),Z5431,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2530 49),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4034 u56 56),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z4863,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1823,(R Z5689 u56 56),Z1823,Z1823⟩,⟨Z2867,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u103 Z336 103),(R Z4176 u56 56),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 (R u20 Z1218 20) 24),Z5014,(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z2171,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2171,Z2171⟩,(R u124 Z3096 124)⟩,⟨⟨Z510,Z4422,Z510,Z510⟩,⟨(R u20 Z1415 20),Z5208,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2362 109),Z6799,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3458⟩,⟨⟨(R Z718 u80 80),Z4738,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5460 u56 56),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2578 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3852,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4770,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5525,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2660,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z194,Z4079,Z194,Z194⟩,⟨(R u24 Z1108 24),Z4922,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1853,(R Z5843 u56 56),Z1853,Z1853⟩,⟨(R u62 Z2964 62),(R Z7587 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z380,Z4226,Z380,Z380⟩,⟨Z1328,Z5088,Z1328,Z1328⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6400 u64 64),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R Z3258 u111 111)⟩,⟨⟨Z555,Z4494,Z555,Z555⟩,⟨(R u29 Z1468 29),Z5242,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2492 49),(R Z6856 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,(R Z4809 u56 56),Z934,Z934⟩,⟨(R Z1733 u38 38),(R Z5577 u56 56),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2764,(R (R Z7446 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u102 Z282 102),Z4124,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1152 24),Z4961,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z6006,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R (R Z3023 u43 43) u60 60),(R Z7731 u64 64),(R (R Z3023 u43 43) u60 60),(R (R Z3023 u43 43) u60 60)⟩⟩,⟨⟨Z466,Z4328,Z466,Z466⟩,⟨Z1358,Z5114,Z1358,Z1358⟩,⟨(R u124 Z2280 124),Z6544,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3321⟩,⟨⟨(R Z587 u16 16),Z4552,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1493 93),Z5276,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3999,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R u20 Z994 20) 24),Z4838,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R (R Z1791 u39 39) u43 43),Z5637,(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,⟨Z2820,(R (R Z7470 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z308,Z4150,Z308,Z308⟩,⟨(R Z1197 u88 88),Z4990,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3082 124)⟩,⟨⟨Z498,Z4380,Z498,Z498⟩,⟨Z1400,(R Z5144 u56 56),Z1400,Z1400⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u111 111),(R (R Z6764 u16 16) u80 80),(R (R u109 (R Z2328 u101 101) 109) u111 111),(R (R u109 (R Z2328 u101 101) 109) u111 111)⟩,Z3417⟩,⟨⟨Z618,Z4671,Z618,Z618⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5438,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2551 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4048,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1042,(R Z4885 u56 56),Z1042,Z1042⟩,⟨Z1827,(R Z5704 u56 56),Z1827,Z1827⟩,⟨(R Z2887 u104 104),Z7497,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z343,Z4194,Z343,Z343⟩,⟨(R u29 Z1267 29),Z5037,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2180,(R (R Z6328 u16 16) u80 80),Z2180,Z2180⟩,(R u124 Z3100 124)⟩,⟨⟨Z518,Z4431,Z518,Z518⟩,⟨(R u20 Z1421 20),Z5212,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2398 45),Z6812,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3465⟩,⟨⟨Z722,Z4744,Z722,Z722⟩,⟨(R u29 Z1566 29),(R Z5469 u56 56),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2590 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3813,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z748 u16 16),Z4753,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),(R Z5499 u56 56),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2605 113),(R Z7345 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z172,Z4062,Z172,Z172⟩,⟨(R u93 Z1077 93),Z4904,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,Z5733,Z1832,Z1832⟩,⟨(R (R Z2892 u88 88) u104 104),Z7536,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z353,Z4200,Z353,Z353⟩,⟨(R u93 Z1292 93),(R Z5053 u56 56),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2188,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2188,Z2188⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z539,Z4452,Z539,Z539⟩,⟨Z1440,Z5222,Z1440,Z1440⟩,⟨(R (R Z2458 u16 16) u64 64),Z6832,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3857,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4777,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5535,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2677 u84 84),(R (R Z7418 u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z244 u101 101),Z4103,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1139,Z4927,Z1139,Z1139⟩,⟨Z1864,(R (R Z5972 u16 16) u80 80),Z1864,Z1864⟩,⟨Z2982,(R Z7617 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4238 u56 56),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1341,Z5095,Z1341,Z1341⟩,⟨Z2260,Z6426,Z2260,Z2260⟩,(R u124 Z3295 124)⟩,⟨⟨Z565,Z4514,Z565,Z565⟩,⟨(R u29 Z1478 29),Z5251,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u49 Z2502 49),(R Z6873 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3927,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,Z4816,Z980,Z980⟩,⟨(R u102 Z1750 102),Z5598,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u102 Z2779 102),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z287,Z4136,Z287,Z287⟩,⟨Z1161,Z4968,Z1161,Z1161⟩,⟨(R (R (R u103 (R Z2025 u101 101) 103) u104 104) u111 111),Z6046,(R (R (R u103 (R Z2025 u101 101) 103) u104 104) u111 111),(R (R (R u103 (R Z2025 u101 101) 103) u104 104) u111 111)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7753 u64 64),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z477,Z4352,Z477,Z477⟩,⟨Z1369,(R Z5123 u56 56),Z1369,Z1369⟩,⟨(R u124 Z2287 124),Z6578,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3331⟩,⟨⟨Z599,(R Z4576 u56 56),Z599,Z599⟩,⟨(R u93 Z1498 93),Z5418,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2519 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4010,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z999 20),Z4848,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u107 (R u103 Z1808 103) 107),Z5656,(R u107 (R u103 Z1808 103) 107),(R u107 (R u103 Z1808 103) 107)⟩,⟨Z2828,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z329,Z4163,Z329,Z329⟩,⟨(R u24 Z1204 24),(R Z4998 u56 56),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2152,(R (R Z6310 u16 16) u80 80),Z2152,Z2152⟩,(R u124 Z3087 124)⟩,⟨⟨Z503,Z4404,Z503,Z503⟩,⟨Z1408,Z5156,Z1408,Z1408⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3430⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4707,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z5447,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2556 113),Z7216,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4757,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1591 93),Z5511,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2615 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z185,Z4067,Z185,Z185⟩,⟨Z1095,Z4909,Z1095,Z1095⟩,⟨Z1836,Z5746,Z1836,Z1836⟩,⟨(R u113 Z2934 113),Z7554,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4207,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1307,Z5061,Z1307,Z1307⟩,⟨(R u107 Z2229 107),Z6358,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z544,Z4467,Z544,Z544⟩,⟨(R u124 Z1446 124),Z5228,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2473,Z6842,Z2473,Z2473⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,Z4799,Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5544,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2708 113),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z258,(R Z4107 u56 56),Z258,Z258⟩,⟨(R Z1144 u88 88),Z4936,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1869 u104 104),Z5980,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2992,Z7694,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z434 65),Z4252,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,Z5102,Z1350,Z1350⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6504 u104 104),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3300⟩,⟨⟨Z573,Z4534,Z573,Z573⟩,⟨(R u93 Z1486 93),Z5261,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2507 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3980,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z985 u84 84),Z4825,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u102 Z1756 102),Z5607,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2805,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2805,Z2805⟩⟩,⟨⟨(R u102 Z291 102),Z4140,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1190,(R Z4975 u56 56),Z1190,Z1190⟩,⟨Z2048,Z6146,Z2048,Z2048⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7775 u64 64) u104 104),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z488,Z4368,Z488,Z488⟩,⟨Z1381,Z5131,Z1381,Z1381⟩,⟨(R u45 Z2302 45),(R Z6608 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3359⟩,⟨⟨Z611,Z4655,Z611,Z611⟩,⟨(R u29 Z1502 29),Z5426,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2525 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4031,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1003 20),(R Z4855 u56 56),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1820,Z5665,Z1820,Z1820⟩,⟨(R u103 Z2832 103),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z333 103),Z4172,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5007,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2159,(R (R Z6316 u16 16) u80 80),Z2159,Z2159⟩,(R u124 Z3092 124)⟩,⟨⟨Z507,Z4418,Z507,Z507⟩,⟨Z1412,(R Z5183 u56 56),Z1412,Z1412⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6791 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3452⟩,⟨⟨(R Z695 u16 16),Z4734,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1553,Z5454,Z1553,Z1553⟩,⟨Z2575,Z7280,Z2575,Z2575⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z830,(R Z4764 u56 56),Z830,Z830⟩,⟨(R u93 Z1595 93),Z5520,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2628,(R (R Z7406 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z191 u84 84),Z4074,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1102,Z4916,Z1102,Z1102⟩,⟨Z1846,Z5773,Z1846,Z1846⟩,⟨(R u62 Z2952 62),Z7581,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z366,Z4215,Z366,Z366⟩,⟨Z1321,Z5068,Z1321,Z1321⟩,⟨(R (R u107 Z2237 107) u111 111),Z6380,(R (R u107 Z2237 107) u111 111),(R (R u107 Z2237 107) u111 111)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u107 Z548 107),Z4475,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u124 Z1455 124),Z5236,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z6850,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z931 u84 84),Z4803,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5567,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u62 Z2743 62),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z276,Z4121,Z276,Z276⟩,⟨Z1148,Z4955,Z1148,Z1148⟩,⟨(R u102 Z1969 102),Z5996,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3017,Z7715,Z3017,Z3017⟩⟩,⟨⟨Z455,Z4322,Z455,Z455⟩,⟨Z1355,Z5108,Z1355,Z1355⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6536,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R Z3314 u126 126)⟩,⟨⟨Z581,(R Z4539 u56 56),Z581,Z581⟩,⟨(R u93 Z1490 93),Z5270,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2511 113),Z6985,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3642⟩⟩,⟨⟨⟨Z88,Z3990,Z88,Z88⟩,⟨(R u20 Z991 20),Z4833,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z1786 u39 39) u43 43),Z5616,(R (R Z1786 u39 39) u43 43),(R (R Z1786 u39 39) u43 43)⟩,⟨Z2817,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2817,Z2817⟩⟩,⟨⟨Z300,Z4146,Z300,Z300⟩,⟨Z1194,Z4984,Z1194,Z1194⟩,⟨(R u109 Z2116 109),Z6242,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u107 Z3044 107),(R (R Z7802 u64 64) u104 104),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z495,Z4377,Z495,Z495⟩,⟨Z1394,Z5138,Z1394,Z1394⟩,⟨(R u109 Z2317 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3382⟩,⟨⟨Z615,(R Z4659 u56 56),Z615,Z615⟩,⟨(R u29 Z1506 29),Z5432,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2532 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4035 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),(R Z4864 u56 56),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1824,Z5692,Z1824,Z1824⟩,⟨Z2868,Z7490,Z2868,Z2868⟩⟩,⟨⟨Z340,Z4186,Z340,Z340⟩,⟨Z1254,Z5016,Z1254,Z1254⟩,⟨Z2176,(R (R Z6321 u16 16) u80 80),Z2176,Z2176⟩,(R u124 Z3097 124)⟩,⟨⟨Z511,Z4426,Z511,Z511⟩,⟨Z1416,Z5209,Z1416,Z1416⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6803,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3460⟩,⟨⟨(R Z719 u80 80),Z4739,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1557 29),Z5463,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2586 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3853,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4771,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1645,Z5527,Z1645,Z1645⟩,⟨(R u124 Z2662 124),(R (R Z7412 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4083,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1111 24),Z4923,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1854,Z5846,Z1854,Z1854⟩,⟨(R u62 Z2965 62),Z7602,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4227,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1329,Z5089,Z1329,Z1329⟩,⟨Z2242,Z6406,Z2242,Z2242⟩,Z3259⟩,⟨⟨(R u107 Z556 107),Z4495,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1471 29),(R Z5243 u56 56),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2493 49),(R Z6857 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,Z4812,Z936,Z936⟩,⟨(R Z1734 u38 38),Z5580,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u102 Z2770 102),(R (R Z7447 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u102 Z283 102),Z4130,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1154 24),(R Z4962 u56 56),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z6008,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨(R (R Z3024 u43 43) u60 60),(R Z7741 u104 104),(R (R Z3024 u43 43) u60 60),(R (R Z3024 u43 43) u60 60)⟩⟩,⟨⟨Z471,Z4341,Z471,Z471⟩,⟨Z1359,Z5116,Z1359,Z1359⟩,⟨(R u124 Z2282 124),Z6548,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3323⟩,⟨⟨(R Z588 u16 16),Z4563,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5294 u56 56),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2515 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4002,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 (R u20 Z995 20) 24),Z4839,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨(R u107 (R u103 Z1796 103) 107),(R Z5643 u56 56),(R u107 (R u103 Z1796 103) 107),(R u107 (R u103 Z1796 103) 107)⟩,⟨(R u103 Z2821 103),(R (R Z7471 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z314,Z4151,Z314,Z314⟩,⟨(R Z1198 u88 88),Z4991,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2136,(R (R Z6298 u16 16) u80 80),Z2136,Z2136⟩,(R u124 Z3083 124)⟩,⟨⟨Z499,Z4384,Z499,Z499⟩,⟨Z1402,Z5147,Z1402,Z1402⟩,⟨Z2329,(R Z6771 u104 104),Z2329,Z2329⟩,Z3418⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4693 u56 56),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5439 u56 56),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2552 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3737⟩⟩,⟨⟨⟨Z159,Z4050,Z159,Z159⟩,⟨(R u29 Z1044 29),Z4888,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5710,Z1828,Z1828⟩,⟨(R Z2888 u88 88),Z7498,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u103 Z344 103),Z4196,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1278,(R Z5038 u56 56),Z1278,Z1278⟩,⟨Z2183,(R (R Z6330 u16 16) u80 80),Z2183,Z2183⟩,(R u124 Z3101 124)⟩,⟨⟨Z524,Z4442,Z524,Z524⟩,⟨(R u20 Z1424 20),Z5215,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2435,Z6815,Z2435,Z2435⟩,Z3467⟩,⟨⟨Z724,Z4746,Z724,Z724⟩,⟨(R u29 Z1567 29),Z5472,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2591 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3816,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z750,Z4754,Z750,Z750⟩,⟨(R u93 Z1582 93),Z5502,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2612 113),(R Z7352 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z176,Z4063,Z176,Z176⟩,⟨(R u93 Z1082 93),Z4906,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1833,(R Z5734 u56 56),Z1833,Z1833⟩,⟨(R u49 Z2895 49),(R Z7538 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z354,Z4202,Z354,Z354⟩,⟨(R u93 Z1293 93),Z5058,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2219 107),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z541,(R Z4454 u56 56),Z541,Z541⟩,⟨Z1442,Z5223,Z1442,Z1442⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6838 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,Z4779,Z883,Z883⟩,⟨(R (R Z1657 u80 80) u88 88),Z5537,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2682 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z247,Z4104,Z247,Z247⟩,⟨Z1140,Z4930,Z1140,Z1140⟩,⟨(R Z1865 u104 104),Z5974,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u124 Z2986 124),Z7620,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4239 u56 56),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1344,Z5097,Z1344,Z1344⟩,⟨(R (R Z2266 u43 43) u60 60),Z6428,(R (R Z2266 u43 43) u60 60),(R (R Z2266 u43 43) u60 60)⟩,(R u124 Z3296 124)⟩,⟨⟨Z567,Z4515,Z567,Z567⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5254 u56 56),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2504 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3975,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z981,Z4819,Z981,Z981⟩,⟨(R u102 Z1751 102),Z5601,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2782 u126 126),(R (R Z7454 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u102 Z288 102),Z4137,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1164,Z4969,Z1164,Z1164⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R Z6070 u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R u124 Z3032 124),(R Z7758 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z478,(R Z4354 u56 56),Z478,Z478⟩,⟨Z1370,Z5126,Z1370,Z1370⟩,⟨(R u124 Z2288 124),Z6580,(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3337⟩,⟨⟨Z600,Z4587,Z600,Z600⟩,⟨(R u93 Z1499 93),Z5419,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2521 113),(R Z7180 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4022,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u20 Z1000 20) 24),Z4849,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R u107 (R u103 Z1809 103) 107),Z5658,(R u107 (R u103 Z1809 103) 107),(R u107 (R u103 Z1809 103) 107)⟩,⟨(R u103 Z2829 103),(R (R Z7481 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z330 103),Z4164,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5001,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2156,(R (R Z6312 u16 16) u80 80),Z2156,Z2156⟩,(R u124 Z3089 124)⟩,⟨⟨Z504,(R Z4405 u56 56),Z504,Z504⟩,⟨Z1409,Z5173,Z1409,Z1409⟩,⟨(R u45 Z2336 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3433⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4719 u56 56),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),Z5449,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2557 113),Z7224,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4758,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1592 93),Z5514,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2616 113),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4070,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u24 Z1096 24),Z4910,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1837,(R Z5749 u56 56),Z1837,Z1837⟩,⟨(R u113 Z2939 113),(R Z7556 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z360,Z4210,Z360,Z360⟩,⟨Z1310,Z5062,Z1310,Z1310⟩,⟨(R u107 Z2231 107),Z6360,(R u107 Z2231 107),(R u107 Z2231 107)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R u107 Z545 107),Z4469,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u124 Z1449 124),Z5230,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R Z2482 u104 104) u111 111),(R Z6847 u64 64),(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z4800,Z928,Z928⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5546,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2720 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z261,Z4117,Z261,Z261⟩,⟨(R Z1145 u88 88),Z4952,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1870 u104 104),Z5986,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2997 u126 126),(R Z7696 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4314,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1351,Z5103,Z1351,Z1351⟩,⟨(R u107 Z2272 107),Z6508,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u124 Z3307 124)⟩,⟨⟨Z575,Z4535,Z575,Z575⟩,⟨(R u93 Z1487 93),Z5263,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3982,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z986 u84 84),Z4827,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u102 Z1757 102),Z5610,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u102 Z292 102),Z4142,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1191,Z4978,Z1191,Z1191⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R Z6233 u16 16) u80 80),(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨Z3038,Z7776,Z3038,Z3038⟩⟩,⟨⟨Z489,Z4369,Z489,Z489⟩,⟨Z1383,Z5133,Z1383,Z1383⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6616 u104 104),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3372⟩,⟨⟨(R Z612 u80 80),Z4656,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1503 29),(R Z5427 u56 56),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2527 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1004 20),Z4858,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1821,Z5667,Z1821,Z1821⟩,⟨(R u103 Z2833 103),(R (R Z7486 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z334,(R Z4174 u56 56),Z334,Z334⟩,⟨(R u24 (R u20 Z1213 20) 24),(R Z5008 u56 56),(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z2161,(R (R (R Z6317 u16 16) u80 80) u104 104),Z2161,Z2161⟩,(R u124 Z3093 124)⟩,⟨⟨Z508,Z4419,Z508,Z508⟩,⟨Z1413,Z5186,Z1413,Z1413⟩,⟨(R u109 Z2359 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3454⟩,⟨⟨Z714,Z4736,Z714,Z714⟩,⟨(R u29 Z1554 29),Z5457,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2576 49),(R Z7291 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3848,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4767,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,Z5521,Z1604,Z1604⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7408 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z192 u84 84),Z4075,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1105,(R Z4917 u56 56),Z1105,Z1105⟩,⟨Z1847,Z5782,Z1847,Z1847⟩,⟨(R u62 Z2953 62),Z7582,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u24 Z369 24),Z4216,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1323,(R Z5069 u56 56),Z1323,Z1323⟩,⟨(R (R u107 Z2238 107) u111 111),(R Z6397 u64 64),(R (R u107 Z2238 107) u111 111),(R (R u107 Z2238 107) u111 111)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u107 Z551 107),Z4486,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u124 Z1458 124),Z5237,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z6853,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z932 u84 84),Z4806,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5568 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z7444 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R u102 Z277 102),Z4122,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1149 24),Z4956,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),(R Z6000 u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨(R (R Z3020 u43 43) u60 60),(R Z7717 u64 64),(R (R Z3020 u43 43) u60 60),(R (R Z3020 u43 43) u60 60)⟩⟩,⟨⟨Z459,Z4326,Z459,Z459⟩,⟨Z1356,Z5110,Z1356,Z1356⟩,⟨(R u107 Z2277 107),(R Z6540 u104 104),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3317⟩,⟨⟨Z585,Z4550,Z585,Z585⟩,⟨(R u93 Z1491 93),Z5272,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2512 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3992,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z992 20),(R Z4834 u56 56),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z1787 u39 39) u43 43),Z5633,(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨Z2818,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z2818,Z2818⟩⟩,⟨⟨Z302,Z4147,Z302,Z302⟩,⟨(R Z1195 u88 88),Z4986,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u107 Z2121 107) 109),Z6270,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨(R u124 Z3079 124),(R (R Z7807 u64 64) u104 104),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z496,Z4378,Z496,Z496⟩,⟨Z1395,Z5141,Z1395,Z1395⟩,⟨(R u109 Z2323 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3384⟩,⟨⟨(R Z616 u80 80),(R Z4660 u56 56),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5433,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2549 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z4867,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1825,(R Z5698 u56 56),Z1825,Z1825⟩,⟨Z2871,Z7494,Z2871,Z2871⟩⟩,⟨⟨(R u103 Z341 103),Z4187,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1255 29),(R Z5017 u56 56),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2177,(R (R Z6322 u16 16) u80 80),Z2177,Z2177⟩,(R u124 Z3098 124)⟩,⟨⟨Z512,Z4427,Z512,Z512⟩,⟨(R u20 Z1418 20),Z5210,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2385 45),(R Z6805 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3462⟩,⟨⟨(R Z720 u80 80),Z4740,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1564 29),Z5466,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2587 49),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4772,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5528 u56 56),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u124 Z2665 124),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4094,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1127,Z4924,Z1127,Z1127⟩,⟨Z1858,(R Z5849 u56 56),Z1858,Z1858⟩,⟨(R Z2970 u60 60),(R Z7604 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4234,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1330,Z5090,Z1330,Z1330⟩,⟨Z2253,Z6416,Z2253,Z2253⟩,(R Z3260 u111 111)⟩,⟨⟨(R u107 Z557 107),(R Z4498 u56 56),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1473 29),Z5246,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2496 49),(R (R Z6862 u64 64) u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z941 20),Z4813,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1735 u38 38),(R Z5583 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u102 Z2772 102),(R (R Z7450 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z284,Z4132,Z284,Z284⟩,⟨(R u24 Z1155 24),Z4965,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z6026 u64 64),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7742 u104 104),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z472,Z4342,Z472,Z472⟩,⟨Z1360,Z5117,Z1360,Z1360⟩,⟨Z2283,(R Z6572 u104 104),Z2283,Z2283⟩,Z3324⟩,⟨⟨(R Z591 u16 16),Z4571,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1495 93),Z5297,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4003,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 (R u20 Z996 20) 24),Z4842,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R u103 Z1798 103),Z5646,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2822,(R (R Z7472 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨Z317,Z4152,Z317,Z317⟩,⟨(R Z1199 u88 88),Z4992,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2146,(R (R Z6300 u16 16) u80 80),Z2146,Z2146⟩,(R u124 Z3084 124)⟩,⟨⟨Z500,Z4393,Z500,Z500⟩,⟨Z1403,Z5150,Z1403,Z1403⟩,⟨(R u45 Z2330 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3422⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4694 u56 56),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z5442,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2553 113),Z7202,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4051,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1065,(R Z4894 u56 56),Z1065,Z1065⟩,⟨Z1829,Z5712,Z1829,Z1829⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7500 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z345 103),Z4197,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1281 93),Z5041,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2184,(R (R Z6334 u16 16) u80 80),Z2184,Z2184⟩,(R u124 Z3102 124)⟩,⟨⟨Z529,Z4443,Z529,Z529⟩,⟨Z1425,Z5217,Z1425,Z1425⟩,⟨Z2440,(R Z6817 u64 64),Z2440,Z2440⟩,Z3506⟩,⟨⟨(R Z745 u16 16),(R Z4747 u56 56),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1568 29),Z5489,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2602 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3820,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z767,Z4755,Z767,Z767⟩,⟨(R u93 Z1583 93),(R Z5505 u56 56),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2613 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z178,Z4065,Z178,Z178⟩,⟨(R u93 Z1083 93),Z4907,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,Z5737,Z1834,Z1834⟩,⟨(R u113 Z2927 113),Z7546,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4203,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1299 93),Z5059,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2223 107),Z6350,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u107 Z542 107),(R Z4455 u56 56),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u124 Z1443 124),Z5224,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6840 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z894 20),(R Z4780 u56 56),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5538 u56 56),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2687 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z249,(R Z4105 u56 56),Z249,Z249⟩,⟨(R Z1142 u88 88),Z4932,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1866 u104 104),Z5976,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u124 Z2987 124),(R Z7622 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4250,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,(R Z5098 u56 56),Z1347,Z1347⟩,⟨(R u107 Z2269 107),(R Z6445 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u124 Z3297 124)⟩,⟨⟨Z568,Z4525,Z568,Z568⟩,⟨(R u93 Z1484 93),Z5257,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2505 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3978,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z983 u84 84),Z4821,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1754,Z5603,Z1754,Z1754⟩,⟨Z2787,(R (R Z7455 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u102 Z289 102),Z4138,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1186,Z4972,Z1186,Z1186⟩,⟨(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u111 111),Z6078,(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u111 111),(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u111 111)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7769 u104 104),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z483,Z4366,Z483,Z483⟩,⟨Z1376,Z5127,Z1376,Z1376⟩,⟨(R u45 Z2297 45),(R Z6597 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3339⟩,⟨⟨Z605,Z4588,Z605,Z605⟩,⟨Z1500,Z5420,Z1500,Z1500⟩,⟨(R u49 Z2523 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4023,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z4852,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1818,(R Z5659 u56 56),Z1818,Z1818⟩,⟨(R u103 Z2830 103),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z331,Z4170,Z331,Z331⟩,⟨(R u24 (R u20 Z1207 20) 24),Z5002,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z2157,(R (R Z6313 u16 16) u80 80),Z2157,Z2157⟩,(R u124 Z3090 124)⟩,⟨⟨Z505,(R Z4406 u56 56),Z505,Z505⟩,⟨Z1410,(R Z5174 u56 56),Z1410,Z1410⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6787 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3434⟩,⟨⟨Z671,(R Z4720 u56 56),Z671,Z671⟩,⟨(R u93 Z1534 93),(R Z5450 u56 56),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2558 113),(R Z7240 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3842,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4761,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1593 93),Z5516,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2617 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z189,Z4071,Z189,Z189⟩,⟨(R u24 Z1098 24),Z4911,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1838,Z5769,Z1838,Z1838⟩,⟨Z2942,(R Z7565 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u24 Z363 24),Z4211,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1311,Z5063,Z1311,Z1311⟩,⟨(R u107 Z2235 107),Z6374,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3211⟩,⟨⟨Z546,Z4470,Z546,Z546⟩,⟨Z1451,(R Z5231 u56 56),Z1451,Z1451⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),(R Z6848 u104 104),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z929,Z4801,Z929,Z929⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5547 u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2731 u101 101),(R (R Z7438 u16 16) u80 80),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R Z270 u38 38),Z4118,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1146,Z4953,Z1146,Z1146⟩,⟨(R (R Z1894 u38 38) u39 39),Z5988,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2999,(R Z7704 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z446 65),Z4316,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,Z5104,Z1353,Z1353⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6510,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u124 Z3308 124)⟩,⟨⟨Z579,Z4536,Z579,Z579⟩,⟨(R u93 Z1488 93),(R Z5264 u56 56),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2509 113),(R Z6970 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3983,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z988,Z4828,Z988,Z988⟩,⟨Z1762,Z5612,Z1762,Z1762⟩,⟨Z2815,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u102 Z293 102),Z4143,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1192,Z4980,Z1192,Z1192⟩,⟨(R u109 (R u107 Z2110 107) 109),(R (R Z6234 u16 16) u80 80),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨(R u107 Z3041 107),(R Z7781 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z491,Z4370,Z491,Z491⟩,⟨Z1388,(R Z5134 u56 56),Z1388,Z1388⟩,⟨(R u109 Z2314 109),(R Z6624 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3373⟩,⟨⟨(R Z613 u80 80),(R Z4657 u56 56),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5430,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2528 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4033 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1005 20),Z4861,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1822,(R Z5668 u56 56),Z1822,Z1822⟩,⟨Z2835,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2835,Z2835⟩⟩,⟨⟨(R u103 Z335 103),(R Z4175 u56 56),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1215 24),Z5011,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2170,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2170,Z2170⟩,(R u124 Z3095 124)⟩,⟨⟨Z509,Z4420,Z509,Z509⟩,⟨Z1414,(R Z5189 u56 56),Z1414,Z1414⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6795,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3456⟩,⟨⟨Z715,Z4737,Z715,Z715⟩,⟨(R u29 Z1555 29),Z5459,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2577 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3850,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4769,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z5522,Z1606,Z1606⟩,⟨(R u124 Z2659 124),(R (R Z7409 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z193 u84 84),Z4078,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u24 Z1107 24),Z4920,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1848,(R Z5785 u56 56),Z1848,Z1848⟩,⟨(R u62 Z2963 62),Z7585,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u24 Z372 24),Z4225,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1327,Z5072,Z1327,Z1327⟩,⟨(R (R u107 Z2240 107) u111 111),(R Z6398 u64 64),(R (R u107 Z2240 107) u111 111),(R (R u107 Z2240 107) u111 111)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u107 Z554 107),Z4487,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1460 u84 84),Z5240,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u49 Z2490 49),(R Z6855 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z933 u84 84),Z4808,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1712,Z5571,Z1712,Z1712⟩,⟨(R u102 Z2763 102),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z281,Z4123,Z281,Z281⟩,⟨(R u24 Z1151 24),Z4959,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),Z6004,(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨(R (R Z3022 u43 43) u60 60),(R Z7722 u64 64),(R (R Z3022 u43 43) u60 60),(R (R Z3022 u43 43) u60 60)⟩⟩,⟨⟨Z465,Z4327,Z465,Z465⟩,⟨Z1357,(R Z5111 u56 56),Z1357,Z1357⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6541,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3318⟩,⟨⟨(R Z586 u16 16),Z4551,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5273 u56 56),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2513 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3994,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z993 20),Z4837,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1788 u39 39),(R Z5634 u56 56),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u103 Z2819 103),(R (R Z7468 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z305,Z4148,Z305,Z305⟩,⟨(R Z1196 u88 88),(R Z4987 u56 56),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u107 Z2122 107) 109),(R (R Z6294 u16 16) u80 80),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,(R u124 Z3080 124)⟩,⟨⟨Z497,Z4379,Z497,Z497⟩,⟨Z1396,Z5143,Z1396,Z1396⟩,⟨(R u109 Z2324 109),(R Z6756 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3385⟩,⟨⟨(R Z617 u80 80),Z4669,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1508 29),Z5436,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2550 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3733⟩⟩,⟨⟨⟨Z141,Z4047,Z141,Z141⟩,⟨(R u20 Z1009 20),Z4884,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1826,Z5701,Z1826,Z1826⟩,⟨Z2877,Z7495,Z2877,Z2877⟩⟩,⟨⟨(R u103 Z342 103),Z4188,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1266 29),Z5020,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2179,(R (R Z6326 u16 16) u80 80),Z2179,Z2179⟩,(R u124 Z3099 124)⟩,⟨⟨Z513,Z4430,Z513,Z513⟩,⟨Z1419,Z5211,Z1419,Z1419⟩,⟨(R u45 Z2386 45),(R Z6810 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3463⟩,⟨⟨(R Z721 u80 80),Z4741,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1565 29),Z5468,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2589 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3855,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4773,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1654 u88 88),Z5531,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u124 Z2668 124),(R (R Z7416 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4095,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1128,Z4925,Z1128,Z1128⟩,⟨Z1859,(R Z5865 u56 56),Z1859,Z1859⟩,⟨(R u124 Z2975 124),(R (R Z7611 u64 64) u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4235,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1333,Z5091,Z1333,Z1333⟩,⟨Z2255,(R Z6420 u104 104),Z2255,Z2255⟩,(R Z3261 u111 111)⟩,⟨⟨(R u107 Z558 107),Z4510,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1475 29),Z5247,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2497 49),Z6863,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z962,Z4814,Z962,Z962⟩,⟨Z1736,Z5593,Z1736,Z1736⟩,⟨Z2773,(R (R Z7451 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z285,Z4134,Z285,Z285⟩,⟨(R u24 Z1158 24),Z4966,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2022 103),(R Z6028 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3029 124),(R (R Z7747 u64 64) u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z475,Z4350,Z475,Z475⟩,⟨Z1363,Z5120,Z1363,Z1363⟩,⟨(R u124 Z2284 124),Z6573,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3325⟩,⟨⟨Z593,Z4572,Z593,Z593⟩,⟨(R u93 Z1496 93),(R Z5303 u56 56),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2517 113),(R Z7120 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4006,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z997 20),Z4844,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u107 Z1799 107),(R Z5649 u56 56),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u103 Z2823 103),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z323 u39 39),Z4161,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z4995,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2150,(R (R Z6306 u16 16) u80 80),Z2150,Z2150⟩,(R u124 Z3085 124)⟩,⟨⟨Z501,Z4402,Z501,Z501⟩,⟨Z1406,Z5152,Z1406,Z1406⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6780 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3424⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4695 u56 56),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),Z5443,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2554 113),Z7212,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4054,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u93 Z1070 93),Z4897,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,(R Z5713 u56 56),Z1830,Z1830⟩,⟨(R (R Z2890 u88 88) u104 104),Z7516,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z346 103),Z4198,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1286 93),(R Z5047 u56 56),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2185,(R (R Z6342 u16 16) u80 80),Z2185,Z2185⟩,(R u124 Z3103 124)⟩,⟨⟨(R Z534 u43 43),Z4450,(R Z534 u43 43),(R Z534 u43 43)⟩,⟨(R u20 Z1427 20),(R Z5218 u56 56),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R Z2456 u64 64),Z6829,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3524⟩,⟨⟨(R Z746 u16 16),Z4750,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1569 29),(R Z5490 u56 56),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2603 113),(R Z7319 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32736 ok32736)
