import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s37977 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 91269531746326) (lf 57349)) (node (lf 100616656707719) (lf 1135014319756378152) (lf 100616656707719) (lf 100616656707719)) (node (lf 516127) (lf 8264916051025648255006) (lf 516127) (lf 516127)) (node (lf 9224371956932425629850) (lf 1130531059885998102) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 4899020807) (lf 3473729) (lf 129755660517446) (lf 4899020807)) (node (lf 15906218149) (lf 900825489529700416) (lf 15906218149) (lf 15906218149)) (node (lf 57729796874311) (lf 8265060171711282511912) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693637) (lf 1130517868833275972) (lf 7315693637) (lf 7315693637))) (node (node (lf 5435924489) (lf 3449251) (lf 7674737348549831868472) (lf 5435924489)) (node (lf 103916265447589) (lf 900806791724777496) (lf 103916265447589) (lf 103916265447589)) (node (lf 112713566560397) (lf 7084369478396991160372) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639757) (lf 7674521149379438624776) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10330573028832560988168) (lf 810733699330375708) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543129) (lf 7526983236581629083676) (lf 4362543129) (lf 4362543129)) (node (lf 1098999269451923604) (lf 1130517864806744072) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986896951) (lf 108861046964236) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1597579) (lf 3473689) (lf 7674674279463350894614) (lf 1597579)) (node (lf 31338833158153) (lf 963864884029186092) (lf 31338833158153) (lf 31338833158153)) (node (lf 17248559295) (lf 7084369466302363254814) (lf 17248559295) (lf 17248559295)) (node (lf 14832738461) (lf 13959299099) (lf 14832738461) (lf 14832738461))) (node (node (lf 1006739467) (lf 3490121) (lf 135254426697816) (lf 1006739467)) (node (lf 12819226791) (lf 1135012667535679552) (lf 12819226791) (lf 12819226791)) (node (lf 99135754527523827993837576) (lf 7896017206044386557996) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449944167) (lf 140754334302278) (lf 7449944167) (lf 7449944167))) (node (node (lf 29138736029715) (lf 3473791) (lf 7674737355146901635140) (lf 29138736029715)) (node (lf 1499191) (lf 810742494416699416) (lf 1499191) (lf 1499191)) (node (lf 5436399631) (lf 9298122882434240004148) (lf 5436399631) (lf 5436399631)) (node (lf 16040943791) (lf 6125057697579801018376) (lf 16040943791) (lf 16040943791))) (node (node (lf 846763051944411276) (lf 1008892084880957468) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516139) (lf 8264916049926136627228) (lf 516139) (lf 516139)) (node (lf 119311441748119) (lf 882790748511567884) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852597337) (lf 1153035863212032012) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 135250937036836) (lf 10000343173)) (node (lf 128104447385737) (lf 963865983540641827) (lf 128104447385737) (lf 128104447385737)) (node (lf 55530505150469) (lf 9298077834343338311710) (lf 55530505150469) (lf 55530505150469)) (node (lf 141302345474265) (lf 2097307) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 42334217805837) (lf 3391835) (lf 7969741127546529169444) (lf 42334217805837)) (node (lf 1581229) (lf 1008918473160097859) (lf 1581229) (lf 1581229)) (node (lf 119310502109321) (lf 8265060173910305767468) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 140754334449752) (lf 16577781959) (lf 16577781959))) (node (node (lf 47830433718291) (lf 107214463729688) (lf 8560226107782356140102) (lf 47830433718291)) (node (lf 101717107859607) (lf 819754091852234776) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510223433) (lf 7896107289032050409536) (lf 6510223433) (lf 6510223433)) (node (lf 1908945) (lf 9002839845076273135624) (lf 1908945) (lf 1908945))) (node (node (lf 303139) (lf 900809546275553310) (lf 303139) (lf 303139)) (node (lf 2056347) (lf 7084369465202851627036) (lf 2056347) (lf 2056347)) (node (lf 1777753) (lf 1130494775464869902) (lf 1777753) (lf 1777753)) (node (lf 14020088509751603462204) (lf 134149948997646) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 2617434119) (lf 3457327) (lf 129754720993336) (lf 2617434119)) (node (lf 59926403964965) (lf 963869282075697204) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839052807) (lf 7084360464600666636328) (lf 5839052807) (lf 5839052807)) (node (lf 1925351) (lf 1130534359494672422) (lf 1925351) (lf 1925351))) (node (node (lf 3154370575) (lf 3260771) (lf 8781695104366632828964) (lf 3154370575)) (node (lf 31339638579221) (lf 774704900767711256) (lf 31339638579221) (lf 31339638579221)) (node (lf 1053954476615417994) (lf 8264961095818015064110) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943787) (lf 6789032397843495747592) (lf 16040943787) (lf 16040943787))) (node (node (lf 963870386419851410) (lf 123151745048600) (lf 1153049062452035672) (lf 963870386419851410)) (node (lf 31339772813337) (lf 1008911876090232856) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443400389) (lf 9298122895628379537484) (lf 16443400389) (lf 16443400389)) (node (lf 7852564533) (lf 1153035862943596552) (lf 7852564533) (lf 7852564533))) (node (node (lf 99517413531813) (lf 878296496611885096) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685058221) (lf 8265105201110486532124) (lf 12685058221) (lf 12685058221)) (node (lf 761931) (lf 1130511268542185492) (lf 761931) (lf 761931)) (node (lf 141304224555201) (lf 9076734911060837531662) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375377) (lf 118757322850326) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 819749701120606252) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819292335) (lf 7084333437505344225310) (lf 12819292335) (lf 12819292335)) (node (lf 6510321693) (lf 11007123492) (lf 6510321693) (lf 6510321693))) (node (node (lf 4899282953) (lf 3178821) (lf 17181491270) (lf 4899282953)) (node (lf 130303739076749) (lf 918839882200670272) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 9298167911833444024360) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 1130533261996294212) (lf 6778560549) (lf 6778560549))) (node (node (lf 149538950201356) (lf 3219847) (lf 9076689898154307928120) (lf 149538950201356)) (node (lf 134702591025317) (lf 1134993975837704216) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912724033677) (lf 7527136372163099492404) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484301) (lf 91268592222216) (lf 16980484301) (lf 16980484301))) (node (node (lf 1286299) (lf 864780749122306076) (lf 1286299) (lf 1286299)) (node (lf 106115288719529) (lf 6346436651858344083484) (lf 106115288719529) (lf 106115288719529)) (node (lf 65426915254343) (lf 1130531058946473992) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928259798) (lf 129751768203276) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1089541) (lf 3440925) (lf 7969930271034297679894) (lf 1089541)) (node (lf 10920940896786378424328) (lf 1008913530458210348) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 17248559289) (lf 8264961087021922041886) (lf 17248559289) (lf 17248559289)) (node (lf 14967038111) (lf 14496784472) (lf 14967038111) (lf 14967038111))) (node (node (lf 11476787339) (lf 3359055) (lf 135255500439656) (lf 11476787339)) (node (lf 16040583343) (lf 963880282359513160) (lf 16040583343) (lf 16040583343)) (node (lf 128106595147973) (lf 7379517379178834346028) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 1130531063778312272) (lf 7449927751) (lf 7449927751))) (node (node (lf 10182836929063844724740) (lf 112163272884259) (lf 1153030369411907652) (lf 10182836929063844724740)) (node (lf 65424767508503) (lf 918828887084204056) (lf 65424767508503) (lf 65424767508503)) (node (lf 1504246260973486094) (lf 7896071254737473241142) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 1958121) (lf 1153011673687425032) (lf 1958121) (lf 1958121))) (node (node (lf 8117414155484147122316) (lf 1135014318951071772) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11584834534455200006170) (lf 7084333436405832597532) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 119311441649815) (lf 1130517865075179532) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338862825560) (lf 6789077437138304417806) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 11074117765) (lf 3211559) (lf 114360350015526) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 1008913530592428078) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 11953940559313576148996) (lf 6715389554328785485864) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1013431976714764496) (lf 891802896575283236) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112710479093893) (lf 3539291) (lf 7969822192339821985828) (lf 112710479093893)) (node (lf 3691421747) (lf 1135019269370642508) (lf 3691421747) (lf 3691421747)) (node (lf 128107132035209) (lf 9298167914032467279916) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 1130538761970434152) (lf 1908841) (lf 1908841))) (node (node (lf 47830433718279) (lf 105564055535640) (lf 1153040265150922822) (lf 47830433718279)) (node (lf 135801968418967) (lf 963869282075574296) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101206729) (lf 8265060184905422045248) (lf 15101206729) (lf 15101206729)) (node (lf 7852679251) (lf 7674728314962298044424) (lf 7852679251) (lf 7852679251))) (node (node (lf 1351843) (lf 918821190502998046) (lf 1351843) (lf 1351843)) (node (lf 4362575917) (lf 7379562406379015110684) (lf 4362575917) (lf 4362575917)) (node (lf 48934106505241) (lf 1130517865209397262) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445872513900345131196) (lf 6789140487533087719438) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10134560903) (lf 3424565) (lf 17181376568) (lf 10134560903)) (node (lf 59926403915789) (lf 1135006073083625524) (lf 59926403915789) (lf 59926403915789)) (node (lf 127007083520135) (lf 7379517376979811090472) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990891) (lf 1130511270958104632) (lf 1990891) (lf 1990891))) (node (node (lf 3154370575) (lf 3211625) (lf 7305739406784581795878) (lf 3154370575)) (node (lf 64325255864357) (lf 864776894657298456) (lf 64325255864357) (lf 64325255864357)) (node (lf 59928820162573) (lf 8265006131814288850990) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478765) (lf 6124958618387998687240) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 31337759301653) (lf 138546787147800) (lf 1153056760107286632) (lf 31337759301653)) (node (lf 4362543159) (lf 1135017065582231576) (lf 4362543159) (lf 4362543159)) (node (lf 16443482329) (lf 1130480481410842632) (lf 16443482329) (lf 16443482329)) (node (lf 16980549861) (lf 9076842994153359736840) (lf 16980549861) (lf 16980549861))) (node (node (lf 8412490009117514285188) (lf 819747502097350696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980091053) (lf 6420223629252828135454) (lf 16980091053) (lf 16980091053)) (node (lf 1810643) (lf 1130531059751780372) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 91269397528596) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3490065) (lf 17181098006) (lf 1335429)) (node (lf 8486322024707295297670) (lf 878307491996762156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 8264925058224903012382) (lf 1581121) (lf 1581121)) (node (lf 1843421) (lf 12349300792) (lf 1843421) (lf 1843421))) (node (node (lf 110512261111941) (lf 3293509) (lf 130855843250256) (lf 110512261111941)) (node (lf 61026049810471) (lf 963875879145463872) (lf 61026049810471) (lf 61026049810471)) (node (lf 57730333745221) (lf 7379481350381815316524) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241445) (lf 140754334285892) (lf 15638241445) (lf 15638241445))) (node (node (lf 5570224147) (lf 3441021) (lf 8781587028970692018232) (lf 5570224147)) (node (lf 134702859460757) (lf 819747494782369816) (lf 134702859460757) (lf 134702859460757)) (node (lf 8707854109071898132676) (lf 7527172400960118521908) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 114358336749576) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1286173) (lf 900827138327379996) (lf 1286173) (lf 1286173)) (node (lf 105565532897460) (lf 9297915703657241051164) (lf 105565532897460) (lf 105565532897460)) (node (lf 47834326425623) (lf 1130538755527983112) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805122822326) (lf 17181016076) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 107763145932836) (lf 4630585349)) (node (lf 12416524455) (lf 810743593928343587) (lf 12416524455) (lf 12416524455)) (node (lf 581699) (lf 8265006123018195828766) (lf 581699) (lf 581699)) (node (lf 1585320401323098192) (lf 16846258284) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1946263563) (lf 3277139) (lf 17181802604) (lf 1946263563)) (node (lf 11745468585) (lf 1008916280780783688) (lf 11745468585) (lf 11745468585)) (node (lf 114912455614601) (lf 7896071249239915102252) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 1130538760359821392) (lf 6912794663) (lf 6912794663))) (node (node (lf 12147925139) (lf 89620801110040) (lf 1153035866970128452) (lf 12147925139)) (node (lf 93696104730989123407855654) (lf 810743593928343576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5436448841) (lf 7896107283534492270646) (lf 5436448841) (lf 5436448841)) (node (lf 17248919785) (lf 7969741112153366380552) (lf 17248919785) (lf 17248919785))) (node (node (lf 1288063580369010702) (lf 783715955963707422) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1548443) (lf 8264925057125391384604) (lf 1548443) (lf 1548443)) (node (lf 135804653068487) (lf 1130533258238197772) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072827) (lf 101164599672846) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221798021) (lf 3457321) (lf 134151559610406) (lf 13221798021)) (node (lf 11745468587) (lf 864790088998453300) (lf 11745468587) (lf 11745468587)) (node (lf 112713432342661) (lf 9297933724652820332584) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214430691536) (lf 1130537657895387172) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 918820095354028164) (lf 3440993) (lf 9076680879959936892964) (lf 918820095354028164)) (node (lf 12282405043) (lf 1135024764781297750) (lf 12282405043) (lf 12282405043)) (node (lf 8560226109437932765320) (lf 7527082325669036064814) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257865) (lf 140754334613612) (lf 15638257865) (lf 15638257865))) (node (node (lf 100615985488019) (lf 109964249595928) (lf 9076770976141740277840) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 900819985864507416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839151123) (lf 9298167925027583557696) (lf 5839151123) (lf 5839151123)) (node (lf 16577880275) (lf 1153029265873731592) (lf 16577880275) (lf 16577880275))) (node (node (lf 1351717) (lf 963857187447791646) (lf 1351717) (lf 1351717)) (node (lf 4094074909) (lf 9298023790048298139676) (lf 4094074909) (lf 4094074909)) (node (lf 6510288921) (lf 1130534357884059662) (lf 6510288921) (lf 6510288921)) (node (lf 7986864191) (lf 7674674275065304383502) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 127556503011396) (lf 11208351879)) (node (lf 11068532865973856059404) (lf 878307492667850806) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8486466154191170060422) (lf 7896071247040891846696) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 1130531062167699512) (lf 1990819) (lf 1990819))) (node (node (lf 86871016292486) (lf 3244397) (lf 1153022670817132582) (lf 86871016292486)) (node (lf 93091568025198314593337380) (lf 1008892084880637976) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100344237589254090412032012) (lf 8265042160611307880494) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788191944845590604) (lf 8559928836122088685576) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 48932092846103) (lf 878288799225069596) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953542185) (lf 1008923970718318616) (lf 35737953542185) (lf 35737953542185)) (node (lf 16443449493) (lf 10402988040) (lf 16443449493) (lf 16443449493)) (node (lf 1135041812513980596) (lf 78074720927756) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 30239724216359) (lf 918826693899681832) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592303) (lf 8264898036627138740254) (lf 4362592303) (lf 4362592303)) (node (lf 1827027) (lf 10066550806) (lf 1827027) (lf 1827027)) (node (lf 3293443) (lf 114359142055956) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3211543) (lf 6789149499130388987926) (lf 1335431)) (node (lf 57727112241189) (lf 918828892922937388) (lf 57727112241189) (lf 57727112241189)) (node (lf 175926223028284) (lf 7527082316872943042590) (lf 175926223028284) (lf 175926223028284)) (node (lf 1810637) (lf 16845930564) (lf 1810637) (lf 1810637))) (node (node (lf 900812293645844612) (lf 3260743) (lf 127557845188696) (lf 900812293645844612)) (node (lf 11142328850567594819598) (lf 1008911876090257472) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933703852041) (lf 9297942734051098345516) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547845) (lf 1130533262130511942) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161207443) (lf 3359103) (lf 8560262128882793775160) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 963862685005709336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8707854107422429315212) (lf 7896125296833490157620) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960495) (lf 130851011411976) (lf 7449960495) (lf 7449960495))) (node (node (lf 10478164998020038606860) (lf 963859940924637212) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516157) (lf 7084324429206577840156) (lf 516157) (lf 516157)) (node (lf 12618104419557713788950) (lf 10403020812) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986913337) (lf 9002893890470824935436) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 127554355527716) (lf 2483200005)) (node (lf 12416524453) (lf 864786796906020910) (lf 12416524453) (lf 12416524453)) (node (lf 1630403) (lf 8265042151815214858270) (lf 1630403) (lf 1630403)) (node (lf 123710025179345) (lf 16509747227) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 3020005381) (lf 3424599) (lf 17181868148) (lf 3020005381)) (node (lf 1433769) (lf 963882481382768716) (lf 1433769) (lf 1433769)) (node (lf 119311039013061) (lf 7896107278036934131756) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257831) (lf 1130533263338471512) (lf 15638257831) (lf 15638257831))) (node (node (lf 12147925125) (lf 94568939094040) (lf 1153049061109858372) (lf 12147925125)) (node (lf 135802102669491) (lf 918829986595848216) (lf 135802102669491) (lf 135802102669491)) (node (lf 663625) (lf 8265060179407863906358) (lf 663625) (lf 663625)) (node (lf 2105581) (lf 7674674271766769500168) (lf 2105581) (lf 2105581))) (node (node (lf 999903581552459926) (lf 819741998096760862) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056383) (lf 7527082315773431414812) (lf 2056383) (lf 2056383)) (node (lf 9076798002144061571222) (lf 140747891376140) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436585663037532) (lf 118756785979406) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 2617319431) (lf 3457325) (lf 108863999754296) (lf 2617319431)) (node (lf 15772016811) (lf 918833290969448500) (lf 15772016811) (lf 15772016811)) (node (lf 8412634141899923931268) (lf 7527055300772736909352) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 1130512369261789222) (lf 1925349) (lf 1925349))) (node (node (lf 918828892453707908) (lf 3539297) (lf 9002902910864219226148) (lf 918828892453707908)) (node (lf 16308953267) (lf 1135030259721961539) (lf 16308953267) (lf 16308953267)) (node (lf 630859) (lf 7084369475098456277038) (lf 630859) (lf 630859)) (node (lf 7449976939) (lf 1130538762775740532) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171532423) (lf 117653515821080) (lf 1153049061915164752) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 1135007169977434136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728659) (lf 8265105225299742343240) (lf 1728659) (lf 1728659)) (node (lf 8389566579) (lf 1153030365385375752) (lf 8389566579) (lf 8389566579))) (node (node (lf 88253503491431971867082756) (lf 1134996726899245086) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389107741) (lf 9298059818845317169180) (lf 8389107741) (lf 8389107741)) (node (lf 123709622509769) (lf 16845537300) (lf 123709622509769) (lf 123709622509769)) (node (lf 25636487230) (lf 1153022669206519822) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 17181474884) (lf 13356032135)) (node (lf 15906218155) (lf 1008906383028650038) (lf 15906218155) (lf 15906218155)) (node (lf 48933166964805) (lf 7896107275837910876200) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852597349) (lf 1130538758749208632) (lf 7852597349) (lf 7852597349))) (node (node (lf 783713206178758790) (lf 3252619) (lf 8560262118987189125158) (lf 783713206178758790)) (node (lf 101716973740181) (lf 783713199668314136) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912724082885) (lf 9298077843139431333934) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788191944442740780) (lf 82472499068936) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 48932092846089) (lf 878296495806578716) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825639465) (lf 6420178592157042720796) (lf 3825639465) (lf 3825639465)) (node (lf 1098999269854691524) (lf 1130504670667014152) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 974935) (lf 90169349013516) (lf 974935) (lf 974935))) (node (node (lf 88859811084653856798556166) (lf 1008898686447255592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228309023) (lf 7084324430306089467934) (lf 4228309023) (lf 4228309023)) (node (lf 1728715) (lf 1130504671606538262) (lf 1728715) (lf 1728715)) (node (lf 3482023) (lf 135249863294996) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 101165136543766) (lf 155653)) (node (lf 100617059360903) (lf 783720904101576748) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575607) (lf 9297933719155262193694) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 1130534358420930582) (lf 1810525) (lf 1810525))) (node (node (lf 1677795333) (lf 3506497) (lf 130855172161606) (lf 1677795333)) (node (lf 12684992653) (lf 900825483422752832) (lf 12684992653) (lf 12684992653)) (node (lf 44535120453641) (lf 9298077839840896450600) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693605) (lf 972885277557686299) (lf 7315693605) (lf 7315693605))) (node (node (lf 149534520999944) (lf 3506553) (lf 7969885253729721565240) (lf 149534520999944)) (node (lf 103916265447573) (lf 918821190502694936) (lf 103916265447573) (lf 103916265447573)) (node (lf 130305886871693) (lf 7379517383576880857140) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980484325) (lf 7969669054559328321544) (lf 16980484325) (lf 16980484325))) (node (node (lf 10330573028832560971784) (lf 819744752848519196) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825541145) (lf 7895918118056491204636) (lf 3825541145) (lf 3825541145)) (node (lf 1098999269854576788) (lf 972862740790706184) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986798679) (lf 114358605185036) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335443) (lf 3490073) (lf 7969822184643240591382) (lf 1335443)) (node (lf 57728185999397) (lf 1008900880973791267) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953559225) (lf 7379517371482252951582) (lf 12953559225) (lf 12953559225)) (node (lf 16980353181) (lf 13959913552) (lf 16980353181) (lf 16980353181))) (node (node (lf 9597722763) (lf 3391821) (lf 17181638744) (lf 9597722763)) (node (lf 11745419407) (lf 1135014321366990912) (lf 11745419407) (lf 11745419407)) (node (lf 99135754527527676485877768) (lf 8264952087519248678956) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274567) (lf 972891879123910736) (lf 7047274567) (lf 7047274567))) (node (node (lf 29139004497941) (lf 3506559) (lf 7969885260326791331908) (lf 29139004497941)) (node (lf 31339772796967) (lf 819749693805658136) (lf 31339772796967) (lf 31339772796967)) (node (lf 7449747471) (lf 9298167918430513791028) (lf 7449747471) (lf 7449747471)) (node (lf 16040911023) (lf 6789140484234552836104) (lf 16040911023) (lf 16040911023))) (node (node (lf 990878240020267148) (lf 1008913529384468508) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516123) (lf 9297933718055750565916) (lf 516123) (lf 516123)) (node (lf 122610110881991) (lf 1130511268005314572) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852597305) (lf 1153051256375050252) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 17181212708) (lf 11074084997)) (node (lf 12416524425) (lf 963865983540813870) (lf 12416524425) (lf 12416524425)) (node (lf 11953940561512800755778) (lf 9298122870339612098590) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 141302345474257) (lf 2097403) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95118293049483) (lf 3440987) (lf 8560036937906308562980) (lf 95118293049483)) (node (lf 1581225) (lf 1008918479804039244) (lf 1581225) (lf 1581225)) (node (lf 128106595131529) (lf 9298077842039919706156) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 1130533264412213352) (lf 16577781927) (lf 16577781927))) (node (node (lf 17044108140551) (lf 100059182293016) (lf 8707800060372300988486) (lf 17044108140551)) (node (lf 135802102669479) (lf 864790088797028376) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556937) (lf 8265042170506912530496) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105553) (lf 9076626821371245559816) (lf 2105553) (lf 2105553))) (node (node (lf 319523) (lf 900806791725080606) (lf 319523) (lf 319523)) (node (lf 9224227824150015983770) (lf 7379517370382741323804) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510288983) (lf 1130504671069667342) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719085) (lf 135249460641806) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4764917767) (lf 3522863) (lf 130854232637496) (lf 4764917767)) (node (lf 59926403964941) (lf 1008905283517022260) (lf 59926403964941) (lf 59926403964941)) (node (lf 98531217821732469624815622) (lf 7379508369780556333096) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 1130537658029604902) (lf 1990887) (lf 1990887))) (node (node (lf 253967) (lf 3309923) (lf 9076843009546522525732) (lf 253967)) (node (lf 29140480991253) (lf 783712100156669976) (lf 29140480991253) (lf 29140480991253)) (node (lf 1679437) (lf 7379562416274619760686) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 1152998479547695112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 963870385950048390) (lf 123151745310744) (lf 1153055659521900632) (lf 963870385950048390)) (node (lf 3825655861) (lf 1135012667535654936) (lf 3825655861) (lf 3825655861)) (node (lf 14161584277) (lf 9298167931624653324364) (lf 14161584277) (lf 14161584277)) (node (lf 16980549875) (lf 8560262102494514708488) (lf 16980549875) (lf 16980549875))) (node (node (lf 99517413499013) (lf 783718705078321192) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058205) (lf 9298122869240100470812) (lf 12685058205) (lf 12685058205)) (node (lf 761883) (lf 1130512368053829652) (lf 761883) (lf 761883)) (node (lf 17248821441) (lf 1153035863346249742) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1106053) (lf 3408145) (lf 127553416003606) (lf 1106053)) (node (lf 8486322024707362447522) (lf 878301994438541356) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819292319) (lf 7379481342685233922078) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 16845668388) (lf 8389369933) (lf 8389369933))) (node (node (lf 40134926082057) (lf 3195205) (lf 118761215164496) (lf 40134926082057)) (node (lf 8707709974640019669132) (lf 918841539252813888) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852101) (lf 6641611587432091074604) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906709733) (lf 1130534361507938372) (lf 15906709733) (lf 15906709733))) (node (node (lf 149538950201352) (lf 3375485) (lf 1153030368606601272) (lf 149538950201352)) (node (lf 134702591025301) (lf 774711497837576216) (lf 134702591025301) (lf 134702591025301)) (node (lf 121509793800333) (lf 7896071253637961613364) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484269) (lf 101164197019656) (lf 16980484269) (lf 16980484269))) (node (node (lf 1302683) (lf 864776894858919964) (lf 1302683) (lf 1302683)) (node (lf 106115288703145) (lf 7527028272577902870556) (lf 106115288703145) (lf 106115288703145)) (node (lf 48934106488855) (lf 1130533257969762312) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805928259766) (lf 130851279847436) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 872488965) (lf 3473693) (lf 1153056754604359702) (lf 872488965)) (node (lf 11342766245) (lf 1135001675037114412) (lf 11342766245) (lf 11342766245)) (node (lf 1153027620231151800) (lf 7379562407478526738462) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123160269340830) (lf 16846094424) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 13624270987) (lf 3408207) (lf 17181769832) (lf 13624270987)) (node (lf 16040452239) (lf 963880277192015939) (lf 16040452239) (lf 16040452239)) (node (lf 110514274869385) (lf 8264961094718503436332) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 1130533262801600592) (lf 7449927719) (lf 7449927719))) (node (node (lf 10182836931262867980292) (lf 89620666875928) (lf 7969930296323065118788) (lf 10182836931262867980292)) (node (lf 65424633258023) (lf 963864884028997656) (lf 65424633258023) (lf 65424633258023)) (node (lf 1504262754050588686) (lf 8265006136212335362102) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 17248936145) (lf 6789149491433807593480) (lf 17248936145) (lf 17248936145))) (node (node (lf 1302559) (lf 756694358199435294) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 7379481341585722294300) (lf 1564861) (lf 1564861)) (node (lf 135804250415255) (lf 972862741059141644) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338862694456) (lf 7674521152677973508110) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 13221601413) (lf 3260711) (lf 118758396592166) (lf 13221601413)) (node (lf 3154485291) (lf 1135002774548742190) (lf 3154485291) (lf 3154485291)) (node (lf 11953940561512599404548) (lf 7379472340983537303592) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1153045214564942040) (lf 1130512369127571492) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 112711552835717) (lf 3318163) (lf 8560118002699601379364) (lf 112711552835717)) (node (lf 3557187603) (lf 1008923970718318627) (lf 3557187603) (lf 3557187603)) (node (lf 128107668906121) (lf 6715425586424339398702) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047258185) (lf 140754334580840) (lf 7047258185) (lf 7047258185))) (node (node (lf 47832447000599) (lf 105557613084696) (lf 1153049061244076102) (lf 47832447000599)) (node (lf 135802505322663) (lf 1008905279020367896) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159329734856) (lf 9298077853035035983936) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986896947) (lf 7969876220142187741192) (lf 7986896947) (lf 7986896947))) (node (node (lf 1368227) (lf 918841536971112478) (lf 1368227) (lf 1368227)) (node (lf 4362575901) (lf 7527136358968959959068) (lf 4362575901) (lf 4362575901)) (node (lf 5973401625) (lf 1130531059349127182) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345000124) (lf 8560027918612425900046) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 108864805060676) (lf 11208302727)) (node (lf 11068316684945203691532) (lf 1135006070465912884) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1035945575462789314) (lf 7896026211044618059816) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925315) (lf 1130512370469748792) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911371) (lf 3309929) (lf 7674674288259443916838) (lf 96217938911371)) (node (lf 64325255864341) (lf 900805692213133336) (lf 64325255864341) (lf 64325255864341)) (node (lf 59929625468997) (lf 9298023799943902789678) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792429645) (lf 6789041405042750504968) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 48929945346069) (lf 138551552344088) (lf 1153056760912593012) (lf 48929945346069)) (node (lf 31339772715033) (lf 963882476215304216) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832836757) (lf 1130481580922486792) (lf 14832836757) (lf 14832836757)) (node (lf 139104664461493) (lf 1153049057083326472) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8412526037914533249156) (lf 864783498371137576) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980091037) (lf 7084306415907579953182) (lf 16980091037) (lf 16980091037)) (node (lf 1810635) (lf 1130533258775068692) (lf 1810635) (lf 1810635)) (node (lf 3195139) (lf 101165002326036) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3522833) (lf 6125057705276382412822) (lf 1597573)) (node (lf 1384489) (lf 900814494413422636) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702584) (lf 9297942726354516951070) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305037) (lf 16845832248) (lf 15101305037) (lf 15101305037))) (node (node (lf 92368171745412) (lf 3342661) (lf 134154378182736) (lf 92368171745412)) (node (lf 61026049777679) (lf 963877535526600768) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166948361) (lf 7527055302971760164908) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 1130517868967493702) (lf 16443613413) (lf 16443613413))) (node (node (lf 10134659219) (lf 3473789) (lf 9002947957855609290808) (lf 10134659219)) (node (lf 134702322458773) (lf 864783491727163416) (lf 134702322458773) (lf 134702322458773)) (node (lf 8117504253868195217548) (lf 7896107282434980642868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 118756383326216) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10478020865789331144716) (lf 918823944650850332) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 101717040857256) (lf 6420241642551826022428) (lf 101717040857256) (lf 101717040857256)) (node (lf 65426780905495) (lf 140754333794312) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 7674593209172499939340) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 108862657576996) (lf 1409392645)) (node (lf 11342766217) (lf 810743601377476654) (lf 11342766217) (lf 11342766217)) (node (lf 614467) (lf 9298023791147809767454) (lf 614467) (lf 614467)) (node (lf 193520556802136) (lf 16846274670) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 3020005387) (lf 3342675) (lf 135255903092846) (lf 3020005387)) (node (lf 12953444525) (lf 1135017068199903304) (lf 12953444525) (lf 12953444525)) (node (lf 128107668906183) (lf 8265006130714777223212) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040927463) (lf 140754334384208) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339626117) (lf 86865915133976) (lf 8560262135479863541828) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 819750793317302296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510223437) (lf 8265042165009354391606) (lf 6510223437) (lf 6510223437)) (node (lf 15906709713) (lf 8560036922513145774088) (lf 15906709713) (lf 15906709713))) (node (node (lf 10551816850382935736334) (lf 810737553727979550) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056381) (lf 9297942725255005323292) (lf 2056381) (lf 2056381)) (node (lf 135804116066455) (lf 1130534357749841932) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 107761669537806) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1105927) (lf 3375405) (lf 135251071254566) (lf 1105927)) (node (lf 11611234443) (lf 878307492533633076) (lf 11611234443) (lf 11611234443)) (node (lf 13490495621) (lf 6641611585233067819048) (lf 13490495621) (lf 13490495621)) (node (lf 876645) (lf 1130538757407031332) (lf 876645) (lf 876645))) (node (node (lf 918828891447050372) (lf 3473761) (lf 7969885242734605287460) (lf 918828891447050372)) (node (lf 12148170899) (lf 1135024762163740739) (lf 12148170899) (lf 12148170899)) (node (lf 8560262142083443769480) (lf 7896017207143898185774) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241481) (lf 1130537662861443182) (lf 15638241481) (lf 15638241481))) (node (node (lf 118208171532435) (lf 112161125400600) (lf 1153040265822011472) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 918834384642424856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12470512451469747699730) (lf 7896125307828606435400) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880243) (lf 7674737322161552801800) (lf 16577880243) (lf 16577880243))) (node (node (lf 29140078370853) (lf 1008895937332641822) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107765) (lf 7527172387765978988572) (lf 8389107765) (lf 8389107765)) (node (lf 5973286937) (lf 1130537656418992142) (lf 5973286937) (lf 5973286937)) (node (lf 25636552814) (lf 7969822180245194080270) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 129755526299716) (lf 13355835527)) (node (lf 11068532865973856010252) (lf 963870386754863158) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1035945575395639430) (lf 8265006128515753967656) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 1130533261190987832) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95667109314694) (lf 3309933) (lf 8560181054193896308774) (lf 95667109314694)) (node (lf 93091568025198314593337364) (lf 1134992876326060056) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100344827885064449117683724) (lf 9298059828740921819182) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429788191944845590572) (lf 8781289765007005958152) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 31337759285257) (lf 756694358065217564) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 1135024762163740696) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443482309) (lf 16845438984) (lf 16443482309) (lf 16443482309)) (node (lf 2023543) (lf 6789041407241773760524) (lf 2023543) (lf 2023543))) (node (node (lf 56628540203047) (lf 918841537642201128) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362592287) (lf 9297915704756752678942) (lf 4362592287) (lf 4362592287)) (node (lf 1827019) (lf 10403102742) (lf 1827019) (lf 1827019)) (node (lf 3326211) (lf 118757188632596) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 7305658333195195957270) (lf 1597575)) (node (lf 31338833174537) (lf 918841537910636588) (lf 31338833174537) (lf 31338833174537)) (node (lf 175926223028280) (lf 7896017198347805163550) (lf 175926223028280) (lf 175926223028280)) (node (lf 2072797) (lf 13288128539) (lf 2072797) (lf 2072797))) (node (node (lf 109962438189190) (lf 3293511) (lf 129756868477016) (lf 109962438189190)) (node (lf 11745452199) (lf 1008913531800387648) (lf 11745452199) (lf 11745452199)) (node (lf 57729796874249) (lf 7084360466799689891884) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 1130534361642156102) (lf 16443547813) (lf 16443547813))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 9076770962947600744504) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 1008898681950502936) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8707854109071898083468) (lf 8265060178308352278580) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909415) (lf 134149546344456) (lf 909415) (lf 909415))) (node (node (lf 85837127663780156267462668) (lf 963856087936163868) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499755) (lf 7379472334386467536924) (lf 499755) (lf 499755)) (node (lf 12618104419557713690646) (lf 16845471756) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 7986815065) (lf 1153029266142167052) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 129753378816036) (lf 4630683653)) (node (lf 11342749833) (lf 864786790463569966) (lf 11342749833) (lf 11342749833)) (node (lf 1663171) (lf 9298059819944828796958) (lf 1663171) (lf 1663171)) (node (lf 141302345490649) (lf 16510050422) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 3020136461) (lf 3473751) (lf 17181884534) (lf 3020136461)) (node (lf 1581231) (lf 963882476215304259) (lf 1581231) (lf 1581231)) (node (lf 128107132035269) (lf 8265042159511796252716) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 1130534362850115672) (lf 16577847527) (lf 16577847527))) (node (node (lf 810733704834072708) (lf 95660598911000) (lf 1153051260133146692) (lf 810733704834072708)) (node (lf 105015777091751) (lf 963865983540641816) (lf 105015777091751) (lf 105015777091751)) (node (lf 794705) (lf 8265105215404137693238) (lf 794705) (lf 794705)) (node (lf 1941713) (lf 7969822176946659196936) (lf 1941713) (lf 1941713))) (node (node (lf 999903581552459918) (lf 864780749256523806) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466539) (lf 7896017197248293535772) (lf 1466539) (lf 1466539)) (node (lf 9076770979996205891734) (lf 140754333827084) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436585663037500) (lf 127552879132686) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 4764803079) (lf 3506477) (lf 114361557975096) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 918833285130903604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 8264925063722461151272) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 1130522264866586662) (lf 1990885) (lf 1990885))) (node (node (lf 1171471) (lf 3162467) (lf 9076689887159191650340) (lf 1171471)) (node (lf 8929043885775664726162) (lf 1135030264486920288) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7181279307) (lf 7379517380278345973806) (lf 7181279307) (lf 7181279307)) (node (lf 7449960491) (lf 140754334679156) (lf 7449960491) (lf 7449960491))) (node (node (lf 118209782210711) (lf 117658683621400) (lf 1153052360450097232) (lf 118209782210711)) (node (lf 1515577) (lf 900825483422728216) (lf 1515577) (lf 1515577)) (node (lf 14430134419) (lf 9298122893429356281928) (lf 14430134419) (lf 14430134419)) (node (lf 7852679221) (lf 7969930263337716285448) (lf 7852679221) (lf 7852679221))) (node (node (lf 88255274378863047984037892) (lf 1134993975838007326) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559221) (lf 7896125283639350624284) (lf 12953559221) (lf 12953559221)) (node (lf 15101272265) (lf 1130493676355878932) (lf 15101272265) (lf 15101272265)) (node (lf 210014640652350) (lf 7969876223440722624526) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1122313) (lf 3375425) (lf 114362497499206) (lf 1122313)) (node (lf 95119232770189) (lf 1008906378532118582) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 8265042157312772997160) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 140754334187576) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739465) (lf 3375481) (lf 9076843010646034153510) (lf 1006739465)) (node (lf 99517816152213) (lf 810734797835190296) (lf 99517816152213) (lf 99517816152213)) (node (lf 130306155323595) (lf 8265105211006091182126) (lf 130306155323595) (lf 130306155323595)) (node (lf 16980484331) (lf 6124994647185017716744) (lf 16980484331) (lf 16980484331))) (node (node (lf 10330428896601853558792) (lf 783715955829489692) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825639449) (lf 6641539521041959993372) (lf 3825639449) (lf 3825639449)) (node (lf 990910679371776148) (lf 1130511267736879112) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 974903) (lf 91268860657676) (lf 974903) (lf 974903))) (node (node (lf 88859811120682653817520134) (lf 1008898681950724136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 516151) (lf 7379472335485979164702) (lf 516151) (lf 516151)) (node (lf 2056403) (lf 1130511268676403222) (lf 2056403) (lf 2056403)) (node (lf 3514795) (lf 17181081620) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548871) (lf 3293449) (lf 108861718052886) (lf 548871)) (node (lf 127005875364007) (lf 810742501865848876) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575599) (lf 6641611579735509680158) (lf 12953575599) (lf 12953575599)) (node (lf 6510321741) (lf 1130537656955863062) (lf 6510321741) (lf 6510321741))) (node (node (lf 2751668233) (lf 3522881) (lf 134153707094086) (lf 2751668233)) (node (lf 15906218125) (lf 900827140743299136) (lf 15906218125) (lf 15906218125)) (node (lf 57730333745223) (lf 8265105207707556298792) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564549) (lf 1130522266879852612) (lf 7852564549) (lf 7852564549))) (node (node (lf 1225023080049508360) (lf 3539321) (lf 8560181064089500958776) (lf 1225023080049508360)) (node (lf 134702859493557) (lf 963857187447488536) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510062301381) (lf 8264961099116549947444) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 8559964864919107715080) (lf 15906676941) (lf 15906676941))) (node (node (lf 237595) (lf 819740898585133084) (lf 237595) (lf 237595)) (node (lf 106115288719541) (lf 8264852999531353325596) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761367) (lf 1130522262853320712) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 118756651761676) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597587) (lf 3375389) (lf 8560117995003019984918) (lf 1597587)) (node (lf 57727112224777) (lf 1008900885470511148) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197728441) (lf 7527091324072197799966) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101321431) (lf 16846028880) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476770955) (lf 3457357) (lf 129757942218856) (lf 11476770955)) (node (lf 16040452263) (lf 918844280247222339) (lf 16040452263) (lf 16040452263)) (node (lf 114912455614661) (lf 9297969755648862617644) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 1130522267685158992) (lf 7047274535) (lf 7047274535))) (node (node (lf 29138736029701) (lf 3539327) (lf 8560181070686570725444) (lf 29138736029701)) (node (lf 31339772698647) (lf 864785690750451736) (lf 31339772698647) (lf 31339772698647)) (node (lf 7449665551) (lf 7379562420672666271798) (lf 7449665551) (lf 7449665551)) (node (lf 131407344877742) (lf 7969732104954111623176) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 990895282651873428) (lf 1134996726765027356) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 417835) (lf 6641611578635998052380) (lf 417835) (lf 417835)) (node (lf 122610110881943) (lf 1130512367516958732) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852466233) (lf 81373390077966) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 101166210285606) (lf 13221568645)) (node (lf 15637881001) (lf 1008901984982138926) (lf 15637881001) (lf 15637881001)) (node (lf 11953832472922519257092) (lf 9298167906335885885470) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 141302345441489) (lf 1130494776941264932) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 112710479093899) (lf 3473755) (lf 1153012775078117412) (lf 112710479093899)) (node (lf 105564794618024) (lf 1135019267223158860) (lf 105564794618024) (lf 105564794618024)) (node (lf 128107668971721) (lf 8265105209906579554348) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 1130534363923857512) (lf 15503777959) (lf 15503777959))) (node (node (lf 30238650343447) (lf 100066497314840) (lf 1153035867104346182) (lf 30238650343447)) (node (lf 135802102669463) (lf 900818886352863256) (lf 135802102669463) (lf 135802102669463)) (node (lf 14027432137) (lf 9298059838636526469184) (lf 14027432137) (lf 14027432137)) (node (lf 1153052362330144976) (lf 1153022668803866632) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 352291) (lf 900827138461597726) (lf 352291) (lf 352291)) (node (lf 1548349) (lf 7527091322972686172188) (lf 1548349) (lf 1548349)) (node (lf 53332287348761) (lf 1130511268139532302) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104664527037) (lf 17181032462) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4765048839) (lf 3277107) (lf 134152767569976) (lf 4765048839)) (node (lf 33538124849165) (lf 1008905279020490804) (lf 33538124849165) (lf 33538124849165)) (node (lf 127008023060679) (lf 8264952085320225423400) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 1130538757541249062) (lf 1892547) (lf 1892547))) (node (node (lf 385039) (lf 3342691) (lf 1153049058962374692) (lf 385039)) (node (lf 64324987412517) (lf 810733698323546136) (lf 64324987412517) (lf 64324987412517)) (node (lf 59928820162629) (lf 7527136368864564609070) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 78074452492296) (lf 1941613) (lf 1941613))) (node (node (lf 963870386419851398) (lf 123158389325848) (lf 1153056759033544792) (lf 963870386419851398)) (node (lf 35737953558569) (lf 963880277192015896) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443400341) (lf 9298167937122211463254) (lf 16443400341) (lf 16443400341)) (node (lf 139104664576181) (lf 1153040260990173192) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6641602578041397330052) (lf 810740302842593320) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16980091061) (lf 9298167905236374257692) (lf 16980091061) (lf 16980091061)) (node (lf 1558296054108602394) (lf 1130517865612050452) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 141304157438144) (lf 82473304375316) (lf 141304157438144) (lf 141304157438144))))) (node (node (node (node (lf 1138821) (lf 3440913) (lf 130851950936086) (lf 1138821)) (node (lf 8486285992611741450374) (lf 864785697394393132) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819226783) (lf 7527055295275178770462) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 16845684774) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760605869319544422404) (lf 3227973) (lf 127557308317776) (lf 79791760605869319544422404)) (node (lf 1433647) (lf 963875879145439267) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 6715398563727063498796) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 1130537660042870852) (lf 16443580645) (lf 16443580645))) (node (node (lf 149538950184968) (lf 3391869) (lf 7969930289725995352120) (lf 149538950184968)) (node (lf 103915996881045) (lf 783718697226534936) (lf 103915996881045) (lf 103915996881045)) (node (lf 130305886822541) (lf 8265006135112823734324) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 107761266884616) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269907) (lf 878307490923020316) (lf 1269907) (lf 1269907)) (node (lf 864792845495992488) (lf 7895963154052764991516) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 65426915254295) (lf 1130534357481406472) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928128694) (lf 134149814779916) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 91270471270436) (lf 1409359877)) (node (lf 101716168335525) (lf 1135001672419401772) (lf 101716168335525) (lf 101716168335525)) (node (lf 1597507) (lf 7527136360068471586846) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 16846225512) (lf 1843297) (lf 1843297))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 130857722298476) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 963880284506996808) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311039013063) (lf 7379562415175108132908) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986798663) (lf 1130534362313244752) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339626131) (lf 85766403489816) (lf 8560226106682844512324) (lf 99516339626131)) (node (lf 65425170161703) (lf 1008900880973791256) (lf 65425170161703) (lf 65425170161703)) (node (lf 1504262753647902734) (lf 9298023804341949300790) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 2105583) (lf 7305658325498614562824) (lf 2105583) (lf 2105583))) (node (node (lf 1288046537603203086) (lf 756691603313459230) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1548467) (lf 7527055294175667142684) (lf 1548467) (lf 1548467)) (node (lf 135804116164807) (lf 1130522263121756172) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693418338057388088) (lf 90169483231246) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 127554489745446) (lf 11074183301)) (node (lf 3020251147) (lf 819754099167117364) (lf 3020251147) (lf 3020251147)) (node (lf 13758963909) (lf 7527046293573482151976) (lf 13758963909) (lf 13758963909)) (node (lf 1153045214564942032) (lf 1130533259848810532) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112711552966797) (lf 3375457) (lf 1153022670682914852) (lf 112711552966797)) (node (lf 7717969971) (lf 1008923970718318659) (lf 7717969971) (lf 7717969971)) (node (lf 8560262142083443769540) (lf 7084360467899201519662) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047028777) (lf 1130534364192292972) (lf 7047028777) (lf 7047028777))) (node (node (lf 47832447049751) (lf 107215269134360) (lf 8560262142076933308496) (lf 47832447049751)) (node (lf 135801968320663) (lf 1135006070465789976) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728595) (lf 8265105220901695832128) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 8560172030501967134728) (lf 16577896691) (lf 16577896691))) (node (node (lf 1400995) (lf 963857187447529502) (lf 1400995) (lf 1400995)) (node (lf 8389140541) (lf 7896071240443822080028) (lf 8389140541) (lf 8389140541)) (node (lf 6510288969) (lf 1130533258372415502) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513899808129212) (lf 8560036925811680657422) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355786375) (lf 3408183) (lf 114362363281476) (lf 13355786375)) (node (lf 11068532865973856059428) (lf 864791194952532022) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 963880284776317062) (lf 8264961092519480180776) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925283) (lf 1130517868027969592) (lf 1925283) (lf 1925283))) (node (node (lf 96217938911367) (lf 3178861) (lf 7969822193439333613606) (lf 96217938911367)) (node (lf 64324987297813) (lf 918820090991050776) (lf 64324987297813) (lf 64324987297813)) (node (lf 59928551661581) (lf 7527172397661583638574) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792429613) (lf 7305550239107557474312) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 31337759301641) (lf 734173611149213724) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655849) (lf 1008918473160097816) (lf 3825655849) (lf 3825655849)) (node (lf 16443449541) (lf 1130484879457419272) (lf 16443449541) (lf 16443449541)) (node (lf 16980549813) (lf 1153055654153191432) (lf 16980549813) (lf 16980549813))) (node (node (lf 8412526040113556504708) (lf 900812295390167080) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 7379454321087469649950) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 1130537656821645332) (lf 2056413) (lf 2056413)) (node (lf 3219847) (lf 107762072190996) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3195157) (lf 6789140491931134230550) (lf 1138823)) (node (lf 31338833174565) (lf 900814488306475052) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187619047702584) (lf 7084360459103108497438) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980386013) (lf 13153894427) (lf 16980386013) (lf 16980386013))) (node (node (lf 109960357789828) (lf 3162439) (lf 135253889826896) (lf 109960357789828)) (node (lf 11142112669538808283150) (lf 1008911876090232867) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729259970569) (lf 7895990184446622285868) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 1130522267014070342) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013707411) (lf 3506557) (lf 9076734934150581715000) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 900812289282998296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8707800064226900869260) (lf 8265042163909842763828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 127552476479496) (lf 1957999) (lf 1957999))) (node (node (lf 10478164980977407000588) (lf 918820090991370268) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105565532897448) (lf 6641602571436743295004) (lf 105565532897448) (lf 105565532897448)) (node (lf 12618104419557713788998) (lf 1130481581190922252) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986913385) (lf 7674674273965792755724) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 114360215797796) (lf 2483134469)) (node (lf 15637749927) (lf 819750800632234030) (lf 15637749927) (lf 15637749927)) (node (lf 680003) (lf 7527172388865490616350) (lf 680003) (lf 680003)) (node (lf 193520556802128) (lf 16375832692) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 24740957888523) (lf 3359063) (lf 17181818990) (lf 24740957888523)) (node (lf 1433773) (lf 1135017065582231619) (lf 1433773) (lf 1433773)) (node (lf 119310502125705) (lf 9298023798844391161900) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 1044953871208480856) (lf 16577798375) (lf 16577798375))) (node (node (lf 10537312389) (lf 107212987154456) (lf 8781623064364780814404) (lf 10537312389)) (node (lf 101717107957927) (lf 864786790262095896) (lf 101717107957927) (lf 101717107957927)) (node (lf 663629) (lf 9298059833138968330294) (lf 663629) (lf 663629)) (node (lf 1941737) (lf 1153012773199069192) (lf 1941737) (lf 1941737))) (node (node (lf 855771350710796430) (lf 810734798842003486) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564851) (lf 7084360458003596869660) (lf 1564851) (lf 1564851)) (node (lf 9076798002144061571270) (lf 1130537656284774412) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056427) (lf 108861181181966) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1006706695) (lf 3391789) (lf 17181229094) (lf 1006706695)) (node (lf 15772000427) (lf 900818892459933748) (lf 15772000427) (lf 15772000427)) (node (lf 15369609413) (lf 7084333443002902364200) (lf 15369609413) (lf 15369609413)) (node (lf 106994141370981130044981282) (lf 1130504672680280102) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 918828892453707914) (lf 3490145) (lf 8560181053094384680996) (lf 918828892453707914)) (node (lf 16308936883) (lf 1135024766928781398) (lf 16308936883) (lf 16308936883)) (node (lf 8560262142083443753096) (lf 8264952088618760306734) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638012073) (lf 1130538762373087342) (lf 15638012073) (lf 15638012073))) (node (node (lf 118209782145171) (lf 112155286855704) (lf 8707908152260916215888) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 963870381587218456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761491) (lf 8265060189303468556360) (lf 1761491) (lf 1761491)) (node (lf 9224480056519836713138) (lf 7969885227341442498568) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 24741763391493) (lf 1008893184392585246) (lf 24741763391493) (lf 24741763391493)) (node (lf 4094009373) (lf 7896107269240841109532) (lf 4094009373) (lf 4094009373)) (node (lf 15101272279) (lf 1130538755930636302) (lf 15101272279) (lf 15101272279)) (node (lf 210014640652350) (lf 8781478919489890746382) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 11208417415) (lf 3473723) (lf 134153572876356) (lf 11208417415)) (node (lf 11611234469) (lf 963870381587324982) (lf 11611234469) (lf 11611234469)) (node (lf 1646665) (lf 9298023796645367906344) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 1130534360702631992) (lf 1876069) (lf 1876069))) (node (node (lf 95668115988618) (lf 3285391) (lf 8560226090190170095654) (lf 95668115988618)) (node (lf 93091568025198314593222676) (lf 756691601501437976) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100344827939109294114947084) (lf 7896125293534955274286) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429720636300764741676) (lf 1152999579059339272) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 48929945329673) (lf 878294296783290396) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362543157) (lf 1135030259721961496) (lf 4362543157) (lf 4362543157)) (node (lf 14832672917) (lf 1130493675550572552) (lf 14832672917) (lf 14832672917)) (node (lf 974963) (lf 81373255860236) (lf 974963) (lf 974963))) (node (node (lf 88858040197222780681601030) (lf 963862690173468712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 532543) (lf 6420241643651337650206) (lf 532543) (lf 532543)) (node (lf 2056415) (lf 16845553686) (lf 2056415) (lf 2056415)) (node (lf 3416479) (lf 127553281785876) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204363) (lf 3375385) (lf 8560036930209727168534) (lf 1204363)) (node (lf 57728185999399) (lf 963864884028997667) (lf 57728185999399) (lf 57728185999399)) (node (lf 175926223011896) (lf 8264952079822667284510) (lf 175926223011896) (lf 175926223011896)) (node (lf 1810589) (lf 13288824902) (lf 1810589) (lf 1810589))) (node (node (lf 109962438189188) (lf 3342663) (lf 130856380121176) (lf 109962438189188)) (node (lf 11745452175) (lf 1135012667535654947) (lf 11745452175) (lf 11745452175)) (node (lf 57730333745161) (lf 7379508371979579588652) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369543845) (lf 1130537660177088582) (lf 15369543845) (lf 15369543845))) (node (node (lf 1220629) (lf 3408255) (lf 1153049060304551992) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1134999473395925016) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5436432399) (lf 9298077846437966217268) (lf 5436432399) (lf 5436432399)) (node (lf 7449927727) (lf 135249057988616) (lf 7449927727) (lf 7449927727))) (node (node (lf 103914386137229) (lf 963877533110681628) (lf 103914386137229) (lf 103914386137229)) (node (lf 499739) (lf 7527046286976412385308) (lf 499739) (lf 499739)) (node (lf 12618104419007622332438) (lf 1130494775330652172) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986815033) (lf 8560226075896518934540) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 130852890460196) (lf 4630814725)) (node (lf 15637749925) (lf 878307492130979886) (lf 15637749925) (lf 15637749925)) (node (lf 1728707) (lf 7896125284738862252062) (lf 1728707) (lf 1728707)) (node (lf 141302345490641) (lf 16846340214) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 5167620109) (lf 3490135) (lf 6789149506826970382372) (lf 5167620109)) (node (lf 12953428137) (lf 963882483530252364) (lf 12953428137) (lf 12953428137)) (node (lf 114912455598217) (lf 9298059827641410191404) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 1130537661385048152) (lf 16040911047) (lf 16040911047))) (node (node (lf 1237015) (lf 98966985670680) (lf 1153055658179723332) (lf 1237015)) (node (lf 105015777091735) (lf 1008901980485435416) (lf 105015777091735) (lf 105015777091735)) (node (lf 5436448841) (lf 9298167919530025418806) (lf 5436448841) (lf 5436448841)) (node (lf 17248886993) (lf 8560117987306438590472) (lf 17248886993) (lf 17248886993))) (node (node (lf 8191210140077751713934) (lf 864777994370547742) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056371) (lf 8264952078723155656732) (lf 2056371) (lf 2056371)) (node (lf 9076798002144061472918) (lf 10403037198) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436585662906428) (lf 129751902421006) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 1543626759) (lf 3359023) (lf 118759604551736) (lf 1543626759)) (node (lf 1417261) (lf 918841538447507508) (lf 1417261) (lf 1417261)) (node (lf 5839069255) (lf 9297942731852075089960) (lf 5839069255) (lf 5839069255)) (node (lf 1876163) (lf 1130531060959739942) (lf 1876163) (lf 1876163))) (node (node (lf 122891) (lf 3195235) (lf 8560262117887677497380) (lf 122891)) (node (lf 1482805) (lf 711654505045000216) (lf 1482805) (lf 1482805)) (node (lf 15772262603) (lf 7527091332868290822190) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 140754334695542) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782145159) (lf 117653516083224) (lf 1153055658985029712) (lf 118209782145159)) (node (lf 35737953558581) (lf 918839882200645656) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564352197) (lf 9298167929425630068808) (lf 14564352197) (lf 14564352197)) (node (lf 8389566565) (lf 8560226073697495678984) (lf 8389566565) (lf 8389566565))) (node (node (lf 88255274414891845003001860) (lf 1135014319085289502) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559197) (lf 8265060165114212745244) (lf 12953559197) (lf 12953559197)) (node (lf 123159866687688) (lf 1130494775867523092) (lf 123159866687688) (lf 123159866687688)) (node (lf 17249050849) (lf 7674737325460087685134) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1677795335) (lf 3408193) (lf 118760544075846) (lf 1677795335)) (node (lf 12684992677) (lf 1008913531129298998) (lf 12684992677) (lf 12684992677)) (node (lf 40136939708425) (lf 9298059825442386935848) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 1130512371275055172) (lf 7047258149) (lf 7047258149))) (node (node (lf 5435940877) (lf 3408249) (lf 1153049059096592422) (lf 5435940877)) (node (lf 134702322573477) (lf 819741997224149016) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912724082829) (lf 9298122879135705120814) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726093) (lf 7231799291609604079624) (lf 15906726093) (lf 15906726093))) (node (node (lf 10330573011789929414664) (lf 783712101566103580) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953443865) (lf 7084261378811794538524) (lf 35737953443865) (lf 35737953443865)) (node (lf 1098999269854691476) (lf 1130512367248523272) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7986667575) (lf 101164465455116) (lf 7986667575) (lf 7986667575))) (node (node (lf 88859811120685952352403462) (lf 1008913530189774888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228243487) (lf 7527046288075924013086) (lf 4228243487) (lf 4228243487)) (node (lf 2056395) (lf 1130512368188047382) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 9002893894868871446548) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286739) (lf 3326217) (lf 114359276273686) (lf 286739)) (node (lf 127005875298439) (lf 878300894926897196) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953575583) (lf 6715398556030482104350) (lf 12953575583) (lf 12953575583)) (node (lf 8389402717) (lf 1130538756467507222) (lf 8389402717) (lf 8389402717))) (node (node (lf 4899151881) (lf 3547567) (lf 135253218738246) (lf 4899151881)) (node (lf 103915460010125) (lf 918839888039215168) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166964745) (lf 9298122875837170237480) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564517) (lf 1130531062973005892) (lf 7852564517) (lf 7852564517))) (node (node (lf 1225023080049508360) (lf 3187075) (lf 8781541992974418231352) (lf 1225023080049508360)) (node (lf 101716973625493) (lf 1008893184392282136) (lf 101716973625493) (lf 101716973625493)) (node (lf 130306155323589) (lf 7379562419573154644020) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676909) (lf 90169080578056) (lf 15906676909) (lf 15906676909))) (node (node (lf 253979) (lf 864776894657355804) (lf 253979) (lf 253979)) (node (lf 101717107974313) (lf 9297870667660967264284) (lf 101717107974313) (lf 101717107974313)) (node (lf 48934106587207) (lf 1044920334828765192) (lf 48934106587207) (lf 48934106587207)) (node (lf 135805189939383) (lf 127552744914956) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 9076626829067826954262) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 1008900880973979692) (lf 57728185999369) (lf 57728185999369)) (node (lf 17248559293) (lf 7896026205547059920926) (lf 17248559293) (lf 17248559293)) (node (lf 15101321375) (lf 14496235547) (lf 15101321375) (lf 15101321375))) (node (node (lf 13624254603) (lf 3490125) (lf 134155988795496) (lf 13624254603)) (node (lf 12819226767) (lf 918844288233209928) (lf 12819226767) (lf 12819226767)) (node (lf 119310502125765) (lf 7084369473998944649260) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986864231) (lf 1044949473161969744) (lf 7986864231) (lf 7986864231))) (node (node (lf 83417800140907063963435012) (lf 98966985793588) (lf 9076689904751377694788) (lf 83417800140907063963435012)) (node (lf 65424767508519) (lf 900814488306286616) (lf 65424767508519) (lf 65424767508519)) (node (lf 1504262754050588742) (lf 7527136373262611120182) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1958125) (lf 8560027915313891016712) (lf 1958125) (lf 1958125))) (node (node (lf 990895282651873420) (lf 1134992876326379548) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 417819) (lf 6715398554930970476572) (lf 417819) (lf 417819)) (node (lf 135804250415303) (lf 936833944040112140) (lf 135804250415303) (lf 135804250415303)) (node (lf 7047159865) (lf 82472901722126) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 108862791794726) (lf 10000375941)) (node (lf 15637749897) (lf 1008901980485607470) (lf 15637749897) (lf 15637749897)) (node (lf 97926681079912863791333380) (lf 6420241649148895789096) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005191888) (lf 1130504672546062372) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 95118293049477) (lf 3490139) (lf 7305739405685070168100) (lf 95118293049477)) (node (lf 1466419) (lf 1135019264605519939) (lf 1466419) (lf 1466419)) (node (lf 119311039013001) (lf 9298122878036193493036) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 1130537662458789992) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 47830836387863) (lf 100060054863896) (lf 8560262136579375169606) (lf 47830836387863)) (node (lf 135801968418983) (lf 918833285130780696) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101206733) (lf 7896125303430559924288) (lf 15101206733) (lf 15101206733)) (node (lf 7986913395) (lf 7305793433487435923464) (lf 7986913395) (lf 7986913395))) (node (node (lf 417827) (lf 918823944785068062) (lf 417827) (lf 417827)) (node (lf 4362575925) (lf 8264961085922410414108) (lf 4362575925) (lf 4362575925)) (node (lf 5973401673) (lf 1130512367651176462) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513900345131228) (lf 6125057700878335901710) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9597689991) (lf 3391797) (lf 135252279214136) (lf 9597689991)) (node (lf 59927477723173) (lf 1008913530995081268) (lf 59927477723173) (lf 59927477723173)) (node (lf 118210990497927) (lf 7084369471799921393704) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892515) (lf 140754334040102) (lf 1892515) (lf 1892515))) (node (node (lf 2080497675) (lf 3178857) (lf 9076870031144286797860) (lf 2080497675)) (node (lf 31339638464533) (lf 819740897712504856) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388872717) (lf 7896071250339426730030) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478797) (lf 6051171642093026263048) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13745439023113) (lf 138549404860440) (lf 1153055660595642472) (lf 13745439023113)) (node (lf 35737953558553) (lf 1008916274136809496) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832836805) (lf 137997836312584) (lf 14832836805) (lf 14832836805)) (node (lf 16443662517) (lf 8781695088973470040072) (lf 16443662517) (lf 16443662517))) (node (node (lf 8412526040113757855906) (lf 878300894658461736) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12684992669) (lf 6346436652957855711262) (lf 12684992669) (lf 12684992669)) (node (lf 1827037) (lf 1130522263658627092) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 90169885884436) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 135249997512726) (lf 1204357)) (node (lf 8486322021408760414342) (lf 864785690951942188) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 864796144030826654) (lf 7895990176750040891422) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8389369885) (lf 12348489755) (lf 8389369885) (lf 8389369885))) (node (node (lf 110512261111943) (lf 3260741) (lf 129756331606096) (lf 110512261111943)) (node (lf 25841409253391) (lf 963875884313002048) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120437257) (lf 7084333445201925619756) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 1130538759554515012) (lf 15638241477) (lf 15638241477))) (node (node (lf 1543675923) (lf 3416479) (lf 8560226100085774745656) (lf 1543675923)) (node (lf 134702859460773) (lf 810740295393411096) (lf 134702859460773) (lf 134702859460773)) (node (lf 130306960629901) (lf 9298023803242437673012) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590605) (lf 108860778528776) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269899) (lf 900805692213452828) (lf 1269899) (lf 1269899)) (node (lf 864792845495992488) (lf 8264898035527627112476) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 65426781003847) (lf 1130537656016338952) (lf 65426781003847) (lf 65426781003847)) (node (lf 1112522164304265398) (lf 135249326424076) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 101166076067876) (lf 2483101701)) (node (lf 92919941079177) (lf 1135014320024813612) (lf 92919941079177) (lf 92919941079177)) (node (lf 565315) (lf 7896071241543333707806) (lf 565315) (lf 565315)) (node (lf 1585320401323098192) (lf 15838961772) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1155085) (lf 3539279) (lf 135255768875116) (lf 1155085)) (node (lf 8781505959233624260750) (lf 1008916274136809539) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035271) (lf 7527136367765052981292) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 1130537660848177232) (lf 7986798631) (lf 7986798631))) (node (node (lf 10537312403) (lf 107212852920344) (lf 8707800059272789360708) (lf 10537312403)) (node (lf 65424633159703) (lf 1135001672419213336) (lf 65424633159703) (lf 65424633159703)) (node (lf 1712209) (lf 7527172402059630149686) (lf 1712209) (lf 1712209)) (node (lf 1958097) (lf 7674593206973476683784) (lf 1958097) (lf 1958097))) (node (node (lf 1288063580369010710) (lf 774708756708950046) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1548459) (lf 7895990175650529263644) (lf 1548459) (lf 1548459)) (node (lf 135804116164759) (lf 1130531059214909452) (lf 135804116164759) (lf 135804116164759)) (node (lf 1693417238545760312) (lf 91268994875406) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 129753513033766) (lf 13221666949)) (node (lf 7181033515) (lf 864790095440904244) (lf 7181033515) (lf 7181033515)) (node (lf 125907840344261) (lf 8264916056523206393896) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564909264) (lf 1130534359360454692) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 774704907278172292) (lf 3408225) (lf 8560172045895129923620) (lf 774704907278172292)) (node (lf 92487031301390908245950482) (lf 1008923977362178134) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7969930299079227113608) (lf 7379508373079091216430) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282128667113555558440) (lf 1130537662727225452) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 84023517546404981246148614) (lf 109955995164696) (lf 9002983999846767853648) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 864791188308672536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7718232147) (lf 9298122889031309770816) (lf 7718232147) (lf 7718232147)) (node (lf 16443662515) (lf 9076680864566774104072) (lf 16443662515) (lf 16443662515))) (node (node (lf 1466531) (lf 963859941058854942) (lf 1466531) (lf 1466531)) (node (lf 4094074925) (lf 8265006121918684200988) (lf 4094074925) (lf 4094074925)) (node (lf 53332287234073) (lf 1071941932995690510) (lf 53332287234073) (lf 53332287234073)) (node (lf 9335178535360133824700) (lf 7305739393590442262542) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 118760409858116) (lf 10134610055)) (node (lf 11068532857727317475340) (lf 864791188510081078) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1035937878814244998) (lf 7379562412976084877352) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990851) (lf 1130522266074546232) (lf 1990851) (lf 1990851))) (node (node (lf 783713206178758790) (lf 3195245) (lf 8560118003799113007142) (lf 783713206178758790)) (node (lf 93089501971846011145191444) (lf 963856087935844376) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100344827939109294114947140) (lf 7896107279136445759534) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 7969633025762309292040) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 48929945346057) (lf 711654507528044572) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825655833) (lf 1135019264605519896) (lf 3825655833) (lf 3825655833)) (node (lf 14564237461) (lf 1130485978969063432) (lf 14564237461) (lf 14564237461)) (node (lf 16443547829) (lf 1153056753664835592) (lf 16443547829) (lf 16443547829))) (node (node (lf 1368103) (lf 900827139132686376) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 7527028273677414498334) (lf 4362592311) (lf 4362592311)) (node (lf 1810587) (lf 1130538756333289492) (lf 1810587) (lf 1810587)) (node (lf 3260675) (lf 108861583835156) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 8560027923010472411158) (lf 1204359)) (node (lf 22542605918217) (lf 900827139401121836) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702584) (lf 7379508364282998194206) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101304989) (lf 13154607172) (lf 15101304989) (lf 15101304989))) (node (node (lf 900812293645844612) (lf 3211591) (lf 17181573200) (lf 900812293645844612)) (node (lf 11142328850567594852366) (lf 1008911880586788928) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57730333810761) (lf 8264925065921484406828) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676901) (lf 1130531063107223622) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013723795) (lf 3539325) (lf 1153035866164822072) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 918826688060915736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8707854109071898132620) (lf 9298059832039456702516) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909419) (lf 129751499767816) (lf 909419) (lf 909419))) (node (node (lf 10478164998020038606868) (lf 918841536836894748) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105565532881064) (lf 6715389547731715719196) (lf 105565532881064) (lf 105565532881064)) (node (lf 12617969311018801217558) (lf 1130484879725854732) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 7986913369) (lf 1153022669072302092) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 118758262374436) (lf 4630618117)) (node (lf 101716168335497) (lf 864786790262095907) (lf 101716168335497) (lf 101716168335497)) (node (lf 1614019) (lf 7896107270340352737310) (lf 1614019) (lf 1614019)) (node (lf 193520556769360) (lf 16846323828) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 42333143932939) (lf 3408215) (lf 135256305746036) (lf 42333143932939)) (node (lf 12953444521) (lf 1135017070347386952) (lf 12953444521) (lf 12953444521)) (node (lf 128106595147913) (lf 7527172396562072010796) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 1130531064315183192) (lf 15638257863) (lf 15638257863))) (node (node (lf 12147990677) (lf 92369915805720) (lf 1153040265016705092) (lf 12147990677)) (node (lf 101717107957911) (lf 900815587817930776) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510223433) (lf 7896125297933001785398) (lf 6510223433) (lf 6510223433)) (node (lf 17248919761) (lf 7305739390291907379208) (lf 17248919761) (lf 17248919761))) (node (node (lf 999886538786652302) (lf 819744752982736926) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564843) (lf 7379508363183486566428) (lf 1564843) (lf 1564843)) (node (lf 8191327264458147414166) (lf 1130538755796418572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 114358739402766) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1543577607) (lf 3440941) (lf 107764488110136) (lf 1543577607)) (node (lf 11745452171) (lf 900818886352986164) (lf 11745452171) (lf 11745452171)) (node (lf 13758931077) (lf 7379481348182792060968) (lf 13758931077) (lf 13758931077)) (node (lf 1892581) (lf 1130511269750145062) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980775231620) (lf 3514795) (lf 8781541981979301953572) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 1135030262339436640) (lf 12282388627) (lf 12282388627)) (node (lf 1663051) (lf 9297969756748374245422) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 140754334629998) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 100615985488007) (lf 112163272884248) (lf 9003056057440805912656) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 1008906378532012056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990867) (lf 9298077857433082495048) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 8560181037701221892104) (lf 2007157) (lf 2007157))) (node (node (lf 29140078338053) (lf 1008913529518686238) (lf 29140078338053) (lf 29140078338053)) (node (lf 8389107757) (lf 8265042150715703230492) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 140754333843470) (lf 14564384969) (lf 14564384969)) (node (lf 25636552766) (lf 9076626824669780443150) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 135253084520516) (lf 13355901063)) (node (lf 11611234445) (lf 963877534855512118) (lf 11611234445) (lf 11611234445)) (node (lf 44535120453701) (lf 7527172394363048755240) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315726437) (lf 1130537659237564472) (lf 7315726437) (lf 7315726437))) (node (node (lf 95668115988614) (lf 3482023) (lf 1153035864956862502) (lf 95668115988614)) (node (lf 101716973740197) (lf 774706000279355416) (lf 101716973740197) (lf 101716973740197)) (node (lf 100344827939109294114897932) (lf 8265060175009817395246) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429788191944845393964) (lf 81372987424776) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 48932092846101) (lf 774708756574732316) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339638497305) (lf 6346391615862070296604) (lf 31339638497305) (lf 31339638497305)) (node (lf 16443285653) (lf 1130494775062216712) (lf 16443285653) (lf 16443285653)) (node (lf 974951) (lf 7231790286609372577804) (lf 974951) (lf 974951))) (node (node (lf 88859811120685952419553314) (lf 963862685005930536) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4228309039) (lf 6641602572536254922782) (lf 4228309039) (lf 4228309039)) (node (lf 1826971) (lf 1130494776001740822) (lf 1826971) (lf 1826971)) (node (lf 3449251) (lf 134150351650836) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335435) (lf 3424537) (lf 7305739397988488773654) (lf 1335435)) (node (lf 57727112241161) (lf 963864889196724268) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575609) (lf 9297969747952281223198) (lf 12953575609) (lf 12953575609)) (node (lf 16980353229) (lf 16845946950) (lf 16980353229) (lf 16980353229))) (node (node (lf 1138699) (lf 3457353) (lf 134154915053656) (lf 1138699)) (node (lf 16040452267) (lf 1135012670153392192) (lf 16040452267) (lf 16040452267)) (node (lf 99135164195684672269221896) (lf 7527082324569524437036) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 1130538759688732742) (lf 1892455) (lf 1892455))) (node (node (lf 15944596496403) (lf 3441023) (lf 1153056756886061112) (lf 15944596496403)) (node (lf 9002857885867424645268) (lf 783720896249823256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7449747527) (lf 8265105214304626065460) (lf 7449747527) (lf 7449747527)) (node (lf 909359) (lf 17180983304) (lf 909359) (lf 909359))) (node (node (lf 121506572181645) (lf 1008895937198424092) (lf 121506572181645) (lf 121506572181645)) (node (lf 516147) (lf 7895981168451274506268) (lf 516147) (lf 516147)) (node (lf 119311441748167) (lf 1130504670935449612) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986683961) (lf 8707800028486463782924) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 134151425392676) (lf 9463472261)) (node (lf 101716168319113) (lf 918829992434565166) (lf 101716168319113) (lf 101716168319113)) (node (lf 1613893) (lf 8265060166213724373022) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 2097179) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5167751181) (lf 3359067) (lf 7305658340891777351716) (lf 5167751181)) (node (lf 1417385) (lf 1008918477656555596) (lf 1417385) (lf 1417385)) (node (lf 128107668906181) (lf 7896125292435443646508) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 1130538760896692312) (lf 16040911015) (lf 16040911015))) (node (node (lf 17044108140563) (lf 98960543219736) (lf 7969930297422576746566) (lf 17044108140563)) (node (lf 135802505339063) (lf 1135002771930857496) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510223437) (lf 7527172407557188288576) (lf 6510223437) (lf 6510223437)) (node (lf 2105577) (lf 8781478916191355863048) (lf 2105577) (lf 2105577))) (node (node (lf 1335331) (lf 878307491057238046) (lf 1335331) (lf 1335331)) (node (lf 2056363) (lf 9297969746852769595420) (lf 2056363) (lf 2056363)) (node (lf 9076798001593970114710) (lf 16845488142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436585126035516) (lf 130851414065166) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 2617368583) (lf 3408175) (lf 127555697705016) (lf 2617368583)) (node (lf 24741897609229) (lf 963869287243235380) (lf 24741897609229) (lf 24741897609229)) (node (lf 6912925767) (lf 6715425583125804515368) (lf 6912925767) (lf 6912925767)) (node (lf 1876131) (lf 1130533259983028262) (lf 1876131) (lf 1876131))) (node (node (lf 122887) (lf 3228003) (lf 8781623046772594769956) (lf 122887)) (node (lf 31339638579237) (lf 756690501989793816) (lf 31339638579237) (lf 31339638579237)) (node (lf 13758980235) (lf 7896026214343152943150) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 76974940848136) (lf 15906726059) (lf 15906726059))) (node (node (lf 963857191810515078) (lf 117660831105048) (lf 1153056758496673872) (lf 963857191810515078)) (node (lf 31339772813353) (lf 963875879145439256) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564352149) (lf 8265105227498765598796) (lf 14564352149) (lf 14564352149)) (node (lf 8389566517) (lf 8707800026287440527368) (lf 8389566517) (lf 8389566517))) (node (node (lf 88255274414894044026257412) (lf 774711505823563816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980123837) (lf 9298077833243826683932) (lf 16980123837) (lf 16980123837)) (node (lf 761939) (lf 1130504671472320532) (lf 761939) (lf 761939)) (node (lf 17249050817) (lf 8781587005880947834894) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2751537159) (lf 3440961) (lf 127556637229126) (lf 2751537159)) (node (lf 11611185293) (lf 1135007172595253302) (lf 11611185293) (lf 11611185293)) (node (lf 48933703852103) (lf 7896125290236420390952) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852630117) (lf 936856485035114564) (lf 7852630117) (lf 7852630117))) (node (node (lf 5435940873) (lf 3424633) (lf 1153029269094957112) (lf 5435940873)) (node (lf 134702322573461) (lf 864777994168942616) (lf 134702322573461) (lf 134702322573461)) (node (lf 130305886871749) (lf 9298167915131978907694) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726061) (lf 7305586267904576503816) (lf 15906726061) (lf 15906726061))) (node (node (lf 10330573028832560988180) (lf 810737553593761820) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543145) (lf 7379409283991684235292) (lf 4362543145) (lf 4362543145)) (node (lf 1098997070428668052) (lf 936833943771676680) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7986896983) (lf 107761535320076) (lf 7986896983) (lf 7986896983))) (node (node (lf 100617059377319) (lf 1134999476013858856) (lf 100617059377319) (lf 100617059377319)) (node (lf 516143) (lf 7895981169550786134046) (lf 516143) (lf 516143)) (node (lf 1663131) (lf 1130517865746268182) (lf 1663131) (lf 1663131)) (node (lf 3383707) (lf 90170020102166) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p37977 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a6e30885db0c914a663ee864ca52f182c05f923b0dde09c494ac91310b323dc42c52938d3a07b2948c5630c014a3e05180cea51b1d343b8528b8e9a1a643b841bb87620eac31381baa5130cfc19c83c29f3f02fc7cf52878d3a04dc0f6528588120d3a8abc11302bd453e05f8bdca227444c8ab914d0f4a443a0edc1c1006a09a40ed5113a226453c3d1910ca2271e9c3d09112a50704dc18c5281814603ca93fc0a301dd49f605180d28f231ec43f2478d8f1a198c3c851bb831646ec3004651825e49da327c6510bce193a93dc91f10df240443752798c3a15dc0d252778c3a06920d3c189034d49d631386488eab063c0c480d08aaf155c3aa5273814603c2938c1cd04a6009a193c32703f549be00c8672a4db0404849526b88620194231526985a20f0a933c3b10c01499642388e6912b22544838800a4c7005c00e80f0a4c3126c2408d7c9bdb39dc1738dec8ea319cc3d987510c01497e1b783811a4949761d4887b123621c292dc1c123e6077a486c3f108291fd648687f5119e18ca47fc7ab0fef1fdc47f5259879a1eea3dcc6070f71495e21784469eef00d401e8f76a4ab241c44a5253864e31a2928c1c103b5493e0348094a49b10bc33d848d088d492e173867d00720772924c76d0f95036626c860509e1035606a800d01b1411e8238632a48f18642268512a48b061c1fc8145035d490e0c383fd01d206c291ac3f1246949063b487630ce548f63bc87d2a4770f5c37787bea41718d4823c41909ef235446b88828373062c0dc44f389e6178427b5001a3f220d23e6c61f0f9908fe3d887cb0f9a1d343498672813b0724021869b061208fc0f5409b813a002c04d4df380d2026a3f6c01d002e18a407847eb80121fb43f5481f814e13f406945af8b5e180207bc07701ed11ce31a846d8fb208d68c088cc8423240440f40f7887216cc360847280ff015c02c805b00aa014c03f8fb5200a411c15181cb247241fc07b86c3210e1e7482c82310682082207bd23920fe072c91d821120b20d343ce9086810319f40ed407f80ae016402a8053087201fc6f98fa720020a8c36280f708e6482c314840b037101fe080805900aa014c03f8fb720920a8c3629239241648ec846834d20b61e7484a407f80fe01f4040805900aa014c23686c5244a48ec11a923d247248fe91f8fba846b1b1491d9225054608d491fcfb90f4e3ec291dc1cb2475489621c9224846b0a8c7dd84af046a2c5291ed20b0d8a10e407b815b08e548ee1188341041d15ce2d384708ac315842b98600a473072c35c823504191e3e1a6878e855b02a415680ee85b30b641e152378c32145a91ac3cd083148a6089816288db014c2369229209511b621c846ca453014c914904d087248dc23986c1246948de0299229209a16cc91ac79b20a548ce21b81c900a2009a918c5550c01205648488149b9f37446e78600a45f1a7402884589123232c448483f921220fa3c7c74d0f1d48b616e8390a4570d74587446d8b5212b42365229895e489e35b921ca44b16a42568470a447169c3c740ad831e02b2150c2a105360f0a910c0ab01e1487e21c846ca43b10e4237521b8872486a90bc60f0c123322418d2171061466629487f9106d22b68cc88aca4371b1423752198a8619228bbc61722ed22a645492179236233290ac135025e009a909c6190af54846360920f887211ca906c4390d8a11ca8fbc18923ed482e0e586c50421482630985430a25481e2aa8580a3eb06248fa48f9923622a240bc8f5102d23c647c88f0a40b184c28952038f621f32445c90911154806362820ea3ff23c447c888c916b246c45a51fd904e233a3fcc7f9115921564878854a3f7462c46748bd91ae22f28fcc7f7117147b60c491eca3ef18848fac3dd034d47ce44888cb108945e63109178a3e321a44808828a3db188c8f651ef9116242447451ed87d6069a8f5c3f507fe338a8bfc65522fe23b28f4c75f07a61ef28f3d1810fad24668b989148fff1ffc48c87d8a3cb100461151e38fae47868c0890aa3bf24748eed18b23930f448e451db86b247661dd82aea3af03240d351d5839a073c1e151d3882e45ec3ec51d189be18028e7c7b107d21c443e751cd8f2e1e5484c51cb843241028e4c60f0ebe1ef28e3c3ef234547163fc880f0211470e43e8827921e209a8e0d1a90829204644181090ff71fec40851bf879a0f2465e51bd81da06ea8ddc119037146e617991b790fa219e4878866a36b10ec21e8600a3670b2417951af85a246ba8d8c3cd07962f628c4c0e3231146be12883e1078546b60c2860f032d46ae1ba875f082a1eec8d4d18b10f9469e1c08375168946963ff88b50b31468e1648332a343183c3de519f907a211e4838846a33b02bc08440f581ea005407b519b90f6105246dc925110b10543fec7fd1109218e3fe88628fd31fa446d8654a33323dc49051978fb2465614b91939242218647b886090bb246c42e51918226009a8c7c18b037546362aa857ca317243c4865189830e0fcc20c81b1230f21ec8c2c91b1061460e491883991ae20e28c0c91b123145fe48388daa2fb10648bdc919123621ea8bcc189019a45de1f381a6a2eb0f2c0c284190176220c0cc91738ff620b220ec827121e202a0d2c1890349106e20e8399083545c60c286090796065a8b7c18707e606ba8b6c4dd0a21) (ReplayFast.packedGroup 6 0x39247258600a3b710248ed535fa3de4bea9acd2fb0cf600ec474888b26394d1e2e185d116c94bee33d86cea5874b0c96752b589ce493294bc52120654a1e34a8458a49340dc3d39038a3af102c8e3c627231d46f630b81a2a1af148c86b491b854a1afc106490f902e0022483c6c508e1240635b8470841f08c410748f783924a1a223c42f088d23d61eb929691cb10dc9ac48e380e24d42470c03f268d237e033934691af10c495a48d580ca4bea040c1c10101232e3d8924881b314cc06c4197830a065a0d8c1870361232631091d683bf07040ef41d9838207620eec1c103b906660c28198833706140cd4193830a064a0cac1850329110e2178442888b10bc222444b885e112a463c35d238d06ce0c381b2835f061c0d741ad830e06b20fec1c303f907d60e181f488c710c423141f9838607e20fbc1c303ed221e20691bc88931244224483b910e20ea417c887105d204e443881290ef235c43b48a791ae2352450c8d7114d21e646b88a09047235c41147f390f21fca403c879100d1fc646587f09137232c44d48a591ee229244fc8f7113d214647b8850901f23dc4074869920221a243ac90f10e91fbe48787ee9147243c45148b1923622c2435c91b10d521ce47a8872859f23d416747e7920e1f9a32ac8e50ca9231647186549183238432a48bf91be19522f2c8c90bc922ce46285e4916322fc2f24877918e179243ac8c10bc9154e459855290e722c42a943a990ee0ea2432c87507511fbe43983a8859f219416740098fde00223f3c7e700111fc63f880088fe71fcc00452f383124bca9aec6bd08d54d6e30b9274a557175495552cf80ca4b3a1abc43906ad0c7e21c831ea527072494945578f66155a0edc68303b53dde01c8f768f9b1ec43e6524b8446492a912c07724490ab603882aca2ef06248bb411b831a046a12dc1cd04b508360e5820c8417072c10544e1887613820d0c1890341068e0c481a2835306240d441ed839207b20f5c1c903d5079e0e481e683d307240f4420983960822371c7b50dc51f2e3d887ca8f931ec43e447c78f621f1a238c43908e10b6e0e782da83cb07240f241b7831606da0dec18b037906d60c581b48f9f1ec43e751a187b2468222cc43708b14c263609308869707341a552e780e24b9a917c437245d473e30f91cea6b3142422c5357804e19941065355801a0a8c07953538aaa16d29a8c233012d4d3e1218df2a69b01ac0e58233054608329a5c4b524394d26255921ca68f090c049534580da483a224c03b08914d0e09d801d019d4d0635e921ca43712d4036921aa67f12d421c85a706ad4cf6035823301254b8634a92e0a35f10248d7482d905a0ea446b8876909f21e4427533b848610a41cb52ef843a4bba99cc4df0a2d0cd619a83c2888f00dc05f8446a66f03bc162927f01521ce4145533588ea4b22999c6710cce1e22994c06726514cc635d8788a65f0c849635265a4ca1b3a996c04509824aca995c163003a03ca994c093264f003407953258fd6225a991c1cb06861b0c105420f8396083c106833505414a9e36092a6889310bc33d8448a64308c4900531fa386104a461c43111854a461519280a41b01e490645758aea4a4298ec42f089107ee0e181faa5df070c35292ee86971b7c1a5531b87ca0f0a98cc23106820e5298bc28d250148060e59200a62b00b40ba808c9187162c23148b98bca22e448088c2a4030d049005313814e1802988c073241d4c3e36187888b63043c0b5814e8b5b16c42d6530d909e195443c88e48abf157c300530b80e649ca984c43900ee16cc23852ad80c24ab2983c6190af9242635b846f887201b423748ef921223ba982c041013121c648d887107514c0e15f80cea6030f8418e52ff851a0b1297ec24701354bee19292cea5f3010404a52f788721adc25b846ea5eb072c90045838082024a2bfc57f0bd2160a979c61d03454bc636b865b0f111abe26186aea5df0c940fd52e1886e012c97052ed8db21bd2975c339067e4b12974c10f029d4b9e1519238a5cb0cdc1e152e3851a03ca961d2c311354b862868458a5bf142c28086008b5b16b4300457388721ad4259857286970a7413c80a904b50d1e1a3834b0785237648488dd0ca94b760e5820ea5b71adc25486af8d1e1b5a193c1c300b21abc19352d9885e00c422452d7904e20ca96ac25907854b4e01885bca5a31d343c452cf83861ac40fd52cd88624b1c23152cb8b561e32964c24301354b1e2c2878ca58b0a0c13b83c2a587232c42652c18be6144295fc2850a1a034a95ec6bb0f26169633487248b4316942d086008b7b10bc34284488b7716ec2f885bca57701e490d52b98aaa16e295bc057029e000c04652af865e4aba95ac6ad0b26118a402c8cb10094ace034809886af1b04036847086ab0d541da83568d1b1a3436b524b8382492a957c1c3255d4ac6005815ea55f1a9403081fa88d710e423552ad8386043c0b4832503f6053c425881b91ea206a18fc07308dd0c6e18f83ad06354aae30892a98c4a1922900c07924014a9e2d3846aa54b150c94d4ca5879a0f1c1e48ca482cb00fc049801501a505860b2801702c14a8e95192a52072088482f52a5844a089c81752a39e2a3c2c1118f06a5433bdc78d82ed1e0d4a7e0e4804903c90d7e1bb835f06e22d3a94ec38306fe2d0a089c1130275)) (q (ReplayFast.packedGroup 6 0x9cc1cd826ea99b0f5405d8198a99744b47ae847d228153261008354a98f07fc1cb54c587d61f2aa41c623290552de31194b6a987188c1f587cb0e721f3aa60c869293552fe03985bea97b1a6c0f6523b8c0a48eaa1bc605286e48eaa5dc7090a2152e63fe85e4a96f0fac0d254b58ef63492a59c71f052d52c620a94afa2f61f5aa52c60f23c5525612580e10e3e52928cac61529291f6e38f91950fb552b630391e8a957092c47a54a98ab6046aa53c3df24055296200829710c22484a4e54a380e20822a50c75f0f55527e984890706a1527620087d8a9370f3c0e9837905e9526634b81e890c70a5c431852aa92f0474a1f54958fc2480aa49c69703cd50263089408a9230f7493b548f874a0bc2a46c3dd0855522e42d917303353cfe38f8f3ea9131a6c34b87ce91ff1de41bd88ff11a1521e1258270a90b1bbc30587c0a9070fac90154818c1648eaa3fc27105e621a442b547790aa219ca3b547d873e0bc2a3dc39f05e551e6312864ca8ef09c41d282f2a8eb1054a39c87b28e34604a23546fa84e21f2a36c20325091c1e3f888c48dff1c1c37f8672a8d71de4a34c3f50fad519e1b8890ca8cb22f42cc5463a8222332a30d18128bf1004a23544987d25122a2ec43f0af1516e0f08314a8b30b4418c54578be6145aa2ac3cd23821ef2a29d1a90f7d236e46d940ea4f71e14199927b0fad24461e98910a8a30fe40a6877d03660ccc4378834a8931854a24544f8d321162a26c6bf0415512e16b8559023524163fe8904a8931f74a1c54478ef21f5aa22c90b23d12446179886912221ef2a21d1ed0c460a1490154418aaa16daa1fc757063150f63bc877b1a6150ee9b38516a8731c2c9015437922a229c31754358ef65074a0754338b8618daa18c4010fae50be8c181b0a85b1b04235542b8e3e1f62a14c123032d509e8c591e8915b1f64456852aa84b15542bc5423815e066a27ac4d909e9508609b81a4a83f47843de541d8f561fdc48f541b90ee248aa0cc71f0fb5505e30b937aa82b1e143eb54138ef6052c1995411a302503e1fd940d8ef61f5aa05c2c910e150263129408a80b501427854098baa192a8f1c3fb0ef6478c8f448af8d72082a431c863115d501e3fb8910a80b229441548bd917a248aa01c7730fad500634d81e6a7ff138430053fd8afa15e49fdc04f250d4fe602681e4a7ef04f43b98352a7eb185c8fa53f38c2e069a80dc077243d3cb640788369dff102419a82ae9df7406c77f806500c63bea77fd01b1e5a018477f501b80ae016402d901a912b016424386b1011a225423153f18d224fbe02181e8a32301bc8c853ed8d6207e298dc2d126354fae03f808ca7d31a9402c92e303f60b241fb87ef10be0a5a9f3c07326814f9634e84b911c94f8e438885304e1142e025850b08b14f8602481e8a62b1a2498a474f8c52463a16dc74f05b54b7634e805125b94f7e026869b062607aa9eec87d082d4f6e12d83c28dc309d4370825aa7b300c404653d7845a48029eac239061207aa9e9c5a30b3e18029c4d38903b94f4614992e291ef23dc06753cf82ce02329e6c68f0976239602588e4a79713d445288b2a7930c1c0f553c585d24f129e3c68924ad4f1634381dc8dc7137437153c385a20d4a9c4d38902514f0634784bf0dad4efe1928c68a77b1adc25986d6a7774ee4107865703d607a417b827505420f0c19d8208a77309f418081e4a76f1b1410653b584ea0f0a143c301050d4ece0358098a763495c8f786cea75f019c0519296a75b00ec17381dca757018419281faa7531a6c0f553a78cae48729d2c69103d14e8e2f88648850f0a1c0f252dda5ba08340f591af03d14e8634e81eaa73f1a740f4539d84fe07a29cdc06901254c96218932511854e6641f836303b912de03684b7012d4bde03692f6a713205c421537d808a130c04b5315807a4c72971c6a5043e07e2436c803100220fc42381dd24a207e40fd83cf05c6092c1fb87ef10da0cca28dc059043e4c5228ac5150bd6146a94bc6b100ca211c97181f8a1cf009c0a880eea1af4d7c95a455f8ad6157a461c06311851e3e361878ea02b162c80a47c58e9a1f143b846df8dbe435a870c85910c9437e3198875119d436e361820ca1b309643394425860a10941cb50d7814a096a867d0cf1f59404e2c59012a19f40d42909297219e12dc81950cfa06a148486750d389ca4932867d0cf252e40d486984b52065434e869806d21bd433e94b90350b824df4867843f099a01b429190e1241e1e6c36086bd21cd434681c87a7205d433e2e0929721ae1334867806d0f36484486850d7a52e40d425590d50f361e8486d90d92712435a9cbc82722e14e5619b8162a5df018497750df8a46483c35e90dea7270f9c0d45391807e024a9c7c6bd241d4e363098510a1c3148c90786bd21c14e2e098811aa56b00dc95a53898e9a4cc29c3d387186e051469853878296051c611538587560d629c1c68f08b14e062f9864ca6ff1ad436b535180d64d429bec52120694dee1ee81a4a6f3101c0da5297a52e3eb29bbc40b03694dd605380d0a6e70b4c08d52f18d6a4bc29b8c6b525a14a5e9b0929720694dbe31081a2a6db18649b5c57b26d317e428953678be619229b2c23300d6246a41dc83b0bc94d8e31381b6a6c301b490f46af8d661aba86bc52121ad02b626f80ac9c93) (q (ReplayFast.packedGroup 6 0xda45ab5607a3861062b02c6192b39580e1f983812a3a5582b00c44d0a2957fe3ab9282abfb2cb41c08f7ca5070f8c94155fba30e06c2afcc37f07022c6aacac60b0dde5652afbc6a126b157d61f883f3182157ce0ac81b8abe30e0459e55ef89be5692af6d185248557ae0a5817eabd303ac01351bb837246ec0b155e7862e0c6402681e89047208c44155e585a6009aaf1c619089a56142bc49138c161bbc48955e187ae183cac089190f7d244e05f94811226229427a55df8c4206a2aeec87d104e5602aedc289063957663ab831cabaf4d140058045241e134aaeac7fb1105574e26e84df04b5574612b82aeaa5717bc2ff952b0a2d573e846903504324122ae6cfaf1f5a08647dd55cb80961352ae2c1a52b8a069a86cd1d521b20f0aae4c3f307de30a29d2c049274956d61f895b4ab8f0fccac655c5808e034aae1c1a7034a011c93e55c1ab0256fe8e1841aab7b038c7db55bb81ca3f12adcc1f11f5d56de7d68fbb044a0864772959f1f5d56d61f78ce0ab670b541e155b1886e10e426655af81c206c2ad6cfbb1f861e6c7dc557faafe0c72ad5c0f52b4e3f12ad4c8f11081569e07280e3182156960dc918f00de03caad1c3e105ee4ed2ad0c01d02c54d1626a93450999567e0358208ab3b1134288559b85ee0f0aaccc137035155c630e9570ab2f0e048345595817e13d629a84f4aaf71bbcabd5593817e0422ac8c11d0eae15fa8cfc1dd233e07eaac7c87d104e553aac6c0e3036123d61e6948111ea245c1d0958b8ffa1062ac4c40b07854e76024939ca8430f8ca1055878ffa36b2ac2c5f90a21560e1f08137019a06a2ac0c60f299955fe1dd828aaafb0744137557b817e09c2aaac3e30349550629a93bb817e53ba390c7210e4619ca116c22d277523de02888f68a0f187c28355258d4a5492a83c1892a0d544e02c9512a1af123486b54f78d0e5502a71c53329ed510e30f94e2a8530fa4a2153eb87a250a29e8c02b27d5146e24e851aa72b01649e84117822e4e5295fc04b257d4d1e2e6934690e710d44394553886a154a167c1c7059d1c161ea8704a82b0feca0a550987b25552948c07125214f1e01e93c6a7db01949f654c58d365422969c49325a516f601d85bca90b0f5ca4254218c3a50823c7c5ab0f1d0a1e0248286a77308e49dc52a788724a9a46bc06311ad4fc620391c6a3570f348d548c983122322443c18b110d0b6e17f82daa73f01449cf519587be4652949c6232989090612093f0920f01e4483526780a24a4a283c7b10a0e13e49339202aaf310048c291812ada06bc3b9813d0b71523ea47826a8e0b183438255778c1a105c8e18704aaeb18241e885d10c6647f4a825573834e540c0695571834a069c0519214aadf04d40d4556d88021f5aa4bc3d90c1e209c8c58197292e4682ab5c1ff250955a61fa8779295e36b2ab3c6130a8e191aab2c3c90825553e306954eaac718243194dad8702106a6d5cdad1b561802487c1b11e5a042a050c0a10066243aab0c147035d557e2e28636a3cb0fec8f2555d8c4e1f8c326555b8c66556611a87d6aaaf177c1fa877928ca1f5aaaac60f0331554e5e480bd1a7d554631081a68e231c443e6554f817a06622c7c58f10e955363c88eb2aa970fbc125841307520c8c14a5549808608eca4c41ada33206b216dc11505b54b8e02c92e2aa8f222c98a490989862422aa2c5d30ba2172c6ac5539831a063ca9c55438b4e1e32aa0c2ed03b954fe4459536aa7b08e418c5265a4ca07e2714ce171c5211e470e553b807a1a24928526f803649ba9d6c689275954e60e48049004d54de33d92568d2b129434a5535894a141c917428980920a22a99c05129315486a908e2e85131a5c14481e8aa6312ac04b5499850252629eac69b27a94e2634382ed271154be4bd80bb140554b602380ceaa5717fc0c485ef031e0354067804b0a21548e1519522aa531aac246821921ad549e9ea81eb060e15f2a92c677043e1b3aa91c18f031601c407c55218e723902a8fc60f07b21efaa8ed187082d4ede03c93b6a383183c8e0551ba81e460c922532f908e4954967932f08c5243e4878128912b05bc2c58894a97b0134a5e5519809e044aa8ac05b08c51a5634a9514aa2f0d0c3c555158a0e1162a89c21b02f20232a88c77b03f5543e5cd80bd196d4d062569340a5d31614190805702ce4ba2a86c6b9041939fe2d383529b4f0fcc20b4da19b4e13a42728da09b4f369c2768e7eaa17051c0d648cb8c360f9446552dd8d8a01e496e55098612079a382c0c103311bf637e87050ce547068e087beaa0f187405580a30c020ecc0d355058c1250a2a81d1ed008e52da0acc15302b2009aa80c5450e12187c2aa85d7089a534c2bc916d248153fe0c2860910e953f62aa85bea9f715542eb857aa97b0c4ca5e54f9886e10ec28854f78c0a13d2a7ac7030df619caa79c7650ed619caa78d40f046a18caa77c0850219465e12580e5232d53b6205862902b606e2a75c4d5099e1adc90754e98c125332a73c77908ba165429487f91175465e1ff871f232d539620581570369538e3848518a9c31824a6691fd0c65537e29d94dd8c125334a6dd1fd0c695366071853b036220c431b54d78c6e0424409c81311b15356044810ca9a71b4423284cca9a303240d454cf8bf217cc2dc439b836209ce418863284df) (ReplayFast.packedGroup 6 0x188ca5b830b0f9d5b1602c81faad874e6c9c8806b06b159f631191ed050a1f3ab20d67d2c8231cab60d1872b5d5aa610c9044840f53cc013820702ae5acab51c1d12d4557e6afc8c7307062d82b22c407085559061b6838316ad56ae20082d106a25acc0f1c773027a59020cac0bd032901d6ad5807503c610142068c31081234ac3bd80e3286158d6b22882485330f64aa741e380ea0fb4ad582c103c607bc14c8ce89de71c7c7df41e3857e078cad582c119d201d46398ef3081634ac0f887e520a93bce6748c3101c22d843f280851e3e5aa47e241e3857e0b04ad5807503c6102c6958ce918e607c477941e3ab560b04674807507da0ed4618840f2b5e20e415f892318e62d84042963506aa078c785961f0e7e3c7ab5fc3d923595af66708c112a362cf2adcc0e12b7101d615a8074ad77248c41c958cad7317b4aaa56b78ef234eab5ac47b1ea55ace168834ead632fc458d951b18d95abe04385d3030158de1ec860f2c6d3cfe0578f3ead5b245c3e056ab810a35c2b25c0e51f85548e0dc806f231d528e1f08133018e0682962c093272201040d04f3592164604a0a48afa50206d2156cc6d2c962fc43bd943084f31f948514253807e025203ac25304f208c49db93232b560f841608ce918e601d4168834116c202144578f1d1e1e35c46b98ef90b260f0c6a694ed18620ab40708ee4915f33a412a8c312d5203843f28fc480eb08c46398ce903de0824a518075036a30c40708dbf2a46568c4574f299e523cd213cd5ab04a65aac1c3838518e62d8404282d107c2097416e96ad1e1235c46b992c52b460f0c76f8f0704f200d410c8f171e2a1a0c3a0872903be3c4478c884109d21b6447886f4ad5b56ac12996ab070a0e1c63982d107c2026c3f28e411c86415496295a307863e448218279043242ac3a084c3212e41e428a84e71a915aae15f825305820e528c9c255273601a4006800f2326058ab54c06701de003446f55838c3a560a410c80f10415a8e08e8314ad3f542420e8102acff20e4491956cac435884110821b2059588678482151e0d587eb0f821d04363c52b0fd04d044e3c22acfc3ff288d094e160825285f70bec1e153b585a60f0a8c9c6292b49095699481b484a70afcad5825519d230c40708c7307c22d84042825303de548c8c982d12b3e35ccb518ee4a32731cc695836b2c39094e5b083e123260b441a781e31ae63b946b883c300de094c07741e387c201a40f18092a32731cc6748d2b2c4256e23eac3ff0e3e1f5214cc299232650aa938c22320593cfe8b995089de71f941b690f084ab062cad582bf18e633a41f08b61010a49c479f82d104aa567c9da83530d86083403887250e3e039477953b585a2567c0c583e102ae48e46b993b52545567e1f0933d03c7078cb3f4f3f98e633a4695944d2b3e0dac79f5271ab560afc6398b61010a33a454d969f07c20ffcb0f82d106a20d3c3b9815702a249c45e787d7292e2472938c18b07c25aa404992711ae60f0ab54c3e103c604cc18a561fab560afc6748c7316c2587c6955523aa4636f23eac7d51242218414c56a780d2058ab52c36f16c15a8e15683c2ad43003c0b1569fab560b046a8569d86da4112b4dc01501a156ae20895aaab17562c48b5699827a06f214cc71f05315a5e0ad8352ad2b05141995693810e174c0c155998c3a5662b48c3cd2d1f0fd4b46c4192d1721ecb44d181285556aea1095aaad0b182c27487be9e533ca410c8f6aad0714e4085429981ca0a62ad5c2b507ea5a14ad58b7519fe36b4ab4887b1aca4614a7695af188956aeb4196850fca0d6c1fa83cd0826390443d918523025a24ad583f506b60f34209887d2316209c72182d107c253b420595a32d1655a45f0568ba35a4684aecc11d2bb15a2659e95af288e2c1cb43d4ed16e15a16b4182bf07295a0e3f29069057e57e2b40c0e3121d59fe0208314acfb59f41be836718d959f65ab8365163559ee0428f0aacaf595c69e5679879a1ef2b3bc7e520d159d63c88e42ace7216441b5671980256bc64b566f90f6106ab36c7732ad959ae1f296698c3e1c243b687ce8df3465c5d046f7a63e064a329c6f90ca61bdab33c3692cc9589eb1387d4accb106c43d9181281b0fd4a0648db87ea0da446d5663815e02fc0d486211ac559863728270acbf038c8e2565d8a7a5352b2dd6072a9d56de96b954e847f46d411f48afab6e22bc7d747cd8e121f32b2cc3cb2a9d595e64481f119fd59561e6965387ea236ab28d41110f5593e07e9096ac9b012c2bd564b98b603845f85649879a4622b23c87b2c8b4614ac65643a81e32aab20d56d230606ba9fbd56d27ee06bab1fc1d1063558c6b188be0ac7b0dfc20d563b839e5792b1cc36514f158de3df89192a11515e2f3945684ab1ed412a83c2ac6b1dcca0c55d5abaa042ab19c067012d577e06695dea38b471441b47fb8ff6216ab18d581198958be6009581170958b664b958117615856b0a8caaac57122488756298a721174294519d8a724672114c0890d9a08a2b13c3a505220cc2b12c60f07b258640cb55e981da57a2b11c13329a158866748d2b18e6528cb0fc36b2c3558767d894a32089586e0f89044ac3324648d0561790b220aab0ad581178d584e93f800b24f9584622694faac1f463c05195a4ac1b47fc37a560b825a04cc01356098702)))) (q (q (ReplayFast.packedGroup 6 0x464aaf8d5f703a210a44658254a29f453c5d080bd1981569e0068092a3271f3406a42adad924a4a12ac1d104aa0c041ed8303060a0ab410987e520863fec85c80390d0e53dc1188245048620f4422883f20aa42ac78f8847100a23a402c86a503f6146cafe86ce855b074412a83db0729095603a81d105ba0954156919304261f947c88231048a090c11c905521563c7c82186a50cfa040401581dd212e20fc39d88e921621b3c13480871659464e0e88395055b095403a81d107160ab420395a72be2179ca91820923265bcc08080bb017e10a482a90972c1e1d0431090ab043e32028c9c255055a101c0e8838b232557c6ad381a72be25bcc05d960f95e202145c755f1880e464e21491931e3d569e2148f90855b01d415696432d7a02ec05f95a72be247dcb0a951b170909560e882dd04aa57dc10987e504620914121823920aa42ac78f904300b21a9433e802f03ba20f441f884711d207ec367849d2bfb12243bd90a32112550c85d55f7872a0742991cb61010a31ca17cd6a316e90a569c8803f002a033a12ad421015e0a540e8838b080e09542148f1f2ce201d4057829503a20e2c203825508523c7cb79818b26460354afe82f905ee3fec821960f0e4e1cd4286873b216a42ac83c95f7212d583e0e882f720860b1c991824b1c7e01d41ff90b12c1e099c31488710f1a2094b1690baabfb390c03a83c3014a033c00580470092082418e95fd20a95bce5968085189d59c65ab808518d957de24782252bed58b63be96311ac957f63ab96f884ab0954afac06927214c8e03a8cff19c25084b16941110490a5603a82ad052a57d4b799670852b33a46598d511a5630c41ff824b07ae0a52156c1d107165af415695a72bfa30a43bd81f1085242ec9919054a29f02ec8a7569981b65a62796c3e31e59588e31083e32c45590eb218c96adf3595c0f896dd171d22f645e8594adef45ecb7ac3c9083156be3b69282957f20d4430c21102fd0cae55f8ac3004d0a560c380e12b5e50c441988370fde21841958294ade757d41e4841910f646148cb8c11167a491467056f1a32e32ca9fbc401230a46049fb564387fe590ab77c3150d360c62b45c3f52d1636b2b76c40b06a15bae07f905a83a350840e856e9a9da3592431c3ff01ca1c7c29a84d910c556261689588ace332cc66483cd052e461cb3856c1ad820a5aac9c5352b255b9628f8fbeabcf0c5c34b95e6ada702bc8fb56a3810a3222b44d5d3078557f607083ff2da60ab4404808502054a561259294abe334e4a8d8c3eab4f2d5c583877b1e670384a1846df8dbe0f0a796c0af2b311be68c282cd880256320f9cf2d0205074637c95fd059a07cc799818507ca288c0e895f09e6757f40f983e5059a01d4ad380d51447186c38487ce83a30f5405d824b1e66288c0e85627924620e4ab055fd83e650ae3ef88ca83e707cc37ccbb100ea1be242ec85d296507ce0f9942b07e20f2cb46542b80ea0f2c67f962d0e3b209c43e829787ea10620f9c18500ea0b740f98d5119d232cc1ec80bb052e56020f9c71d07b60614166807503e6332479583d5049607441638f332d46332412583f710e13cce1ea882510a6064c799826a83a30f5418b831903a20474afe41f38e3a0f6c0c282cd07b207cc05d824b2b022094415885904d6074418b8a23858e0ffc43841f38e3a0f6c16681f305a2288c18c51ad870645fe042818294470f6408e91ad104a0cc68c0824f87fe50aa0f9c075165a1c741ed82cd19560dbc1fb80751446289c30783d9030a1decb4491ad0532047418c82c72c4e242c8d087bf0eba1d64a15891d123e1fbc437824f06621bd40f9917eac4f0fdc8c0886b2c4e21c2b44c3f72d122092b4bc0bb2c7f092c13555fdadb6064a799c11d2c7d219603380928e3b0f6c166807519fe325cb1683d701762094415918110b23ccc203940f19c20b4418b81d104d60e84a2387d719f61dccb4b42cd8eda219438e8af1059a2f3aaf8c07501aa32cc66080bd2bf9569e03a8ce9192e02ecaf88f7c8e3b1db438e554ba38636b214bc0e5052d1c76432875700ea5ba4ad396e501760f540c282dd052e56045ba8d51059b1f94acb429787fe092c412882b104e45cc42e8871101e216443e8297052a071c081827104d61c7438c8059042e1a0c01781dd107a211c0fd82cd2a962a643f456e99966332464b83cb07e21064b73d1a9234152ce1ff80e5296521963b68864a78f13949e356df880e463ab6cc6190a215a8e1688d3ca90b0e0c0c04865adb201d443286f8a52b0f5ca4292952af52196b6c83db030a5b7c12583d501760b0cb7296e716ea32241ff80850206203c405882b10ca21540c982c72d4609aab73c7572db95b9607296d8adc718a40ad81bcadc31b043c556df80ea33241ff875723425a2448556ddac325602b6dd61704d5590eb3888391246590ab6cc75700ea569ab56c82f2d595a7e05d969eab4f33fc5d896192c593cce03a95a69e57332405d8be49e433cac79082231e655b5e2fd85ed0af5569e60884012b4d5b560808eeaac2b34f4b0a8c292bdb57b441256d3a30a56bab68d61f1e16411410f905eab4f33fc608962d104a4614ad381b0ad9f04f40bf56cd8a6a0422b64c30b296d0426072810880eb01d4385807507c25b24b65c61b0f9d5b263b68074ad374e4401f969aad8f) (q (ReplayFast.packedGroup 6 0x5c1e1b9931f27d55c0e26c85350a5549ee0a5927a853f183c14f56efabfa21eab75d18510f658b61fa962cad9f1704b6756e99022106ab20d1852c815b8e21b843b23ce510ab65c0e32a155ade0918192ad5b1b94a5356a98c361f2a8f8d1f103255a9610282aead43162c0d756978d6e19cab34c3f10496559442e887aa9670da468250e188165b8a170c2e705c2438413542df879e0b7a431c24b10c5217e42f94b285c70b8c135564190f65592430c861105158d61ae9664a3bb477443e962d86ea105a9a1c0472685587e1f79564905b20b40c942df904a20ac4388859074a0b7c135417d810e05f293dc3fb24f557f68c286e8abf31004b1a55f78dca1452afac5452c01579eb5e85f9248d57764178917239156ae0e99696853f0a7c8e443338592247448f886710de1fdc179833302d61eaaa79c04102754e8632b877091df01449d0430b905221a417742ff8082005c09d429f922a45cc9f54207801e005c04941d58c1e0f64b56950883a3007c00880d080eb01d40e881d50f620f9417f82d1081223bc0c48623296e0f0c12b9573040e0c2c511420783a20ae403a81d507ca23bc31181d105fe102416887b103120f0c12b957323da52dcaf394bd040e57e481796a50e7e0a8414f92d5ad52417a103d4b705a2188caf394bd07ca10243d881890786095cab9812d25aa4754a8191ed055a0a84b598207053e40bc82282172bea3c2a103d6b305a20d44aee94f3004e081c35a80692c3e56ac5f8514f887a10dc2bc48ef83a20bfc20482d103aa0f943d8807511de57dcb168d9907861cb43a1829d1f163e0c2918f7094fb08647c3455181aa3e42156c3e5055a10aa17fd14f03aa52dc096950303a20bfc20683e50f62062c8ea82bb2c1257f415c8a7d072a1544af48f0b1f621d0cb7555fd83a2075415d914f2c1247b41f28075055a0ae4b52514f83a25c1cb8797072c1207541f280752cd2453a477d5f72bfa07523e1c77b2d6d0bfeb5097072c120754b2091ed03a201d4b87914e853f138c1f287b10f6e0a3417f94bd0f860a841e1902f20c2411414e829f0d063ec4831805f0db21aac0fc884911de1bc2b58c2ad20d15906b85970703aa0f943d881d100ea5904afb81890c4652dc1ca96a50e7e417cb5887390f9e0bfca5e82a12d5240bab52d50329061f3439d816524fa416c78580ff1f6157de03a95f703a95a86b3581d49f2b3e5479c80fb1fa154f6a9e831cacc74c8cb5080d294fb2a6cb04966514f958c61e48270abcf0f94af387ceabbb25941c189fca6a30c640268316a647005400580d2a4271e3488f51e78042004c0674f2b880206ba3c1c3e50eda5b2a38ec03f26a11ba620081b083ab5c1c0e882b90dd235445ba81d50e3a0e54ab496e88dd35c1c38e81d52e2201d41c394ed0dd20d6c3f294210f052a562a290968f075c5c8c0878308360fd443e8827288e58c23c1d323179e3c7c05d82951f211dfe22b813924251ba6b83871d00ea1ba4a7697028dd35c1c03a81d506b65bba2a8c40d2e290be630c85190bf216020eac1d10e3a5c2416896a305720754b838d5116ea01d46648c8905f20df4785939101263df40208f2b07c6598a28ec3f523cd0756a10971b03a25c24168871d2d465c1c03a81d52d4a0ae428e837d010a5c3228ec3d72bba2e3a0ead71b07ae1c74b8494ed2e0e074454a8a991a9a2f3c0c280bb2b02183c412882b2302203c42c96dd2bc219fc37482b92e324c8c63980df01ba5bfc08687d30fb214743c1877f074222c432a826b0aa207543f9571b8e3a5c24a76970700ea5c0ab86cf0b229e41a49c88093008a1ce43a18514ac135824b865719a6465a7c5e75715a58a03b403481b48e3b1c74b838d5116ea311403a8cc907920fccb38c3812c5f591c2094ffbace2010c18a471d80ea5c1cb88871d0fca3fec6008c3107ae0a5c43e8827284258ba7fdce412cea074420482d11ff60f8c1e1829d2c9f038c7e24ffb9c8259d403a838703a2102416884012e2a5c5cb529185230206c40d7956d027a1dcc1ac82a106063fec0b3816b1e3e428c04d8295098e593c7c85715ac9232ca38ed70703a25c4420482d100ea5084b8a8c01186258bc1eb871cae2b5c549fb971787ae209443d9581052e2f3ab8accb3079a0fcc20c93f710f55c4e0438f12ae235c24b8381d12e1f0ae41ca56a587ae2d8457895ddabba0a5ab04d6092d49453e06a914f1ef95c36b048d2aae135c24b85c2b903a15c26b8396412ced5c1e15d81d0ae0b1de47b755d18cca1aecae88026ae0732cc596956919895c062ef8598adff04342918102adfb095c06280acadf70fbc20956f981a606a23ddc2610f755bce40794eeaddf32ccb2a8caaad93084441a56c78bae1554b5ec44d24255a8e0ab946ca85f5274200942eace30c54b7781e8a5ab1ed496a56438aaa175cb0cc619089a15e2b0ac15702a2009ab07c3f92b1956ce3d995b284ab5864a8441d180ea074412a8385070e0b12918c619246157c678a8f0904323c1a8c9c00b01e509560e8807505ba09541f295f1042608c412282430472464c8f6960f0e861ce4b0a962dacd2453ab0acf7b1f0e3b7c7bc8f831f1200bc33e81dd093620fc4749524ac1f47b4afec3e500ea1f348a78f90a32701d412a83e503a2464c39c96c700ea0954afbc3e52cd203528c9c3e5055a) (ReplayFast.packedGroup 6 0x1e22c13c7b50f66072421b869d0ce560963ce8ed4b0471e8c73158218d461a9472c581f8f4e1e6c73c581d8f2a39dac0dce971d0e11f46c457df87be5f7a11bc06b046e025a117c06b008608bc04b58198c7e4f4ac0bc699231960561ee81a0a6d318649b48580b0270c1c94f52658d4a4992c08d5f1044a087c81657db87ea181cbed580f87e6482ac06c0e30a765d52c05c3692df5602631384070371601601886812639496e344925ab007600cc028f58b00f0c849675805a252124c8a45803b0063d9423e9136b00711e42438f50afcb5f94479563993f258e454b580193d227ac1ae89e4afff0c8442392ceaffb019c04a57fb847a4e92bfcc27f273d4e9613f93a4a4d71ac493557f7a05e411410b8f0aafeb09a478b57f3ac0e45c2bf8c3f5295e0a5abf7c6190a315fb6bae9468afd718442bc57e987ba5cfabf3c5f90bd615e2bf2c89108955f8e30c8578a4b7496c22551f3a3e6112a3e4c3df0f915f862e8863685bf101c16f57df8fc21f2a8c6c6110baa4632abfc3e103c255fabeec60f0c5e47ec8d055f7919e209c8c595092a3e02bcafb52d7ad7e4b5c0d7527b859249eab77d6ef08355f6e1e686332ab6233c46c918b0ffa59e43cc8416afb3105c27b8636afaf0f7c3ef87ccafab0d7420a57d383a640d2be8c45b0a515f3e35b846a8ed318dc27b962c8e030f1c1ba97008dc71c04371470f8e1e1da43e757cd8b8618cabe5c3d1032d5f263bc859aaf8f0ffcaad57c59e4a27bab3ec3e92cf906563068194ac8b0f74b2254f7807253daa82c3d12a0921b601c886ca7d3087c9f4548f879e523aa3bc3cf28ed4c960319324a1cf01bc873549f80ee527ab5cc189060e5ae479857c387f6336298fc3cb263d11b62368632af1710e40e5978aaf833d2c2468f62af7f174457b57bd87ae1ef2bddc3d503314d5e0e59356af731c14653531fa63e0662bdbc56d0631246648c9480aac30fccab057b5802a002c06757b38d8a19cabd8d323034d43d6112821721e95e4e7a597931ec55df6bbe8580af5f17e42f5857caebb5d744915559aab218d2bd6c3b507560c5abd5c3f524155ea631b97a789ee106abd2c01d001e034abd1c4ed1f055e8631187ceaf3f0fd4239579d8c0e18245ec559987c65662169c55905a5155e043818085ab0b542ab579b892a44aaac4c18b2b115e663858782af2f582c0d246f3ab521bcabcac3cb03315e46bc8913308fa451abc9c47b1ea95e46244849522450a5e1e68296af1f1a5c389578da5f647bca9b578b8d8a1bf2bc4c62323da028cab95787a30e5bd2bc2c3f52b155e0e8fd87bcaaef0f54abb563b87c658ec18c83170392582abc0c6210a215dfe0e481cb04915df6917831aaef702f45bb538b88b2004433942d385a64e2abbcc6070c1218145ef45578ece155a96ad2d5205d5dde09c8092aeeb4e7c2bd83130af15dce89f914d09123d6abb8d02f04d24182bb7c3b507560c72acdc3cb07920f345d150ef9f62416c07e8f7ca187430c8778f8301f63c42877c0fd01fe3b7a865c06d0086025a861cfb71ee20404772427384e606ba85ec0bf01762e02798c3012b353c9e588836916253c8679390bd1e6208641128f20a17b3c9c113821d1e413cc6791821f21793c9e7938f31042a08847904f31a1de085c79e4f27a196430c10d8f269e4b5dbc7928219044a3cc2792cf25043e4302bb7d0dd1ec6085c87c576d8ba2173458a576b9f0a422c0808f12aed30fc4ac543bb87760ebc18e5767817a2e62bb2c0e114715d8e30386051a955d862a08d56aebf0f8c0c495e5a3aa57941e1575d914e18d2badc1f121d55d663ab958b879a562cb3c5757a3165202baac3f32ea718d441881b0aea31aac956574f8ba21eb2ba6c5cf010e150424f55d5abaa106aad0c0152b41470e38291c32de95c061fa9474ad5b5c048f456a98eae5aa2a49d39f29264a7c28a55218bde5ab4a90574b8c3649043e557498b96051c55f9560ae8f1554abc556b8eae55aaba2c2c92e395d0e94f93f903415d0634d8770ae7f18740d35735ae2e5cd4339573d80de057ab7cc01d001e5be2b9dc61d0af5569e03395a701e1464e0069192ae73003400580f0ae6f010c0495735a4de008407756f3ade620aab13c0e52c4d57ce0e98c7285c3186c2bc42df8c5257ca0cdc18505be0b840cd55df87ce577ab64c17b2d9206caab7c61d07ce031cab7573384323d72b98c0e1121d5cbe31492b8ae5b5004a49929f24ce4fe417c572b83a6410ab94cf7d253e40bab93c3c705e5093612680b304e15c961e383c919454c360e1930d03ed5c8e1e38418ae434c8c12947518d821d42b8fc7730f5557be2f995eead2b491441a886f2d295c7612583cf0fdd5a563bd82c906c25a52b13c71f2e05169633185a4aad7047417946df8802589ca2342dba9064a4c1f587b10312101cb2291ed296e0e2416d82b7057a1b7a0f1c40903fe1004ab581e306a15c6e201838908550b9642a87ef05ca09b2388c3e90e215c661f9962eab6f56dcac651dd87a24772b8bc01f003203bab8ac6190c0214042c0540b87ee502aaf5c5cb2bd50c2e1e8812306164faab88d1c32c5952ceb8894b31a195c461ba83631a550bc616482f0a3a70fd48e9570f89620252b86c36105dd5c2e1e3962cae130f2c20c47c18dca1d5c3e0558fab1e58b2b2dc3cb2cb5))) (q (ReplayFast.packedGroup 6 0x8f41928e051b1211d4865432583921a4419252238f661b049114e7fa5ea39fc48353e58e563a829ecc05702da23529e7ce370f46384a997ce770f4239ba987c03121a54bbe3da87b308725eca96cc56f2f6d08f6115823ca5a716ac965c7b3261d08f611c823c9ccb4b2c72d8e071cc64b343ca8e64a59b1ecc95e52cb88721ed42fe83c10bea17b40e4879b1cca1d4434d87a11cc54b1e3d996e0a587381c6c752bd8d82169c3c452b78cf6125496c52af8f2a42ba956c4951d01497e3ca8ed49c0f1ecc3d88e069d3f200492a92c724d5381e184974086271ecc3c4878b0b0a0c8447b423d862608f47164de7a4be2d441b48b5a91ef4b0c93543258f6a1ecc21c96968627384c192823b11ee0c4c6bb8de71af538062718df7809209fc93e4de78476379c6be87a71b0a16a470087b31bed379e352823b042611ec97d867b08f601943ce8d910d4a23a4473888b108e49540fc81fb08c60a341908585257a36342928d6b00de4a046b4803726390c4e47b8e13064a084c3d987b103921e9c3ce87a31bce1a6cba083132dae3a7c7039267092a4b644448893108e201c95685ab0f1a1e24190869f0d825b1472c52ad9cca37bc02c817311a9499e3da85fd078217d42f68e8f1cfa10e43a84e9f8cf619dc74887391d11381e47b84890d46084c36788e911164b6470c4de78f663af476c8edb0b564cc43c48ed30d823a7428f87431d5d23de70988f71c0e3a7c6f387a71df71e8c75e4de78aee379c3d38e5a9bcf3bec244805b304e1a7c10987a70f3a379c75f802d011a4cbc4004efb82f205cc6f34e9f8ada0ecc1de856f2a7a0afc9334e079c26381c2b6823b0f46363a703c23b0f4e361247bc69d086e08ec70987b50bfa0f042fa85ed039223dc6be87511c031e746c848f791ee380474c87391d41380647b8e130d3a10dc3da85fd078217d42f681c90ea2378c39c98369bc71e7485748f79c260c9447b80771c0217d434e81c9086e17b43da85fd07821d443ce981f1d7d23de1098e13304e1a7c1928e5900b21e7474f86bb1d36381c47388eb108e20140fd93950642371c9658e95093a05e428d93d11bc6369413f80a311ed381ea92849d0f463a542b68e9c9c0316a4253921e9bf71e54c15856d1ced37de3608788864b08ec10987b307720ef41a7823d064a35e472a8e711bf201643528df71cf237ec7008e6925f623ac70388051cd62354360816f0f26169c7374e078d4a016447388eb108e495440292cf08c6052c46a4e01847635e411e8e711bf61a9402c82130f6a17f41e085f50bda072421b869d304e1d4435d8e6b1cea380447388eb108e495440292cf08c6230c0a58e6f0a3e4f4473693e51b3d380611d8d79047a39c46fd82130f661ec47038e771c020784ba04e078d4a19e43674e018bea072421b85ed0f6a17f41e0869d0ea239aca5e8ddf005a22542b68e6e9bf712542448e691cd61b04c134df784760c946bc8e5500b237e411e8e7104260ecc1de92af109a201415f8df7093a12547378e690ade5edc9334df78f2a39dca5e8ddf005a4f3a44dc4ed24ad0c9611e8213064a226c6fb8e5d1c020164193816d109a20146fd8e8700620234702c48f1d5237f63a18eca9bf708f43cc879f1d8e15b475b4df78f3a0c9244dc23d04761e746c44325847a0ef41dc834f0476084c3d9832511365b846c8489b88721ed42fe87b3078217d42f681c91bf639746fb8e6500ae05b43608751304e1e4c34d8e570b4e398c46a8e5b1136200a6fdc05910961b047648e0725de05b4426880511aa3a3c6fd849d1d7e15b4c1f48d5892a4f62425c05908721ed43d981c9304e19cc34d884b307e1e4c2d387b30bea17ec3c585b89097212c3d98e011d923a1c763816d0f2600c404685a710063adc44dc88b25a5212e3d9884b1d923a1c3c984930b4e3ada425c7b3093a125474792231d090c9611e83bd07720d3c11d82130f66226cc138325308a610cc0d98410f2660842c2884b0912125473e484b8476612c6be43259df61ecc192878b1b210c9642583251bf9212e3d9878b1c0d0c96192816d109623549778e9690971ecc425884d1036201495b808d0b0a00c43c98e8e9bfb1eccc18489b84763bec11e83bd07720d3c109869f113639746bb8df71cb239942448dfd100249549664dfd82da12249e8808d1b3a00b413f8ddd297a608a44dc23b1df608f4109889b0d763b246c88e071d3e1224977816d109a20146fdd3d1011a1e8c6db802d1db209fca5e8dee913708ec77d823d077a0ee41a786c711360c946b78e010f1a37f4244869f0bea17ec2c285b708c6225c44587a31c0a15b46fd867b25b1226e34f823d0476084c2fa85fb03f6212c426881b100a226c3c685850b6e613474b8dfd1afa4ab40b68de3256e12542b78e7cb09b08ec109846330961224700981b255a15bc6f4584b8476084c6c48d6f08f64ab46bd856f1ad961263bc8cdeb08f3a4423e8d92b08b364474f847d1d1d610e6bb8e5908fa395a53bc77914ed6106c208d851d2a11f47425841b08235ec2438e7cb08311e42498d7cb03b607473c983f8f463b62c0ec79d303960f6758983b8f3a39b2c1cc79d1cd160de73d879d1db960d62d4901ab06760cc240848d1cf960ce749847b1d0160c63c58e64b05f39ac0328e54b05b19243c8582b8f3a1e6c73758298cae) (q (ReplayFast.packedGroup 6 0x5b5c98e8e071112224c7369255100e37e46c0804309964acc9bf8dff11ae3ac26fcc05b306137ae08e85ed0bf616026d4c685023a17b42fd8da90d3616026f4d0d323de39e26d4c6850d9636a46f086810d0a00ec10d969708b61b2c11e8ea91d96139463b925709a2223402188f103d20974976872d1d893786342821b0d9637847558deb1b523aa26f0c685023a5b5c342811d04365a5c365823d0bda17ec2c08da91bc2175c2ea8c770a6631ea6f0c6cb047a37846f4877918f2176c2998c849bd31de463f4de18d361ed43d88de11bcb0a043894de19d864dc48574da98d464d62342c21b2d2e1b2c11e85ed0bf637849ef85791b521a1401b84e718ee27cc22285d7111231fc42387791bd2379435190d69bd31ed43d981c90d2237e26f2cec925961e34c038e5c8d0b36a411e8de127be086cb4b845b0d9637a43428de509ca31dc22184d1111623a473c8e051b5d39e635192fa9bcb08f46f293c9060e1a5c9fc827f1b61379611e93df1cf237a4a0382891bc9501e73987a31d8539e611e8ecf051236d2342c67b0d0a3b1a6f4c04d1bd21a44365823d0f6a1ecc0e48def89ca39e26d4c23d04365a5c36581c91bde3aa43488deb1d56501c276939d1b51501e3da87b31cf331dc4f98df98da219ca6f7c23d1bc24f7c10d8eaf0bf617b42bc96970d9637bc7558e791b5238146fc4e7989da31dc2ed954d1d661e8c2148e6c9c0b09fc0b24df984365a5c22d86cb047a1ec49ce827f0d22134463e8c770dde312a44dc037113537be11e93df1d5e1a5c9e48e6d1bd61e8c7544deb8e623aca6f4c23d0d224e7411e94991b6137966cf8db50f4636ba6f0c21b1bca37acb4b86cb047a17b42fd85812dae1a6c6f78de11bd137ae11e84e509ce37ac1448d969bdf31dc2eb8c7f26e21de46f74de18d46378486b8d969bc308f49ce421b843617049d2821b0b82320e2fd85ed0af119d63d087a71ced086e702821b0cea1ea63a187a31cf51e3e47c9626843719d4bd987410d9608f41dc83bd0f1e3a1c75b8e711d8e3b249ef8de9007637847618681263a222492a87a91906397410d926b1b121614c0d4c838d361ecc36587b503921b0c96598210ce6175c0b989508f531e3c3a08ec70f621a6cbd98de11d8608f49ef8e870bfa0ecc2f6939d1b5e14640d484ed19062e2c3d494072341378639b8eca8f1f1e3c33d86771d121cdc748478f9bf223a447388eb11162014b708e370cea5ecc365823d03921a6c9ef878f1cf23a3c7348de1305e131c6bd805b005a60c60b9808cb05f211c3da87b313de19cc36186bb1cae3a2c38f93ec9cf308f49ef86cb263a4adc01d983f1ad936ae11e85fd0bea17b42fd873b1b5537e6b7086a30cea1b2cc1886cf0f1f08f49ef86a30cea5ecc36598411cf239a46ef803b263a222492a982f0f1e4b2c6fc858500c6118ac17c6a308b61b2c11e83b9077a60bc72a8463043e16146bc981b8f1a606c1a75841844e08747069821847a4f7c34d86cb0f6a1ecc0e498211b2235b43c786c3259635bc33985d702d22542c18c6cb1cee1b3c113821d1b1e60847314675af663b7433a982aaa2f1ecc36195168ceb1d0c70385ed0bf616043a086cb047a1ecc9e4830727f219d432b869707261e241a18585307e60c47438d891d863974018926b112e222c13f925709da36bac1fc4c7013560c66c98e67043e0c4abdbd7b70d9d60ae3a18ec09b573ae49ce8daaaf675ecc70258238f022372bd9c7410e865ecac10c4c7045d606e02184c725655ede6c9821f1ccd5ece3b995351c0e60da9e4c04d27915d063ca96e1a74a3af2a9acecb0f2a3b6a193c21b064d4e9611e93df2dad36ae2768daaa57b38cc2928dbe8d9711d495e9535274a48bc36596e10e7a611ab70d6e1090611f474056e19b0211dc6bd46cba57a11d49d2922f0d9654d46be8e7d091e3a4cb62c73d1d414e96a9a823d274a4e7c13f953ca74b54d4b4b823d0bfa17b439d93a50a315a5e11e85fd0bda144c1448510aa7b08f42fe85ed2a7a4e7c28987330a3154f62fe85ed0e1a1d0428b55359c5a1b2c95e8e1f091235ca930d2611b0212247495511aa2248ba95ec475047a026a702c7411c5937f674b8e8708ee3aa2365c475047a37f486586ca9bfb38141928475257a3a1c9178dfd2a2308f42fe85ed2a665fe428b4dfda57a0c946fe52bd9c0a126c24e8dfb9d0a4af43ce87951bf6381c75787431db54af62fa8439039217b43da85fd07821a743a88eb11dbb1d0c76e4e858f663a149d392bd1d1d4e9e3ce87951cd2381c74646cb864a36243658e051af617d421c81c90bda1ed42fe83c10d3a1d446c883251b124e9ca9e8d80a74f54d47028d7b304e17d421c81c90bda1ed42fe83c10d3a1d446c892ef1aee11d434f83251b124e9c47688470d9a0014a885535839238146bd869d25de35dc0e198270d7a36342fa84390bda1ed42fe83c10ea2364434f847500a20c946c4953d1b0254d49d38d8b11e21b6445f87471b1e4f543ce8d78aa7b125c6c2856d0f2a363a9d3d8270d7a363491784e3047a4e7c12e953525da362a702ce05092a11d424693a71b0252f63a18d92a74f08f4865432f8d361a5c32b867b085e0c7c9d3805300ee01e40368d6f1aee36146c58d8f1ad61a943978d8d0db20a4c19792cd1b210cbe0e18747065e195442781fc9c0b) (ReplayFast.packedGroup 6 0x5a5c07f81011b9637dc6d7422f845e086c02a852f2d2e1b2c11e87b50cee090472b821f2a4a0cbc473828d108e11bc2748da3273a37dc32b8dc5272a224a237ce05064a086c03d80550a5e5a5c365823d18ee13542e08e84848301541178e0504361b2c987888b11d2549412082271cca3952120c6cb043608bc02a930f111623a4a9292fb0d42399c3968e60845f1bfc02a822f1d12139c6d8821b0a5e5a5c07f8df71b9908be02a852f2d2e08bc6d48e88845f381419280550a5e5a5c237821b006201ec702832500aa14bc11784d5249a222442386ff0482381410d86851cbe1a9402c81fb06421dec91190ae8d0b38140e492ef0d363792120ce05043601542979697044e36a47398e071bc908be70283250436015429796970d9608f463b8da91d86087c95d8e5e843708bc10d83251afa090412e8e7d0d22015429796970d9608f46d4939d1d32369434084e51136223447892ed0e523a6a117c21b045e387a2dec5231b8d08be02a852f2d2e08bc2de86851b52362a37fc0550a5e3782342c6850872015429796970f6607249d287a90f421e6c7678ed911ae1b0437f47a988721ed42fe83c10bea17b40e48eb91d7a1a5c3ca87511d7d1a16021823d0d0916f611780550a5e5a5c237cda91d8508be117846f0b7a38b2342c06d0d0916f671981c90f661ed421c86bd0ce61a6c0368043047a16f4342c4b5013116f62de872d1d8116f63d0872d1db511be11784390f6a1ecc0e48d891b1a1af4339869b0893363c3ca87a11b224b346c2422f80aa08f436c822f1b1235ec33b86a109ca11246b490d7256a222444688f10de2148c6b5846f1aee0a8c9db446f9af610bc0e1821d0fd235e43ac92c28893015429796971bee148c6b5422f845e195c237822f0d3612d4641422f845e010c11e81e904fe086c0e48d9f008608f40f4825d0bea10e40e485ed0f6a17f41e087510cee01b402a84e525da23cc44892b521a636dc01d879b2e82365c25a9304845f010c02a86d90d9608f4743868109ca08bc0f4939d04ba1a146d7422f80da195c34d934b1905015602a8d95043608bc74b821b2d8908be02a83251c5901566ca8055045e3a2c3958e90845f01546ca822f1c0a37fc6c6872b1b2508be02a8d95045e086c9f28e9a845f01546ca8dcf0d9608f41178e070e5e3b4c2248e612a4a23a4445980488934bd41a1925e865f087c02c9264845f01546ca832f0e5e12b436486cb047a0ee41de8e75044e08bc9128e7f069e380c7308c690652212a197c0551b2a1cbc75d87a71ce908be360982480ab36542de8e05045e1a846e786770d9608f43d8832f1ada222c3d480550b8212b4709822718fa1d0c6fd8031113654dc3778c4b04fe36ea02acdcf0cee086c36581c91b3a089c36788e711d6211c40280551d1a1a6c9779267064e395a02ac6770d9600c444d953700aa3af434d8daa80ab1b2c018953709c6089c0bc84492a26235402a8dc11b6a37dc6e94dc1847a072434d93df1bdd367611e8e691cde39dc22493df1bbd1ea66ca85bd0f5135b635086770d96072447486cf2a4a089c72a92ef0d3639dc3d092bb095a39ba197cdcf0cee1b2c6bc832f11d21b3c3d1879d0f4e363cc208d84865f35ec6e786770d9608f4445889b1ad24e743d3832e8b7b38141178dcf0cee1b2c11e8e5b11d2239c44588471c0e37e46ce8d7b1b1e226c2de8d691c0235b26cece071116373c33b86cb047a37049ca8e571cc6226c2de8d9d1bba380613f98129b83373c38a888b1c021a8433b86cb1b82087c02c81fb064239626e0ce571b82226c03992811b39380633b86cb077e0ee414682af25c6395c44d80311b3a3804a9b4e599116373c3658e59258e60147474e5b9c0e10e46e786cb0f6a17f41e085f50bda072472c8e5d0f423b743a892cd2a2e396ca92832f1d0939766c78ed92a4a545c7314e599c0e1b243a195349c0b086c70f422f843637fc11784c71d2a38143d38e6a9c0b086c04e87a11d3908be02187150d9608f41df85f5077208bcb1980971cb2371c1578069052606f40718c0a9bff08f46e14df9847a17d42fd86c525ea01e49eb8343243a483c25685b8865f3614256832e9bdf4bbc6ee4de59d9e1e5496690ae9b9f1cec3a18ed09b8712c48654d9fa74e499a6cac21b1d260c94754880704363a4c1928ea908721ed42fe83c10bea17b40e4869b0ea2381cc1e48d78f6a1ec4bc748079d5e1e543d08eb1259a3a92342d60d1135086e342821b1c491a166e787291b9e1cb44038dcf0d0a086cb4b87b51bd63b2c2908d951bee367410f821d1ad2235c6cf4d95847a0efc1dc8dc11b2a087413f8dc3253e5ae406a48079b9e1cb476587b51b9e37ac4038521256a2224445925511d237926f5c2a50d7e1c926f2c6cb0f66399c93585851bca4cc4c1b4de5900e19ec35186cb1bae235cbdb4de1ad2e36a26e7c21b2d2e147c6e78da91d99373e28f88070d0a1b2c34084e51b9e36340189257111249546f0873f1dad37866c68ec50d46089c10f95151cea39843bc95171da9373e28f85fd0bea17b42fd8de10a42373a6f0c23d00ce5cda6d4c7b50f621a5c6f248d78086237a449c7251d151a16342880784363a04748872d0a3e3a2a342c21b2d2e1b2c11e87b50f6607246f08da90d2237bc6d486911bc21a04342803b023a086c365823d1bd6))))) (q (q (q (ReplayFast.packedGroup 6 0x31f423d891914ba11d423e8f151af3006c009809498fb01fc48c8a5d08ea10e400d801320fe125404a8f0e94bb1cfc3a090969253122c23b907c923301fc46b873f1125235e21c843711ae41ac240907091af11dc246907e912710e421b907908ee42223f3c7e7087210dc449489b892a5ad2449c8931e8e11fc7a44893891611e47a947e78926224a2f7c2d107c2516a2b4c9190e0907562b58298838f233c31b41c5838a071c3f741499906388c71288d5212d01fe2f7807f0bb6363a03fc07f15620a7c4b2407f83aa183c31a814900fe17bc21b88cf104e462ca84951f015e1b94216c5450a2905262b48149119e209c8c5950909da547a0a4c1d50c1e18d203fc1d50c1e18d42b485ef0c1e10dc46788d1104e462c10896bf2a124684a8f803b0d961d5c372889b111217042eb91e912ae2af452e96bf023e5424057811d125210b4ac080b114361f9cabf807f029252144f9456b817a50122b4c1d5086e41b42b481d51b3a31f430794db2a1115a605788d70e6e02f405d85ef0a8a07546ce8c7d1af217bc3078437143618d4467889b098e15ac4ab8d9f0ad255d44f9957f14b9367e0428f0c9af335e408e96bf104e20bc46789170c6e46842e08757229d35e621b843d1af2245445386370b8215ea6bcc437087a35e48d04d9d9b3a235c21b863d0c86386470b91b498fb31f430787b70cba19bc21b8ab100ea47a43b889150afe45cc08e96be98fb07543db865d0cde31f455880750ebe1dc40c88025002610dc4b2812302763ff26cec43720d935b6332866f0f1131f621b8d6d20d907562f78d9d1b3e14ec0ea852f18f92356320863b236907560ea853b0bae176c46a891d159e199421c866f086e1e243bc923d0a3e449a6cec5ef1b3a14bc6cf853b18f9367e2ed81d498fb2b0c30c8c7c83ab363c0ea4d9787ea105a0eac52f086e14ec0c887b70cba009400d80130cde00840ea832b1b3a2ac406880bd00ea1d7c3b88f98956301d453344e989d241ca46ac3d9104e462cb4295089137209c8c5889a8bdf365c55885ef0c1e235446786350a5e07542998aa69b3b139c27296369b2f17bc6c7c437087a18446c7857b1b2b1d5c08e96249b1f10dc21e97ea8bdf0f640c88013086e00842e085ef154e034405e954f104e20bc46789172ac6547c5588d8f0c8a190431d8da11b27366c8da4d8f886e3e6c6dc84e51b0a3e826bcc7570b01320e3228e411b0917be6bc852f0bde36146418ab09b0b191431c863f1c8646d22f7c52f0bde361455886451c8136163078437087a18ccbee88cf0eae209cb5f811d0b0135e6307843718fa184c55895f70c6535b632288d6990710dc31b97dd119e1d5c413918b2d7e5424a8f811d015e1b9417c4c7d887610dca7c85130dca23ce057963691af10dc83c41d5887610dc21e86190af25b6428987570dca02bc0ea48d5a316209c21b889ba3425644b5f4893887210dc24c84872241212e93780f2867700fcae5433586760cd23dac67d0d9d1ea630b92730c4e192a3a8c3dd2ae11b2e340889a897712ec84c908b090241f235ec6bd200a163484346bd8b16162480746758af6513c2be44bfa1a240da25dc4bb211a121483d44bb892e11fc83f42418c22192211ec9d301d2291210dc6152fbd0156120821b09763a9402a9827047a23bc33a8e6d06123abc3d08797097d19d63cf87a7097f3ac435a8ea8897708f402a88ef0d3a12fc1848675097648bc47287432a7a1ea225dc055097e19d411e88ef06124f7cc1386cb097a12ec25286bd00aa12ec33a87430ea11af66ef8e711af239acc0f86c31caa146c10f86bc8f5339ec3a8c7a71d9519d6120982a897f090411e80550d3a17b42fd84bf279215f225fc24100aa1d4425d84bf265e39c225fc0550ea212ec1208675048212fa33ac7a30cea3af225fc4bf1d8d1d4612087410ea21ea411e809b04821b2ca5e8227162a05e477d47a98e8639ea3a8cec71ce212fe3d28eb684830904237c7431c85090611e8055273e54442ed824087830f648e0432589564d8210dc23d00aa12fc10d83252a663a62192c3250a5e0154a8884a708dd0c9625f821b00aa1a7421b823d0f6a17f41e085f50bda0724a998e991ce60c943a887a8897f086c02a9827047a54cc25f884b0a3e3b32425ce730d661aec3d4cde31d8512fe10d8055047a54cc2979511304e01449ea846f1d9e12fc761851f1d9a1aec95746bd90025ffc74f469b8a42147c6e8421b843614bc02a98272a221a6c26183250d6635f428f8d8c8d370154297951104361a6c2608d728d3708f402a939f058214bc37287b50bea17b435e8deb0d351af62978055047a4e7c16086e5304e1af435d87450dff17d42f6982c8d7b015423786bd304e1b1c39698371d951af602a852f2a22086c34e84370f6a17f41e085f50bda07243a884a709563614237981f1b11086e372852f00aa609c11e939f0bea17b403d821b2a220b0436884d30d7a1a6ec1687448d0b4f24983446f80aa1a74028823d0bda17eca93421b8436176c02a823d273e09061609674845f3b5c28f8ea0843714bca888055847a072402a852f043601ec7028325045e4edc362807925de1a6c48d82a32576483c26a85a708de090476985231ba50906120852324bd09063ca8dd4845f08bc120446f9b96148c76242419c0a0c9410d80550a5e) (ReplayFast.packedGroup 6 0x25ac03f892e9c2f18241e5980e9c0f0f34c074a5d886e297483c4e05887210dc70294cb08f612247a44e05887210dc890889b2281380e45288d29c0352dc2b890a29bff04dc2c04def89ee105a6f5d4e9145d379605f8f909bc71c44b7146438a5e180c3218a6695b718bc567d427119d2b0e15a95a495631c24a4147e7831218848da420d8cca10e400d8013086e1cd416182bb0126083426885dd0fce5f1254dc3850855299e3048605132d29261fe9730945317442e1895e93fb37948f649d78cba19bc4d1d4210ee1259631183eb29061f34442451987d250e2195c197104e21f46cb419b83360cac1f589650f9a14624b2c19b12ca1f7c54d49659562066c1958dcd078e0fd4b16870110f62b3c8c286292b1a275a28cd4830e161462195c0250036004c01089a31bde2a6c1e58ab112ca563c19549659562268c6f78a9b0796066c6f1843b086e510c05797110325244630f8642910b1c2cab9451987d6188c01095728337299c54d819b13fa2ac41b882dd15b6197400d80130cde259404980850ee20e5c3af8f408337066c558439f86ea1d7c1e6839e8337066c56d8a6715360f346f180250036004c010875f06ea01fc4d191790656182c1cfd1e91222245c1cf8884833728a45338a9b15b60ae452483f10496066c4d1923504962b6c5338a9b079a10ec21b887d11022154407957b158618846f580af0a321cec2894deb849610ec21b96310dca1444297810883370f3430795810176209c0cd887d2ac9299e6f58a670cba006c00982c1058628a40f689fd03a6259404980851e0d37ee30d8df98fbe37de38594a69bdf37bc56d82bb149237ac53383d11bc60b0c16097d713fa28a456195ab01761834a454def9bd6299c30782bb149247a4198890a9bd70b745584de580260084beb87df2852034a6f1c11d086e10f46f189a315620b7430e85810cba19bca5b87709bc725940918ab09bc310dc21e973a9bbb0fac0d44dcb87b6372a6eac437087a1db430d85809ba71de48ef956c9ba310dc21e8dcf8c3615ea6e6c7b10312188c8da4dcb85a20e1418c40d7932e26a4335865d002610dc01080d70e2625e4a4086ef122a44ec7d188a709ce18da6e2c2d1070a100c1a741c780fe2b24335865d002610dc01080d70e2628bc06087051f363e8c41384e5038d297621c908914ba11ec8554dc193222a9c0608a1692e324bc4ce814712e136ee78f821720a936e684f905d05d240da6dbc13d0ee616ea6dad6212fed368e29f8634846b08d43174ad5935251244bc4643887610dca5d44eb89d6152432187338e7e193a2c3c7a913ba2b543bc90952166148ca1844eb8fce13ac32787dd1b4513ae6da86430fce10e400d843700421ccc39e85470c962a9c312862709b22ab407889c5030e038c200958d1f723ed47d98fbd1066161c27588749b6b18546da4dab8c2a1ec421d843d031636aa321c6430fba36d421c84370a9213326dac7e71b45190e3f3864f0a8e152455386431f2202f405f899122ee285a3aac0e51ee1190e32785490a8e004c010875501a2185c32585f50c85368e3d48ab69b3f1af48044d8f87f25a523a7c4070e9d1f9e3f38d8f1b3e36d439f8da29b6b1d0c3f34d9f9b1e122c24884790fce10e439f874322811f9e6cf8d8f0fce10dc1238db508f2121489c4db5887210dc8948491229536c63138da98c2e192a6d1c439086e368c89284972241368e242847f2259363e3f384371b3e368c6d482471b1d36be30a86250c8d36a66cf87e7048e1d0c8b08da308f610dc6d48fdb0e5e149489a4dab8c4e18026d4c01b1b3e008415c80f29b4710e421b91231b3e1f9c1239147091a44fc3a191489b3f004c00d8475012e1f9a6c7cd8f225611ec8a64d8f890211dc89947e7886e10e46c787e71b3a1cf4c014d9daf22121c24e84932249363e3f38d9d0e7a368c21c84371b3e11e42428f4c8fcf1f9c6c74da5807a496a6d1c439086e5e4a170c437087a0b826d0c979017a286a6cfcf4709223d5a6cec439086e600a6c7c439086e363c7a58f5508ee3d6a6c7c439086e363c241848f2245363e21c8437225611f489f4c7da87e5ef2494c40d231d224e28f90b48f5318443d48c7d0c9e425c21c9089125201fc3208893087610f430086270bb62714290851f285d35e684a851f210d31f603f864111261ea44948c7c9adb184ca7c4c7d91aa1f8c21c84371af231f446a8641087210ec21e8991150a185c9ad83f50c022714312949d155a35b4491877910724284b5090869af3235432084391af241ec291907d0e7e56c483f89910f364d6ca1889c49b0b1b64b064d798c8210ec21e851f0292422c6bc89910c2e4d6c2928601138a1894a188589155935e621c843718fb1cfc26649298f5210e47218e1f1c4a1cb448cc51f1c651ea603f8641112615244c88547154e244c50b917708de190e32086171b0a006c21d843d0c8618043d486271f8a038c4e24893831226442a485f72535190621c84371232224c3208e291c3a11dc0a448938872387c23d847714ba38b2320c893123210ec21e8643125218ec3208600925310e44948a5d0975190e21d843d0c7a190c3004893923210e4844889308f2052485149199b3a10e421b8e1920f241ac70b847f11aa41ba03fc07f08ea10e421b891914ba31f48359071091235e47864c7d80fe)) (q (ReplayFast.packedGroup 6 0x42cc28f909492a317b42fa864c8f73147c84b42359f6e4244292907a841b100c4a841c7a0a642cc1498fc281af0b0406b40f9846a503a06bc0f90336035c29781c7041a5f5c53387b9125e25e44cb80bf0c6a234c40794ef058625d23dcc1c712bd083607c819b038e479c06b852f0f7225e44d486070c6a233c8c5820d29021b944f9899692a30e149e141c7838e18741ee80212b8922be042890e838f18741ee80d70a5e03e40cd865d0036004c33791f5034a5084057811d03da0b0c04981c713fa151439e8771229e17044f0863711a623444078211115e4a8c1ad917f29aa2542457c9e70ebe2802335cf29042e089487e46659b76410a0e3c61d23ea06240e391b50cd6006c01082bb04b619941ee8189080e18a4b2288af022f045c1e149ef9f0240cc134908093c31d0c85c49dd8c0e18d44e2c6f91199257e07c819b01ae14bc3dc91e70fbe378c3f38da11f211f9e05d8f908ccb1994335866f0cba5cd42c78439216a42242928fc48f73182403f94db1bd50836413918b138a37ac4d440d781ae08344af80f9033610ec21b97d7145e181c03f89790c425e0428986e513c2170431994f1119e282c8c591e90f72281c3ab82d1070a4a0a106c95f01ae10ec923895f13c2170407c819b01ae5f5c21d84370026008406797810dca071c3f3865d13ba50840f6820c93bb170431489dc93c310e400d8437099a133c36a939093bb14ec31b88cd119e46148c582cd13ba181c1eb87be93971004a6c49718b1e25c44e548938b1e10e44499088938b1efca8f83d712f1257e4f0895f01ae004c21b8021019e145407c819b0036004c2a08a5d1389278606b89e112bd1fd630387f50f7d278621d84372f020f7431080f90336006c0d292f90a6e271621c84371c0a1cc4732495f81f2066c06b97d7087610dc50b8ab70c0e0f5c03f89912f021b943df88d7922a22b645387938c0e1a3629d86348b0f174431940d781f2066c06b8e6701ae199432e87930dae1e4c12384370b0e22b489784392286035c7af847d0d1922b639a879381ae19ac32e80250036004c01087930e260b0c15d89fd2932034c04b9357206a38144f78dc112bd1e4e2c380d7087210dc8a1912f22aa11ec346caa7142e004c01080d31f3d161e2c786e50d1a161c3ef87448b0f1a3406b801b0026161c16180971c091a3606b86650cba0b0c36b40d78576035c3ef868d0042006c079858f087245148ad85251fc5035e3c988ad01f2066c21c8437099e13442e0873f01ad22b607c819b0d1a197421c801b002610dc4fe8793099e13442e086d503d240d44f082bb0e7e48e47b0821721ed1e4e009801b0586024a346c0f90a76066a320d2bd1c3d10161ff871f01ca22b20e3c405038d161e5538a170dde2ada0e3c439038e161c3a18ea08b0f071c2c387431bad161e292858f1c65071e2c78439038e3ab474987a9080b19ac32e86650cde008420241c78cd61974332866f0042071c202c2bb1095071e2c7869b0c8103e63f1861109d62af431285f7150a161c10d83df1b561ec4332865d004a006c00980f9038e0e141c4815f03d6083c2ed868d0132235c4f78951138a2ab4c0881472015071e332866f0f12071c85d40f9957a18942c383df1b561994337842b080a100c3c981c70036008407c858f0872421c85985251f852af63268a85990613aa52ec2c3012d272e2c7843920f63ed44cec523210525c629096e48f5314946e446418b1e10e474d85bd1d25161e2758c830b1e1994337864d0c4a189c3c485868c7f4784a40458f8c7e163c3d4819a8c7f163c0cd84eb0c8218fc2ed8ab692af189c395c40b037118fe2c7819b0c7e1f7439394828c83163c320819a8c7f18fc2c7819b0a8e1c9c6b6463f94ba163c0cd84eb0872009400d863f12e2265c3078ac91b5617542ed815f1396255c55e8aa7028e1caa4b8c63f0b1e066c2758439004a006c305860d135236ac2ea85db02be25c44ce89910e571174802463f8b1e066c275801300421cac545898d01a202f431f853d0bb62a1250dc99700fe2b224afcf9304323e72395ca1b0b1e066c56a83cb09d61c5439589570a7a553c4a888250bb2460491e895e8e572b546c9807f0e55397e05e8d9387ea0e0498f4ad58a6a265a50dc58f03360524275472b8b1e066c3958997159202eca248a1a8e57163c0cd80bd017e2b5231fc4eb1f0618fc31c8d991b25163e52e872b0b1e18147348a8a8b1f1cac52e87150a765e7c23986351cd62a2c72f88cd0b1e438447c80db2e0539aebcf8473080226fa734c53b0e561c541fa87d91246229cbf089570c0a5e7a733c53f0a822a9a732d131228a11f47b04e5f87ea0fec538458f8e2a2334467918111f21f643e983a307ea2a2c54984d90b1e149a52ec66b0cca0aec392472b887610dc395872f0e4e5e02395ca5d12221cac6f14a5d8a761c5421d843714ba397c30484730c6a0e644678827033202bc731c6190a25397e52e853b0e2a10ec21b89a90c0e11cc31a8399119e462c3df86e52db1297629d872b0a8a397c52e89909cbf01fc52e8ab689cf139c2728f8893e710ec21b97ee93c327844f99437140139769498571296d29de83697a3211d071e3bd8a7681af071c06b4e5ba9b61c1272cd1c50361395e30e914e9c5355848c38da691af235c21c843720da41ec23d908c9c3b) (q (ReplayFast.packedGroup 6 0x1603082eb0b7a1b240008e4300aa00141248237057b0b0c3c84237846e19147128e0d1c261e7471e933f1c3e147c18986bb1c65001615e80010b7a018411b85f507720ef47068e13231e17ec5f68923080220e40d7813d000917ee00085bd00c208dc15e85f507723834709918f112655b45f642bd800216f403082370d92015415e824905d635cc7098b150f4605cc71b85711bb10af6033807b01b600042de8061046e01541d985ed0f620ef497c8315057a382c70981a51bb20b9c68b8bb71a0e183c3d19784857b01541de83b3062a17b43d88e0b1c2606946ec82e71a2e318c5db82bd2d3e3272030c64100020ee41de85fb00021bfc36d8e430b7a0bac3d480610fa24b4cc0e47d180aa0ef41d983151bea2d146b981671bb11ea602a83bd07660c5495d86c90f661ec43a187710ada1a4c95180551c3e382c6b98e191c4a38c40178de88dff00042de82eb0ae24f3a36dc6411c8600042de92bb0db61d0c93046db87720ef42fdc06b046637cc2fd4641a5760a9415186408bf7436c1a982088893015470543bf8cee1a6a196c67d0d3508de02a832d046e391a196c0550446087472242eb8b7a000471587a71c2508de11182191ca907de39f8e2c80c301540308e471ca20bac6ed40619bda0ba41768dde800b0d3c9df40019c861d0c72180550b7a000433e8677065900060008e43046e11242de8061000a3834190805503ee0efc47488e7107e495421486db0bf6394a36dc055258e1e342c2926b1c9617ee017922d03b90efe35286ce83ef08dc2de800100c21dec002406180aa087c1128e44800b00042de84491c8608dc396805500c2393c73086a500b20012030c0010b7a112472180550d4207dc02c81fb00c2211c4739525065b1ce472641f7846e3832030c6a1000b07ec42388e70f69000600983bf0b7a112472182370e5a0d6c02a8d811aee36346ba8d670852070c352867d04321ed428f88e911ce35f4445883f108e1a6c6b580730bf602bc05186ff000a000403081dd010235bc1e793091b220cb40fb82910db60a3493f815b0e7211c46c58667278e439c0258d7a8db734943e88719082a237443d874b10e10cb61e7800503860cb416498230db61b649f146ff80aa35d410c86a50f6a23a441f85fb00e619f498b92648bf701546ba8d6903b61ce46c543bf8b7a112472182370e5a01541df85f5077217ec15782431c1a382c8c7821912211a6e149805f24c917ee02a83b30bea0ee4033934f0852090c6fa81b91c1a382c03093370cfa086414692648b7b24bc7164449925e38b4721844908521bfa224d2c9089215b42de849b091a35ea2ded2ad1b01112693084490936201a11bce430e5a24bc95d82371d523b1428f8e96846f24bc95d8231046e01542de90351d263ab42fd82251b02238c3d445fb8e3e149462b82a31b9116f649792bb046208dc2de85fb12824a4434d49418a3e36340808db28bf701542fe85f50bda17ec6be8e491d36089438f852318ae0a8c6e345bd91c61a6c2de8e9a91c701ac9aa88e2846f08dc95d8935b06637f211bd2bb126a011411b4935a4c23aa46c484831d2d24be39f8e429223315c21c8bec91ab0104927489387720ef43b9835124a506661f983cb0c12581c0cc47698aaa17542bc4699835215ec2be804b0d32140422c466fa46a461c921465d83a609ba321d0031e16059c7f5458f9e6e3cf42408f3889d713ac5898375161d13ae1bd838118c110f600792b08877352468d87011abd10e61279183248501fe1e3807e886f0f1c3b442e18b9a066e2a086368293164c83e40d783821a2401e870680ff14dc3b440258c660086466918128d5006e31988d90ffa5c22009c0250336004c0c484eb0b1e23544494013804a066c2758149004a066c00d80210a5e01fc0098dab01e225c2009c52f002610ec21b80210a6a286c9048d6d0e1a033a03fc025033614e44c8807f0a6a2adc55394492dc5009601280d705c2174449742e181ae170472b80d70b820b8409b8de085c3035c32e866f14521dc44ba8dcd0c52174417080d70b8210e44a08935078e369c4cb887a85c3281c06bc64301ae00944c682e112ea10f4170897501ae190c4a6836f14e20b441ad8025131a2444ad78aa29223035c3218025131a1edc4eb42e181ae190c012898d05c2275c06b8643004a26341708aa30c0e18cc467918b23d2294c21ec437087a18746ff42e181ae190c17086330c6e1814297891115150b8601280d70c8626346e683eb0c46233446788d1230a460445187f705c22a4c3bc959f0f5628f43ab82b514461f3c5088a8b0dca02fca714643804a25ac49783812fb626a4bd386330c8618da505c3f329b12786ac388d892d75f6c4f0896b0702282a4f0c9e112ea282ebd389bf8a7618da170c0d70c520b344df40258c12035c0c880252ac6233c41394cd05c2282c4a689f322e225d408e8dd49417035ca8289fd14225e6452942e18322035c012807f1c3a27f455140258b8200942e88e1c804b00940098dd105c21db409d4a0781ae17444a64a018ba227f61c089f38c1218cc27b891893cf4e5c46749e1826e37524bcc3c712f1265e8c2918122de36dca34497986e6105a48cc3cb1b2d163e275858f0872052448c8e1e912713ac449814892eb25d406b838106f6294a4bac0d7129a0dd44a0495fa10e) (ReplayFast.packedGroup 6 0x6ac070971712720efc49c8dbd1b7e0044011840323aa0f741ed8977027628140918fa48e27147c7da444782e23c4a1dfc38114190cb61ad83f9015e072c0e681cf039202fc05d83bf06a20d3c196871314b236ec1348e0b088d36ee05781cd039e38c4223c3c32bea111a52cc1c9015e004400c8095261227bc52c82691e2e040484787411b7529660e48f07020240d43a0977f14b240e26ddd77f214a296624489ec8e2738241348e2e888f264c4a983e307ba29641b98a86865b0fe41968dbb002200640498095017602fc057866d0cce197c33881c9003e1b5415c87270e72370c389844710963eb2389c019003e03cc7dd444788ea19f46e388e91116111c3894dc78d9e1a8485a4dc38e1247b44c947138cda197c3898019003e11340798fb29b7736ec08087391e3d36ee39d8739212d0cb605780110032072406d80fd01f636ec3728dc3012a024c196873b2069370e39d90c29b77004400c81c91b76024cbfa8f069b77004400c81c91b7609a47839035012a091c26392489b77004400c8f17211e025412384c7214a1e9c84d4d8b81c625b21dfc0bf07f20eac6dd80fd01f637040e58011003207246c5902d1e0e40d412380950e761cbc81c847520760efc81e4d8b84d2362a6e0c0af1b0255444f84d8b8396004400c81c9065a02546c58248865b072c23a86d5065a413c852908f0cfa1a6c39790ac865b1cec3939049211a0cb48484dbb88161024b8b84030396004400c81c91f5a3ebc1348fbd058a36ec39d87272efe3eec7db8fbf012a54a428f8fb309563ed26ddc4092e2e1cd47de4d9187e65e1c0d74d8b8e6a3c5a1fccd8b07f1363620184c987ba47521fcc4c907f2362610981cb002200640e48d9087f302fc10980110032024c6c48dab0806108c1fc80851ae635c48ea43f9815e0fe48fb89528993084c00880191b1a13240498939010a35cc6b88db71b1236aa6dbc4031b67108c8ea4dab84260e5a6d0c3c72c5d364604997f69b1b53b410986670396004400c81c9012624e404295f10e821ca49078f111e32147c7874d8b8426072c00880190392024cb1044c9842602bc0e580110032072400f92d52fee025c26480f121dd36266c58213002200640498d891e3d362e057808507f224e41f181a7017e18844a94d898396072439f95f09b03277c05d89729afb007c00c8011039a1f4406781cb03923df47bc8f7b1b320e1c8ea809307ca3b7c10b89ff13be57044b943f9925602ec49c434b802a002c0684117880e189ca91980927e2062c3d883df232a1f84215834b022d05360a683630efa0fe48d14d7baa3a06ba6bbc611089a48242ed85f90af535d630680bd263d35be1f996c08dc710348e3425984b21b8a6b6d58d0a76597a6b5c6050a7e603a6b4c1470b8a09ca6b3c8d90ffa5bd2486c40d140d0cc6198890c99070f1cb8c41b3827a06ca587c0951e1520c616688310d192b56409810a959317143194abd83ca5f4a545c3dd0c2e4fcc54581a4956f463ca9186da955b156c0a985b8954f13dc3194aa387ea0e04549d44722f62462545d80913524fc2542c3cd28a61062538c3eb0c4604d4a68432b87960caa533c11d104e5afa52ec57d2a3215e2529c1831046105a51ec4012d0128be07196ee94530f1cb7582cc9437189c4434a178e3e11ca198c33110f528468c2916e940f189c8e380130371275e1ad8918857b19ec15e90309353028c0238012932f463c1d581a6932356fca66498d8c2a189c1f581a527e6540c8e381b90146004a4bac12306e656fc0c9497180e6487a4b5d0951f8603fc78e494d921624548c2917303620286b5f80a12a1106b607184d90a6a06b24a0c62526a51afe35f82a5066a082a49ac67b0d4213b49d8492f8dba029c2704013802646423a8c0130ea10b7e00982de9223004c9c548e380265e5a449c0132c75201e00995e48fa3004cbaf47a980265d2a3c8c0132c151c8600996148dff004caf446fd8026436236dc0132ae11abe00995388d0b004c390415980260562339c01329e9190600995008bff004c37e45fb802648522dec01324810ef60098672804f004c01342218d4a0164110802f077a07ec2de836f011916f633e939910050ef602c867d044200bc424884d107e20140ee837b01190a16142927c8627487433084e086131a943da4099a45e137c27c850111de02642de8099245e13e428083bd245e137c27c850111de60d416983132465026618492db01323c3c91785011f0213e4080907a8613026491784df09f214044778309026248cc1de922f09f21404189c07321850c2604c85f3245e13e412085010bfe17e44778055260e0c241de92dd2da25dacbb68c7b0ba62c6a04cd22f0bf2014434e85fb01320c4c036907d0f4e41fa2fdd22f00a2025c48484f920f6019c7da85230d5e420a2ded32d05a648cc036806720f63e0407e8fb4877b41ec7c081011e1d0c4e0369059013a1a12175d2c920b50af60369348845708ac96e40618476370a002c0051e1e11e478640058926121c83540019c8600042de82eb00c200143a182bd306a0af41dc83bd069e488c189856d0bf63ac42468e8e8bf717ec246983a8bf715b4c1c4313857a0ee41de834f2446607215ec3bd24c21b2449a856d008a0ee4927834f303a0c4c15e809a86274aac3c642378c0e556c31983992f05)))) (q (q (ReplayFast.packedGroup 6 0xd6c12284bb142629545408aa9079e5c02426c011003e033c42680d292ff199c00c921d0b7524dea5b857110992386008801f019e52dc069844d109a15c412285450032238426a412b8022007c190803503b20e1c13280cf01a61d5c095884d87d6288a421c189023a06740c1821123aa21fc1f68412896f2a9c20d412b83b20e1c26487570022007c19080350712099406780d30c4206240c8835b042607342f684b7149e29a420d887f11060844453812b023a0674b498a55089a210c49b85db0bae298c4268a5e926f38ac1229289239a4282421c5c10b9615e42aa8a5e82571d5c0088019039224dc52a80870ba6155c04a8f071dee00e4a7b810f1086205c0954937889a53ec2bf8a5f0bb6298c426c6072f9912de1c384c90eae06241c4835b0426072419083cf0ebe2a7c25b82450f8a21348ea819d126e4a847f3903902ce1e547ff8345208124de27181cb03ae0bb477b8fe91fea016404386a5156607ec22688492a7e3fb2426cd731c5a021c3d09701156638ac2eb8ad08f8b102c20489d91ade292a25bc01911c1099625b91ed04c917b6502875f1455099632f86710ee23e3426485ed04ca020c1218ede8bdb072c7bd81c91ef2084c1768f75048a090c7c38edf0d4a1e8402c808703f63e14424856f2a8e3dfa264c93d0ebe259a25bc1cb1ef607247bc82130022008c09d8f75007209941768f8d048a090c7c38edf0d4a01640fd8849109a222c40292b70a363dfc2b68f8484cb072c7bd81c91ef2084c12282431f0e3b7c33e86a500b2467a0fbca051272048c4bb41d9806a072c00880190392007c0ec89df03ee033c7bc8f7b042e024c76f41f7806a07640fb89df0022073400c801f04ca0b142048939012602146d58d730fa107de4ef83f91b12277c0e58019039212da0ecc035039a073c2f681f71b3636640ec89eb08060f0c1ef83db0991076601a81d903ee3df46cc8d9b0bda199c32f8671039e104416284090dfa24dc4b987c507ca27fcac0882710fa0a5a49bcd9b0022073400c801f0fa21f120fbc5ed03b2199c32f81cb0022073400c8671039e072400f80cf031207dc709902f04420b1420486fd06a21f440ce83eb13ca3fac176928d20c908860c48d8c83ef17b40ec8011003e033c0fb89eb058a073c0e5840906a2062411083e30f8b0dd44f242218ee610248ea87b12fe227fa0fbc189039600440e781c908060f74215834f23aa4e6c7058e0d000235cc23a822103ed17b60ec803507f2072c00c81c91b1212de9c8962087f3072c0e48f791ef608547be41d9806a072c00881c907f23de47bd81d90432085c7c38edf096e1d043948f811f06147c7c541d9806a0fe46cc8d9b03b20d6c333865f0ce2073c4f184090dfa17b41ef89eb23da25cc7c889910fba18244fc45ed83b2278c204803507f2366c1ad85ed070a35f44f545ed806a0fe4264c9e513fe197c33887710ebe3e321fcc011003e033c13283f907c60e5a1fcc011003e033c13281890cce197c0e580190ce2073c0e483f9058a102437e8e0b1c1a085c4708d7287f309940c481d9006a199c32f81cb039a19c40e781c913d6278c20486fd0f62382c70689ff052e390c00088810e721cb439f8475101e38c41578e2d0d06036c197810284cb062432f81cb0022073400c8671039e072413241d9806a197c0e58011039a006433881cf0392007c14681d9019e062497f826588060f741c283c301261ec47058e0d1ae61dc410b8e3713ca1d7c4ff41d99b3636646db82c4806b0fe401a80bf03b209946c08dc107ba0b12196c019003e03ca132c1d9006a02ec05f832d015e1f140d5971704ca0eac26480e10bda3ec2264ca3f2aa225ea132c1d90f8a06acb8b8035065a02bc008801909923ec487780fb01c23c2c1328094899307643e285ed0069099613280bb017e28fc4bd8543099117b60d59717015e072412190c30e761d0c4f7830884cb07241e282651c1638248ea44c9831202bc8f68dbb157217b426447c583b200d405d80bf065a0fe40578019003e1f140798937031653b4ad291c70bce17d48ea83c51b7625ec4bf8dc781ca3ec26ddc0af23da47d455ccab9232e28e255cc019003e03cc0e581cf07ea104c43d91810fae1dcc1a887e51f8a090c4f7c0fb1e3d24de8cb89b08f8b0eac205896d2aa2271a0ecc409006a0fe40e581cd0032072400f81d901e20abc39382b90612038c4d541d9806a02fc1fc80af0cce00640e494ed241e076415c873b13e227d44f7854508ba27b20ecc3f9006a02fc00c866729da483c3e281d9057224da4a9c953157255a45434937881200d405f832d07f202bc0e581cf1b0227c44fa89eb13fe4dbc14b811d2fe221fc3b9821106b204f449b817b02fe04042c4907a92ff36044cc8389070e2624380897e8f8b02bc8f682b91b010efe0a38fa686133eb41348fbc83b30adc6c083dd1b8100d619683f913be00d41c38389140a28341e381d92e3226ba0ecd4ed0e02287a01ac32d077e280c01a840b135e5c5c0708fb0806b072c1969045039240bc7088e1307f2277c32f81cf06420d441a791d5006a20f441f884711d24b3c82c930908ea1b54184905e806b00d40ed81d924a2418416e86870f8a41921dfc3f90572277a196c3f9065a277c15c832d06b6072c0e783bf135e53b452cc40b26660d421dfc32d1406) (q (ReplayFast.packedGroup 6 0x254c32f8011004619c43b883f51256254c1e5835b082e21ec4fa86250aaa55e418289d893eb24ac4a98d7d13ea1dcc3438d8982b65cba4fac35b060b27d41818305231924de3ab89369afb0d6c49583f5295e24623b8c77102764632533c60f07961064533958a943302ec05e8a18947f28fc07089c68947021c2514d77839e07249804ab9acb22b12533c75710fa299c18d4a93862e365418a49f587ea27d250fc41710f64604a0a89451c5226da4fac3cb039e072430789a32bb20caa4d2c18510f621f4438882704be5eea4a9c92b134a19c433387890396254c1ad857306a9254e1fa895315262b424a9c3f50ce2199c3c483cb0822197c0e58011039e07243078ab913460cac98f87570ebe04740578a5f06360c741c383ab07c227d41ac8a1f2aee254c6bb92b30dae0af255cc3cb2e01269649583f51572246443d918113492ae61b48a7f14e62a9e3bc97f0934b511ca078a729333184c93a492b934a0f344958381154e5c044cc4aa787ea2a9c4d2892b07020f3431285d50aaa105c43d91812af225b455c815b28065cba55cc9a512560f341fa8381082e21ec8c0940f13050c460088023089a5af4bf3831102752a9e4d2892b109a267a52cd1fb2f9929562ec864e9427181cb3c49efae8e21ea4d1d6e7082d26462e894f092ff172c3be87aa92ef462ca56495b87e60fbc4db493d8ba2181c31949398ebe59e249bc11d2319241605d819291c31eac482841a9127256c2e98aa8909b1744bed484b8c463772422c417120a1eb201ac035149a29b41b989448fdf181cbde47d18aba4b7a3e2c5452b391a1e3bd8a7e8c57101c1ef91d48bdb1cec32745ab90f61894ba345738396006401181cf02be5bb40b145658766069225fc6270032007c9b181b9081a03ca25dc3e701a50cb6309943a857b6044af8904d042e40e2132c1cb0392410c82a82190e8242aa110c6670032152490e41f5a35225e20f9c977017e264a0e8c011003e033c38881d083b35904ac6412b8fde4f7202fc3d12e0d00d601a836106ba252201ac93d06ce293a002c0110032007c01a81d90256017c3ab800503e6224c0678f7d048e1e8c7c341f3825607d411081cf03960d4401a800500f607cca76933283e726cc07181f30dd108860fa800500f6017c3ab812b006a072420584092f5a26cc25d8a3303e6490a0fac05f0eae04ac01a80110392007c1108265019e034c31081f50bae1134a1241f58256008c00c81f5057a057a193c1890f620fac8ea42bd839e072c52c41f58256017c0e481cb039e0d3c942840b03e909967bc82e91ef9092607280e313610886470800483eb5c5c0fa80e3039204ac02f81cb039e4a14b8b81f501ca26c20facfb105d23eb2002c05f0eae04ac0ec81cb039e0724002834f250a0d5420597ad0ee65c5c42681f5080617b43af83cf0f8a2a7a0fac9b3097650c2002c1c903b2072c095824900be084c01a8019064200147bc8f7b1efa3b7c34382e9005e077441e8845108e201496783271f023e3c2b993091f0a11d4a89400583b204ac02f81c9039609243ab80110032007c06780d31126188436a81c9039609243ab81cf0e820ae439a873f0f8e00141a8840b2e2e25ac3cc9068800b07d433686670cbe19c400f930910964224984865f000a0884add8a3284431d5c0e48db90ebe16ac22e8ad083eb29543af8ab2800b0014243847f11ca3c4202fc12b03b200d4190822104ca102c20497170756084c008801f065a15c42bb893708ea1f44123862b247e017c7c380d30a8a07d4266405f88ea18ac02f82bd099a1cbc2b284be8c57072c31541f58aee072491f805f057a40e48389547109203940fa42bd8cce072435281fb108e239c36787b505791f460e581c90fa124de32f81cb002219c40e4801f11c2092442687410ee2430ca1080ce91c3004400c8094909b072c00881c9003e09243a087350e7e430ca4180ce8fa31b54124462ba08a412c3d3904c8acb19f434d90630f4e427225fc1c9097d0cb6b8b865f002219c40e781c9003e0c543b894b7019e3de47be8f711eea0b9c25d4265844204ac0ec8213006a072c00881cf0392007c1908351069e09940678f791ef63df419685710ada3dd47bf8f770d124eb441e8845108e2244967931d1f0211d4984432d806a004400f822104ca033c6cc81cd1b3604ac0e781cb069e0f0c7be81c91ef23e141968f7505ce05dc49e892b12721db4b6e8966865b0c440894265839604ac0e783510cbe19c413287b1134509960c4865f0022073400c81cf003e1f441e183eb2519088600f80110256006401a8f8d019e224c71b822120ca099419684092e2e3f0425d83752eca26ea25dc9b301c228ca196c265003e004400c88931c6e08840e4903f20ca38d40e581cd039e0d3c1e1813d033a3fdc1738a05149e36444d94265803e004400c88931c6e08840e4903f20ca38d40e681cf08160f0c0ce8ff705ce293c1c0893c8257076410980350cbe072c0088671003e0c841c3826501a604ac25d877120a2091412190a71e361a9402c81fb1092222c19685651f810cb615c832c8acb03fc84982450a12429c95b90748977004400f8321006a07641c3838904ca033c0698621031207343d894b707d64754944840b067a238449b897f109a159438492030976207c300863d0c5512ee00c866708e2) (ReplayFast.packedGroup 6 0x414c9b290b31b1a3f0c6c884b10a4642526c8c6c91b1a3f0c9b290b30a4a421a6c6d34d0d8a1d0c2664d8b8e8642ea6c0c2431afb1e9c8334d6793523fe2562c17502de3fe44d4900e9573182c26c85e4955b0facbd045058a0a13e42ae8600801f003c0058162829f043c1948169029d2a1e1e5887b10fa4614413916f02d6065a53fcd670c6d1f1630c87c4845701541154a7d844e4f62534c67725d9297e1b0927a947f1844a3c498d80824e6a4a0c5d512811da63148aac864f0c9c4c6470f8c221da230fc61f0e1d24be281892e85cb0f3c172433386c60cca504c03f2d85280ea9191ba847f1ec411f46c38d8657424fac5c729cd27c6ad0966291c70f8c47149e586de504a4e9c36f2bd5271e1eb957a93670154ad149a5817e59723edc3ff0fb508b602a822c933f0154798499386ea36824bdc5cd086d25ce1f98967adea1be637c887a928b50cc493d4611199221620087198ba25362315cdef0c65042605e963681a314848414035821247b4057832701a200d43158a970e32102c20489bb147200148bc8927150d1c66068862b02120c9c4428a4f0e3224744198945081a093c51c494587da56344dd4885a842042238cc8670e321d5c31580d114da0b2408494b7023a22148bc8a0d079e0d8c179488585ba03445368035152e04241f586230396007c54395c50a7e0ad438582bf1472520c3a189eb071e0d8cbad471982120fac311801f0f9e288c442462b821252dc08e832707da034401a862b00ea298c1e3841910fa219ca6187570ca629e4205840913a62912329c35d05925c9a315c109064e0fb48f680af1ada18ac29d86528de7472c829465382120fac31187b70396072400f86532b8a0974a14870b0f9e49e439f872d0e860afc83695cf212240d484786812a76278c38c86f28ca704248bc80052cce28d48cb8a088c57042419383ed056a103420489af136e5944b7a428b919e1a3211ec53b07de482a0f9c3cb07e6385c20c80fd2bf5074630483cb2f55042606880350f6200440e681cf003e042415a80cf03a20a2c0f98d99057208f41f283c307da1034315853f138e264c0cc8a868c5707247bc81cb1ef63e0c4b3874114f90c2629d97aa85170a2c08482b50572360408482b5000a0a2c4c1803501a207441b6966513650a2e008801f02120ad406787090c3e00d406881d10f6207340e78d99057208f41f2920307861d0c1f682a7081a26cc7c189451ee108f60e48011003e033c7bc8005047a0e3c1fc423d93d625cc4ef89e913ca60041e5860907de0b244d2961e83a3004400f80cf0392267c03a8a63144a02ec7bc82b903a627e2084c0d1006a1ec40e58011039a073c00f823d03160a2c05780cf03a218ac1f483c30e7e1d0c2058109148a01d453c89f92c720e3cb0d41098396072408489e30a76573a145c0d1006a0a2c00283090ca6039451c897b146a0fbc4f847258c1245d2329c0e514890c261458019003e0c240f980f31ee10c26145866d0cce00640e4801f0e1203cc7de8fad1ee209a43928ef3140508f63db81c92e2e08f4109862b051627d40f984e30e1209247d68fbd0612076cad4865293eb08f4315971704923dc2315c011003e4c0a11ec0d1006a18ac05781d10e7e1d0c11e89eb13560fcc4fa423dae2e072c0e495cd2b9e14ec11e462b81a20b14145c1cd03920fa4385828a81a300d43d88011039a073c00f83df0c565f5c15d971714be0b0406881f3058636647b883c3147e107c1fc89f913c6249c4d54a5f8fbe5f5c1ef86231bee571250cc3cb2fe504261278921101e0422493c53f124d274e5318a9713a60f1c6b741098a7604224fac9f91ada26aa4f8c6090796275e29d920a93672624a6f8a0c9307260c05d8a0892eb0f44aa7496793f227ac4ef89f1079218149054035803e185401a83eb28921f743e6957283e728640f9494d81765ada207c40906b107de1e58974806b259ca24894d0022008c0e48005081e26cc09d803507223df47f581f701765dc405f8dc2881f512400287dd0c2a004400c801f0756480c39d864d0c4e03c420790c30572024a4d9c7dd0c2a1ec400881cd0032007c1f28807240617dc39d864c92cf25340088019003e465415d862b0e7603bc16180932185254e20f8fb08c57062c3d8862a929b004400f9449019d226e29c906d113642324a2cd8b0796106443d91810a461f62493d24301c24712426c0e12ddd1dc630a927489930c1456b43b187b2181cbf982ed2b150c461b28416837f24ac1828a6314d206fc264830514c6213453441bf8c12249c1e581bf2c4a284c4858915122e461445387fd2f9a602c52f8a4d062226cc1f9893d036245bc02e810f12990c460e581cf0816056c4eb834e860b254c2ea892b060a0c443b883b0908b0e041b489448ee307241fa8a6687630ec44a94311860a254c49581cf0392259c1fa838107620c4418a811d0ee20f2c0e681c9082e21f44138ab9032602bc386828a8ee30fd41e58a2b082e21f44138904862324ac4a9830512ce0e041d883f50796072c0e783ab07c228ac188841714fe21ecb5983512302056c3b9956d13b10ec632f8011004619c43b8431187660ec44b3838112a60fd4182862512560f2c33380192df655dc43f8ac50422184c2aa86010622487455994410b6a174c09e8773108a06042449102860b))) (q (ReplayFast.packedGroup 6 0x34005830105ee083c150866104b60cd41044127805a41dc0e190a9050a011c9ac8ff88133070c85486a50a15016e0938f1d005a41dc0e190a900b6222c95b405b824e3c740e190a91c7638f4424805b0426089c10f822520ce414c82092bb210e08ac8598099038e0054005944d27721b8419a422b9c7614947e182a300e24c9c116405b80b642ea0e3c1c321520a3415292e320a501460e180512151016e474802d20ee070c854867b0d9e1a8402d4127805a41dc0e190a9024e414c9b290b3038e1c747c78037126a07e685781df8e7242ea0e3c213013504a616b94a8824f070c8548127043a4b248334127824e41040949549215d04a609390410252421c11d90ca825300b483b81c321521a9433d86cf11d2222c3658f8f11ce211c9f693af2c95049e0e190a90d4a00b483b8219024e00b4aa39076824f23a497d40b5a6ca42ca04ed0950d06421a016c02d025242a204cc213123500b60168577216e02643d090a0813315bc016405b8e5a42ca01cd835201d00b6016803920ce04a418790a8807304a4854803900a31a8c04f9086807338ec71e803920a608c402d904100a21a749dc822b045a07a4843807104ea3f0c040c6bf05cd016e01c9053013a04a4854802d0462026478e82251ff2016c0408818813b00e48298231005a026478e8129215208947fc87b511d2020641f80808133011426093b280b711d41188489210e4c8497a890725d2403a01cc05b208204a48548219007219f47fc8099216e53dc41f88e90d9d02662b6802c8073016c8208039012f4cd478e403988ea04a4854821903de00b402c84890936421c84a8039001a002c9a08097107a211c0fc828d01e6071a04bc26100590206a7b856d216d00e60168e3b1c7a1a54857803904ba09a47c788e50a12195c991881f0ace4f4c23840398d2a42bc09490a904323fe401c81ef010220f4420884711e207e439790b3038e29a412384e300c7195c22c405b805a04a48548e3b1c7a1a7411c939d1f1e016c23a856700c63c74244908701324f4c4b880fb1f85018e23a809a80b708e401681292152016c10f8f1d0982026a02dc0510d3a08e40f48e3b03d626cc20f939d1f1e4f5485b802d025242a47fc805b1e3a1304964405b8cf2016c9e8880511d61b3a02dc167072a0cf4807402d825242a4850809d20ce025c09490a900b6421c04e9067013e42840318f1d1ff200b433e8225016a414c02c851b1006200441f884703ba07ec16e8321072210a485d40b5825242a40318f1d044a016c843809d20ce3fe48508175093a08c458a93b7094a0a8c4b5409f8d4a1a8482990b300f208c448d409d82523634854405ba14204a48548d7d025242a47fc90a100c63c7402d8097a08201449ea826680b70d6c02d86a308b605d424e802d1c7219f4112808d1006200485d883f24aa10a40ee951511860b7435e886d20a608c41a0838e80c7428409490a91ff2011404e90410cfa0bf404b90870d461e9c83390bb04861fb421488971132227440a883f1036213c031900f26320e54829832104324b3a031c0390382043c031816b0b1616c49928321013e0e3c16e81df024e097405a8191019e3e3a3f6c12921521a8c02288c32736403a341c5211f85025e04b90a08a174aec8294097825242a402284ab012d0bf60228129215211d42429087012f01b46c08096813b04a485490a11afa0274133c7a1216d091e252831e825304a47e182671e3a242412342e78a4a42ca133c1291f8601ec07d8f8f279a25aa123c741210e148484a41298252019c0388f1d20a6091c133904083871cfc85d4129825241040e18f1d04cf5fec7c7810104cd04a609492e720a504a609482678e824252123c1c31e3a085c017806f00e6403c8438895214215bc2b68ff9216e059c0879388825304a485481c31e3a085c123824520ce099c23a84830932421c850890127ce15bc2d4858521663fe4ba8900e84cf04a485481c31e3a091c122906704ce085c0178059011a200c41f93c5216e0b9c2bb8ff885cf04a48548247048a419c0e18f1d005e016410b8267011a200c41f82e703ba1a0c39a90ae84cf05e40b990a10ade3fe2123c1292152091c2549087025242a428f87292165091e09490a903863c7410b8247005e01643478e3b1c7a27b40808f8f0096028c2858459004e14042ac86010fda24048439297100220f40468ac5214215bc130c56d1ff253dc85b42478d1e120c24c9087277a42820e1c067048e4df2094c1c31f1e012c1308f1d00ce04a423a8497012e4284121856d05fa419a094c06700960864352867d0d9e239c9d78129210d09860e18f8f01464afc85782190cfa036c71c802f0936549419788e911ce0a3441f884701020774133826127d2147c84380732501070e0e181011e39070e0e190870a3e42cc39690ba861f15b417ec7a3216d070e0228067025312ac04a4007842636847fc8007216e5314a00830f05fa419c7fd803b844e3c72003c03b0d4219ec21787590f421d7c3d188c52142419c0e1800720a604a4900900f02ce486c78e4da1a7be4fe485b83070f46419a6c8d3652166419c11982232082010caa490af1b1a13042639077212a13943d190b727be4ea418782fd1ff23fec01d825d21a647fc5344d8d8f4e4282258d0a10d921e9c3d090bb20ce42dc04e90410432) (q (ReplayFast.packedGroup 6 0x1441ee8249039607247d78fad008608544a9405185820b0c15d89e3232e277a017c01905820b0c3338671000a00bc4f4878b006b1dec003402f80320b04002840703160b0c15d81cb0022007c01780cf00ae260ca9781f11c1a4754211969c805f101c0c581cb00220f748ea85f5089238340dc8217273635ca011c0bb03e23dea00cc019004602d4017817313d500be05a8019013e008c15c82bf147228340028a6d005e00d4a108a4e806b0fdc1eb824b1c7e181c164805b075100be5068011003e01444c44019813e008c30380b5006a07241e6904300320afc15a802f1256070c4f183f12b160ec4bf98757037e04746bb41c3816a008c0b9c265024d00be7218e41079a181c1f391d507da275a00cc023013e0f3430380b5000a00bc11e81c90396004400c817313d100be00280b50392008c04f90430396415401a8011003e070c49580cf1f22260c1f783b1037e00bc1ad8a6683870ae400280b50392008c04f9043039641547218e3f1c820f3430381c3038e00bc1ad81cd146629341f8824b246a0c8c92e41cd8022073400c81cf0392007c1f18807062e0fb4bac402f8426106c8348883048609144538f1f215600bc352867d03ba20fc47482e10f69071ea108a0483870ae400280b50392008c04f90430c0e070c1ae82e92ed228d20e1d46f0835008e05a8023152e070c5128075000a298c53c83ef06ba0b24ab2887d038e27e415c8a451c7e5c720e3c1c92e55070e01180b5057e27e40e58011003207240b9c0930cc902d601180350fc9027e01a802315ae027c05a81278a76425a05ac03504ca27fc15f8005024d027e56b8a9f0e861ce4396873f039607241fa853b2092423c81a90912b9e27fc15c82bf149628ac149826910225bd2011c03500462a7c05a85d5013d049e33386710f161a1c003409f8cce19c404f40b58c5a132430b866d0cce197c338809d13b20fcc05a864f0a5e151c3a082210a922acc48880e31b3a243a05ac6670ce21d0c3248625013f2b443c480998ef2001a011c0350cce19c404c83cd060a185c011809d013e00144ad8845016a1d0c324878b0c4a001c50f877b14e502d6422895b060a185c1e6864f0c96152431290a3143e224a04fc035060a027433686670cbe004400c8671057e0ad40499735013e09247e2409f8396072439f82bd135619bc4f1409d8c2e0272011c5d500450186108887f0835008e03086270032008c00f84bf02c600142058ac280c302641e68061231224c2030c011003201842ed809480c3170401a8099060a0f3404f80b5024e0fcc30b83cd0702294c785811d2aaa0184aef80050721049e2ea89ce816b35cc00c80230b0a057c77c814b028e26dc002838122f245dc4218060813f0c1430b83cd010a021c04f89ab13820ae415f83810a9200b44d88005139e0fc450f409f879a580c2ed85d51551027693a87431b6102664a48611013202742a4802d24ea2a3c36f89ba813b25240088019012a2a0404385d31e2502664a48667002200642ed85d5012a2a045478471010e11747874097a83e517a046c7430c9502061b1943480c3185c008801f034a12ec8de405b914e1a3202bcd9b1b660fe2028c0cf0fcd010e6de8dbf23a900ee2aa85d50b7100e69cf804d0afd00c6aa794e9198500b62ec92a8800f00b483b81c32152001c23a847b091a125484390951e3a00c495d80610de500c60e190a9005a41dc00384951e3a123484a847b210e00c40309040806300c4833800708ea00b483b81c3215211ec8438099092a3c74036849121424aec82992f91ff2492c41e8847275600e2018c1c3215200b483b8007092a025a003c02d20ee070c854803b1e3a015c84a80071006222c98781f8800f070c016803b00b6015c26a84d1212a3c7407f8fc300e6001c02c90530d8a010a003c1c300b600b401d805709a2135478e805120ce41dc8548a7d201e16a40188007212a03fc7e1808d020205cc7c785731acd01460e1802d0076015c84a90771e3a00c400390a900a20204474888b2a6e4c3c95a84e3215e3e3c093896a8103070c016805120ee001c97d90a880af00b483b8007038642a402b90870d464d7c0e190a900763c7401692b720ed015e02d81c3215212b48508057013e35f202bc1c3215200b483b803b1e3a4adc00381c3215200b49af90768087015c90785a9201d00ee003802d20ee070c854867b03be42bc6c5909509ca00ec36788e91116110a01dc1c321521a9435080b520a5001e00390af008600ec78e40438086414c10981c3215238ec71e8227044a419c0e390408077001c857805b007642cc0e190a9005a12c425a84c71af1010e0e18043215100ee0e190a90076414c021c21f04323c74aa490408077084c0e190a91c7638f401d81c726ca41041128f1c800f016c01681c32152001c829821f0432087478e904120ce12c402184b5098e237c04e400780b600b40e190a9000e41041128f1d09624d9425a84c712bd001e02d803b042600b483b81c3215219ec71d8081123642cc36c822d00923e3c36584ed111a223c44888f1102e4bb4378825d000e08ac843403b838642a48338d910075020610981c3215238ec71e8015001601c403580791f863c74843822720ce4ee40f382750101079e9dc81e503d20bdc32b86590542082c12d8334838f1a5c140949903ce) (ReplayFast.packedGroup 6 0x1e443388932907b14bc40a483b8bf62ad4411d2ab15a6207e2e3879090330b344994817811a14f41fa85d3036224ca40ac1b113b5204e1f981b09023171c2e9895c900f1b0418f408d8c4e18440fa808d04811c7621a84330e39031e1f391770186069406382648fcf18543f34805885e10c40438f1320de1efc83e456b8ad6270a400c53121151f9e3ee864a8ad714f42b5449f885e10c4043849e8b131d7c1ba860b28a907d62e085890baa1f9c3ed81f5081620020fac67307ea2014193942115a6298430581f523d1201621a84330cf2266c43d81850c1a22c205ac3210169200e3c6800690031e3400387ed8f321dec53a47e78f3227422c4c3f50b8217ec2ea87db0b122aac29881b181c606c23edc79912b91efe022806d01291ed6372875715591ea62e085fb0b121e962ea8aaa8b13162480095608ee30e046d688232d5d19ce2e587988bf715242fd46418c2e0f9c8bb8005034917ee2fd86730bb6190433389db26b6269a320c5db0ce617ec320866713b5114e22994fa8c83176c3b886410bb619cc3d28999158d1e9e122824309a91e9605e860d1b2625a23ccc3f50f2102d63c680b48f2310d421887908ce7176c33947918ef222f4a234369889a0da43ab95e32fce1b9447992468ce7184493a86730bf624ca390c3f5079a10d421988b110ea21ec485891d082e1ef4379c79928d119ce339864107ea0f34365c38128e919ce32083f50bf619cc4e8935b0702266c6ba83c10c1e364c55d86e5015e5802339c6250c820fd41e686730c1e182c1c0841710f64604a0794690ee64ae4365935b0de51b2e2fd896f0d962722339c64107ea0f342fd832b0702105c43d887d230223e48c587bd0eae46348f4867312de04dc4da46738e1e114c8c6855526b619cc4c081310e421d46870940f13091c86105962712f90cae1c083f5079a0cac49b89a28e3b506c1274449889222dc2cb46e18eae1efc37295e28c83152432086e08dff02f437bc7e305821542320c5db0c811bce0ad89848dc315242fd89bd0c4e4a6a36dc6270c2e19322b5c42f08665964306856a836310c4219919903611b0e8b681ca8cf3257434a899a8b3b10d421887790b3917ee2fd87dd0cf11a561c089188ccf1f7432745ff830e10d421986668bf719e42fd85ff0d2a1a1456946958bfe1a543f18aa08d7f152401646958bf617fc31285db0702152434a89ef12311a5636189a68d0f55842e5883523f216222ffc7e30bfd1a1621885cb0b721a122ffc5fb0356176c34385ff07e60f3434a81712c8e1a4a343c6871316061c35f84490c162a2436586df15211b2e2a186c38c2e00b235fc83305991a561f983811af51a4e1e68da68d0f176c0c384350866183c4588875104a20ccb5f8f2b085e10c40b5816720de41f42558f128d0b061c21a84330b9621d445b85888d07185c324467ba30a20e443d89231b4e1e7ca3445fb8bb617ec2a4864f0fc6252a33cc5db0c9e10bc2189089094a41e2336c613243117ee33685fb0a92176c33886030c1e182c01686490be219e433d86e524b2242c8c0945f12b919ee2f98549125a255422697808cf31d5cb0c89548ce758644ca4671830e10d421988b110ea242c48e96790f2e55b2336c66b0802189456996bb28bd19ae2a4929a8ccf20ec0d7466587e60f2cadb465f830e10d421988b30ff210c421980e30a5119063f1864e8bf717ec4ae85db085e10c483e906f094a4aaa2ffc42f086241f483784a50956422c789810101fe3e149858fb88b7316e420f457f886a10c421988750afd17ee21a84310b7b1de42ca85b9a3f2247ca2f45b187d61f743e64589886a10c40a385968aff22dc1fc45738c5251022b3c08506ee060a28dc3db24d109ee13d899e8a17082c0de44ed8ba25ea2274c637102653ba273c7830eda576a272c2d128b20c741c393e082570fd412583c902551326bb08d62897f0d042f0840489770cd48fe89748963182c6d14449886610d443a441f8bbe0fe63bc8594877b0f1c09186f686d31864b1291a1023a245479f936a80a30da41b783631685010e02180508763189c11381b887530fd41e697db0c0e105c3cf87a5283e51a21a0c3ff0a76285a19ac6051b450c8e1f59788861f0f24bd543058b1a162480f430180ea345217ec0270276030cb9f42e987ce069a173c3b523b10b8604d967a85bf407c813858920450a167ea85212221099e34986dd0395001600289a884cb00144864261800a281a12dc005156d09260028a8a802700140094247800a1d4211fc00505bd08f600288e2845b00143d4422b800a1e42113c0050e41088600286c28417001437f4209800a08fa0fcc0050db507c6002868482b300140ac41e7800a19ca0efc0050c81077600285fe839f00142fd41cd800a16f20e5c0050779009e002802683931f142fc96bc838f074ca4741c38bce06e20dfc3c72f5505ce30385cd0a6e2b6a05ac77d000d027e2e8904680b7074c17a405784961dec3ed405189ce3dfa021ca7709ce13a2017c21521f9008e88e90f10432433200fc66b1e52431410f90e480330fc4008c75f2b15001600c82c1057619b4333865f03960044338801f005e5cd402880050086033c0118057130656e4a9740579b32015c20f83f8804700140e589af136225b401189b68087006401786710cbe19b415d86672e6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x167c30389a70c0a265431b88d90e121ff43c1970b1301167e04689a101d210d421990df0c6623348c088f91336061c4b7808d134214ec2cf80db0ea1168e2d185a90371167e21884330a51165ebeb898a8b2b14d4278457f811a181c3058ac08a63061c40243f98a7620520eac40d041606d2074c1d5011a258c074860512aa181c4b485850fb65f5c4a541d587f207542bf898b0a6203a22bfc1d50b0a167a1c4c435086618cc1c488cd073a22c20eac5970296051c1fc858503aa1e6409e89bd14de102c0da857f1542181c2178435086210cc86f8e151c36389c25389708aff0faca5b81f900e617ea1d1c60714b247a21c4c435086618ac1d190de83ab0f7493b8135023a04f40a383dd0822052c0ea937913721874a10865123ea26d405785ff1392031401383890c66181c2bf89da871310d421888cd11a222d410885950ace1dcc4d68389299117fe21784330c0a14fc3198e0309e10756218843301b614ec0ea86368bf710bc218906b0ade41f22dec57720dd165e1fc8431086a165c8fc88d1137d16763ab84498ef211222bfc9c92fae26f2298c6050c0e2654beb89a68943073c97943f9886a10c4250891f23f20fe2250c779011a1f5c1fa83ff1532127e15d8a46878b0f74203825a8387101c0e1937a86a710c4219853b01ca18c40eac8a90a5103a62bf83a30f21023632f85fb085e023407483dd03aa2aaca10895d102229841bd83c515a61d7ca1a8a7506a627dc3f1971a86a710bc218808b0d9a12841a987ae878b4fd43f091951cba4b8489b41d5811a03a40ea85fb28420f1424f85c7086a10c43bc881f0b2a100445a8933136a23ec1bd94a0893f270c36f894e878b4fd42fd842f078a1f848ca92e120f10f1655a83c513b503a60ea80e90cbe17ec4c7899b12de0f16200881e83ab03a4046865f27e2602412480db027a266c2ce88bb0ff2197c4cd85fb131e10ccb14408d81d2197c04685fb086a10c45418a911316171c3bc8595116a23ec0ea89bd284229441e283ed064e2a843af894b08930dec3d543c5811a197c54885fb103e2a0a0eac65f011a2a4421a84310bf62a0c2e385bc81d3061404685fb086a10c407481d50ef2112454188231512171c3078595154222dc413808d0fba1f34a2488cb078a283c4a5894d14a1112622481d501d2061421885ff0b8e15fc24f85b91391127e2fd81d5089214c4beb849e8bff17ec0ea84490a6203a455297d7156914c60c284350866183c2bf88750b8e247441d449f83aa06142fd8431156a276c2e385b90afd11260ea81850cbe17ecc04813d0d0e1674301860f1176227c22485c1022e2ad44b4849f0a5e5572224c60327e2036c31385fb086a10cc93a832b0a5e27d455a41d58cbe03a455d865f011a2a440ea89d1022e2b4c4ae829f14c2183c0c28435086621d443b85e5123a2454417940f23425afc53a8757023a372a0eac65f011a2a440ea87e31025075632f808d152210bc4ae81d50c1e2b4c3f0821b0ada41e20eac401030a10d421988750bca17fc48e882f027a05149f58a7514c259b410640e9830a18344118449102e211407481850c1a208c308862703aa1f8c32540e98cbe17ec555860d030a10d4218843313a221d445585310a5203a41598a42908b208c2fd8435086615fc34388750b8e04f448e98091077517c4e148178cbe17ec51088171429208e32f808d0bf62a0c54888178b8e15fa343c435086622e42ce44498c1a061421a84330d0e17920eac5c10c1a061432f85fb301204f42248aab022e14f40ea8ad2900b10d421988b08cbf175432f47ed8c4a1f8c3d4c5470c991e9629186e88cbf19e404685fb1506197c4a541d5885e10cc0ea4687905e1c1233cc7e32811155e3b9803a86a721e4481432b8c2a1f84325408d811a184c1a98687086a10cc19583f5103e266c2a381850aae189c32686790fba21ec569860f1161155e195868707ea207c2ab4449886a10c422446738c261754422432b8c4a1754424808d86a61a1c046899507ea207c55d86250baa1f9c563860f065625522cfc79913350d4e1a9838106ea508449f43538d0e02341a989550a8e0fd4955881f12b90d4e2cf86870bf60d4c2ea865e86a719cc3d294210d0e174c30b84110bf629843af87a9023a06941d683ab0cbe1dc4470863b027a1dcc3f681b906a60d64a6388168f530fd434385d3079a1ea23d2c687011a502455d85470db6155a2cfc59f0d0e151c3d287dd07ea208a3d4c08714a51e962a386170d0e19343128ab110762b4a2cfc61703121a1c04685fb085e10c456383f5103e1f743d891ed296e520c55d892f27f6189430091290b3e1f9a2abc80513a1018603085568d0f17ec0468aa50d0e270c31388490b821e643d246878bf61a1c3d4894e8d0f17ec0468aa5109218945558687129d212630988458a8e1922421d18b104e5afc49b91a0907b1f74465483b8b8e1e6201dc625007520664198818902f27443378a429027151c32748058a72204a400c7dd2acd199e00086008ad711ac90f8657001611620fac4590e1d02362b5808d03ea199a2b5c08d03ea15ac31387e68cbf174c402456b8a5e02342fd87dd102615ac4b7873b290502360fa85fb011a0fd4400852f107a182c32f89c31266205c402480183ea4aac1fa85fb1076182c4218aab10222002421c3f50ce6) (ReplayFast.packedGroup 6 0xe9e074860d030a10d421994b9011a258c07483530d2a2a621a9c08d01d20d4c307860d15b25f5c5604353811a03a40c2871d093d099e36e920283630fc4b2d419f82460dec8d940e9833e02344d0818901d2170421883a7036227541a987b10c464a4ca4188cb0ec629944b1837b0b96174c5668aaf0aaa18a43c8860104ce11942b9910b02b60e421a9c19f011a03a41a98acd0b96258a1a9c19f011a06c44ea83a7134203a42e086290d260f1454c89630ba60e045578629078a155430e942106a653b432f857b07224a2c88f41b1833e02340d88962885f19ecac641b188020e9c0cf808d134203a42e085cb0ba62b3455781b115320e042178ad92526520c465876314ca0f1cb858d7b10f604f48c0956d0ee616ec23281e6885f067c04681b1153203a42e98aaf074e10bc338857f089a41e20d8c08d033e26841ee81b10a622b620d8c08d033e5f5c0d88ac0874f067c04680e90b2e2b641d38acd0dde258c2e981df155d0e9e046819f074e275434289628ddf067c0468ac1033e02341d389d5036310040d843a7811a067c4d0859715b203a42e089630b96174c56683a7155d1a4e0cf808d01d217043b9877b2e5e056c53d4597833e02344d080e90f6e1f944b185cb159a165c2fd89d48b2f067c04687b70fca26841ee8531811a067c4d0861d284219440d38a650b2e15fc29894448b2f02340cf89a12842165a343c4070c521d443a7462f8d3218022ffc37307e607622cbc08d033e258c4d08389019a289c8cb85970572291a0cec19d026a0ca400281f900e615ca2cbc08d144e299421889fb253e02140e9903300da3c1a284c62902b206f2277d1b70ca50e761e3980a833f067c07485d112590e2606280c9004d067e0cf80e9071217444b4438981d217442e683890b82253c1ce8933074f0d4ca5b439d81d217342e8894f086a10cc0c381df12aa181445888cd1b450e262e885c312b9067e074819f0b86181c21a843307122a441ce83a7116223343c943a7a3ee10bc70a8509074d0e76303843508662aec25888cd073a22c21c4c389073b0e744ae43a78a7638821cec42f1c2a10c470d85cf155612942268e210a7e2aea1c4c6070e41067e07485d1033d0d4e3148555025e04d4194950702b2009c2338572865318a42aa861d031206dc8c7899702b20ee4989419f833e53b44a386070a76518c31a419f8c0e10d42198933030e21d440c40e981d2165c0cf83a70c0e13bc1a983290bfe24ca194c6070c5253b44a38329078a252a194c3fb086a10c421990df2ab60e247138e1b065216a46f8435389de181c21a84330bfe0d4c86f8607073a18cc467918b0f7a1d5c469889f085e10c431788052e9a270c32fc61d0aaa197a317c42f1c2a15bc71343538c0e13bc2178435086210cc86f8633073a233c46987f52316227c3de87572fb60d4c54496432e9a2a0a1a9c6070dde283c15a8353147513be303942114c20fe65678632874f03a41d3895d15a6067c2cb83f915765f5c3848a910f0616f453043f98a6652dc08e81370df229821d3c19f0b2e13bc1fc8791139624cc28089b506f65f5c4e4853f296e04741d343f98b2e13bc0cf85fb13b610041fc44ef833e165c2778aa112d218bc56386050f3118be1fa862f023a04dc53583c712f20dcc43d887f1106474c8c291810422229ca34817f0c6e1dcc09e87a513b65cbc2a085d7156918be31095df2c2228b455a853714fd13be0cf85970d0e1a4c277853b085e10c4280863711a6236444f87fd2e1624fcba681df14ad13be1fa842f086a10cc3da87db0c0a18bc46688cf1162228c27786e5155a15dc2b88e828fb7255431b88d90a021ff44bc8a5a8f6b0fd408e853312aa140452d8373078e25e48e9887b10fe46148c0821128d205fc3b9813d0a4614dc3748aa51392175cb97479987020e22349c687023a067c2cb894b0d262a24299850114a21be61bd83a78c0a10bc21a84330c5e233446788b110ce228c1ce83a709de1ed417946938d0e165c1f5842f0b4e288a343d4b70b2d16f61e383f5083216ce44185ad914e26fa0cfc59701d2067a13cc7f91242093a0cfc08d159a067c13c896307060b0c4fd4279811a2b340cf8a9904f250845324279811a0dcc4b1419f811a067c4ea8279153216b456c86f90d2516b6a61842f296e169e2b885bc8a03155430e86870eda1e0c09b959925c2160213cc08d12c65244046811d033e09e44ea41b18a6a06c213cc401011a563421c8835148e084415b91ad13f5067e04686290fb6067c8f683f508221e6408e8629011a2b641e6841710f621fc8c08211026e29944b1817f027a09e4a0192b884f3023456c842f0ae215bc3f2875f2279067e2088799085e53b40cf8279026e15bc1c8905684f302342088278833f02343cc94ed14f610bc21885a720fa41bc3d8808d29da29ec0cf862903121dec00385ad0aee16cc2808aad036e1c2c19145a78ade10bc218906b0b4e00d2402c629085e10c43a78407302a028c0dc823f009641bc2d4906a8f3318a404687990fb70f1454c479988220234a5b87e512c6104430e959729da55541c847918c521d3c20391ed296e1d4600281b88d0f188c2aa876d026e197e2eb857c8bff10d4219818721bd17ee31483c48b3f156c0a9812d26e5165e04689a10b3e181c4d38605132a165c04689a10a76)) (q (ReplayFast.packedGroup 6 0x209c452887d036248d467a41b18362565464a40a18392000c0f986eb02fa149c47a866f17fd023604680a081af023406b483b811a4c32004c08d00111fce04687f29033023445f47f1811a23123f5c08d11b9195604686548fd3023446047d3811a1fa23ccc08d0fe11d2604687ea8dd707cc3758cf5232e32fa375c60b11ea2e7c64a83f1002204cc65046e797b623d45cf41f383e60f341d8968f19e90ec6aa5965883e707cc0be83b10a4f19bc61e417d82fa0f34b388c0e876348d443d8881230a203c29392430c1605f41d88011015e566460d45278cde2e0a0f9d691175e0f9c338878d006a337a0bec3f307e2303a054c3e70ce1000e0018b5f0576000c5af81c9167602a42bf8439160902a659d8b6b058252ac595400383e6000c15d80a9039205f43cc85470afe1f8c16080f50fa6038c3748fe31066209cac08539197102a60e4817d057602a2202d595194102a60548cf5080a30f429395ed2a11149e05d82c1197d10169f880db058232fcb4f8085058631fa054c299104a461447c80a90ad2149c160840481530a6441288f9017a062c313840727e2602416080d51b36569400680a92b42146c0898f750246589c6694527ac4e303a202d24319290ec6b668c0e8087010c53b417d839205f415d857f170610e45d7417d97b609e415d8bae800707cc00181c88223092c4e34003979a000c30985470222339c15a8cb12b0202ec415880f02fa0ec46a0417d810e14e40864111849e465c48e8cb1104e1c34a8480af2bea145c6a084d70a721012001cbcd1a8e023414c882f122e46843ab80bd2c6e1b9c3758829042220ac452882511f246043078185151a14d426c8ab90a4e13c42a6874911821fa421f888910e618442bc8003023e04442e0817d26391e662a183b18bb60da20f9c1c903e60ec415d87e301ea1e648bc964f0fa7303c8cb8bfe8f331f8cb278c3d04f2303a349c16f202119068e286e8876307cc0e48c2f0c820ec43498c2f0802563441c8923106e203c4198867056a32c42a3949d0bb60ae4638844d010a5bfc05792472bce5664bf3811d1a161d5ca4d46938802038c6a080870a72243a066c70d019a515a320c3b11a8e244c3cc43b183e6339c21c8c2e847b191483741f38392185c313824903e6103450d86e3037203ac320823d1962342c12486271226351c2a388490db61704349875f286a34a41d880c9237a013c3c9c7390a2907ce0e4824919ce09240f9919719611a4e124836f06f634a468582cb87c619c20f9c24922f209e46a341c98d2607245b881f31a9a359403a8d1f06e60f3415a8cc511ea106c6af887b1102460440783f523a61f5c38b871b059614e46ac91ab0dca57d4057874b8e965bfa165c0751a3e0dcc1e68acb0f26178c3e986ed05961d2e042870785723212165c08d08362204407887b2baa5bfc06e80df0172098c438874b05961c1a3e9c0752356347a3c9c0750022347a1a0c60f27d507ce40c81c98d2607240f9834116be1e4c46c87fd08360dd4a108b48868307cc1a08435886a1e4a356c607079a5eaa1a0c1f303921a4c1a0881e8a4f1c6c3e986ad0a4d0d063038793119e462c1a0879311a6203c29d82b918e23cb4a77481f900a339a1a0d1e91a1507ce3498d4f10462dca0e4c1c90d260d045af8aef03e62ceca6f82b516550d060e48693103e20ec15a83410c0e0f643a743418c0e0d04673483b8c0e2f34184c3cd0611208e29d84ec903f207ca6f83d90c0e0c24658481f8c0e2f345cf83cd07ea23d4187958b208e2a145ed852f0a821d5c2e086e52bc62f520e4c6931a9e2f8c30483f522ea331c0e482b519f9072630483f522ea331c1e581b12f5628648238d610a8204742e0870d0392356a349c2bb0d2620666b28cfb1032207c8bc8d5f04f309e4b13481fa32e331240ccb7117c201d414f8d1e8d270aec34941d5a3ee232432880c5044e075240ad581053232fa408c44d0bba5eba38ed5b30f111a4e40886931676205440846938e3a14ec3038635119e462ca1083410d25205e851874321151c7629d86070c6a233c413918b102e1c74a82834119a5205e3038635119e462c4138815175e5afc8d085d129e204743ab8dcb19bd2056303834090230aec67e88058a7612fa3edc60917c51ed61f987a5ac8e25e23ccc2b519611b8637087bc8ea314ec4ee474f87ea027a0f9d235115a220a0ccc1f303311c862e894e08e3b47a45dd46f9887233f2377d5ed2b0107961c281e48dbb03841fe88ae8d2747a466946858ba2181c1fc467b8c4e1f9c3ee8e5c8ce3185c9f981a5008e197a099c3e327e6185caaa81330cbe570c4f893628cbf102c1d880a3238d16eea3e87d68b2f188c6fc41e187c207841688a928aff184c2a3955c89db0e042764531872e0d5227bc3f507925a3224fc5330e3e5e7a21ac4f7075110ce46c87fd2e1510c607a8fc483cb0f6c1689497051500e60f294010071078e168838703c50f161e688da874f04bcb5e43538f1a00d2145c833123a55b4795820d8ee604f410640e98f2e4682046c08d01d2182421a843329fe0a2a046c08d06a62a640748963030a10d421983a715b2183c1c088b12cdd0e9e0468353153203a44b18695011a0e9c5608353153203a44b183f510fe08441e28a6502460dcc1de80af0e1257d4b498aae878b02341d3966b1581) (q (ReplayFast.packedGroup 6 0x184a2480d701720354090c7dd1f21035e03082590fba51241f5948325261b9437d83270cf61d5c3b686ff045a101434f83f506a6559443d887d110246148c0880f0ffe0b341e48855049a228c61e8c1b017e14d438b96ff28ee09bc279946900fa04843ba80d6881f0814207440596d62cac58280bf01bd0d4e1fa84050dfa3282193c06104b251246a38cb1017e0c9c06f8c2e864f0c9c20583528dff0e041ba8b488dfb46141e3837323351bce20683268ab315349e5425984b23534030855900ea347c3798cfb056a33141fa86fd17c202ec1ba83bd16e11bf63798cfb07ea0ad4662870900ea347c1e38b710dfa0dd443e888123a6219c407874b155a1d5c67d80af10960474a4d87068de701d468f83c72d1d156612c8d4d1abe09e467d853500ea347c15a8cc52e1622044078b7127761c1a1e0d6732485096612c876b07820fd42ac96f510fa209ca74853b09da2bba2acc53b0ab109661e086f30ed61c9403086ff07ea1bf443d918128d21f6438a853b0e122ab412c81cd0f0618dc9a3879f0f360ae42a286d1072e443a392c3c110461c923b5c3c10de60ad48bc87250ba227f44028bae8e4b201459d46f98e76425a379c6f3078214ec37c86ff87ea23643fe86fdadea106c1c08b2a8de70f0429d86f911b21ff437946f9866a18dc2e88b6a8de713b420d837f057e2c621e0cb5f0de632c41e0872117990f063798cb116be01841f586f51562288c2e887570a76201431b8ce7119a233c46891852302219c3fb82cd281e30bc69486f91a161bf408e884b01920f0237ed49b057231c237cc40d0eae0fac0c487b12c461d943b582d12b121bf412b8205044e5acc1ac835b2e3d1bd63798cb116be351c29f833511a6203c9dd8c71100a0ae467346f3856a207a171c855078e0fc412582e32e39074629d81d08013206c00446ed87ea1c922acc1d1173d0e9e2ac83a68dd70fccb2346e78c1218145ed46958ef634a232ac77b18d507ce33f81f289630a648fe84b08c83035405c8f908863151ca2b435386a634a20e3c379038d07ce0f992ec8783342c65882b90e862af463843b3871247da1d8c7990fe10cbe567868c84eb181c31a91fb290106f607a81bd1f8903a61ff860701c203a492141bd81c60394607417d84ea09f41e140e9a86220cc1cd918b01d104ce3bd9848817302e405f80bd173d02e665f80bb17b501860308133065e353c05c8c4307ea05f205cc06103922dcc09980b9065e353c1d8840d0c4e0fd420c8881101e0ecc0de8d5a8767072405c862725490ec61e583c917c645e4663432f857604ce099806119fa5a2c5b9413380c2353c03081c9026633f462180e1052f1f8c2184133839215fc05c40df8a6a038c32040b980c202e46a780df18860fcc5b9813302fb05f44b38cc682fb01845b982b1190e0df45174133988633f408cc0e107025bba06fc06116e602e46a78d6101be0ec45f140df80c207245b98d610172353c13c8cfd018e1b8c663813301b602fc690853506e65ba205cc06101720aec37c8c42817301846b081c904921bfc5f140a181363c82030c0610392000cb488b3b01720fd40508b6b0c4e037c59596f510fa2204413880f2b022bbc44386e301b603ac95284a1233a2d9206fc0a116d609748bc8aef0c1e0fd44ac8297150a562c43d867f23021eca050c0a10173592458240a191ea2cac1fa82791676031c57796591aea20944179181122e1bcc8d0406182fa0f0400181c900c20fd405096f510f646143ff82cd2dea21f48c5887b230a209cac086eb10fe0844440880f10aa46044e696670e2e1c6ca348c270eea046437286ed0caa02e461b80dd8f8a176c2f9884881730e0404381b10ee25a4cb7f80df01ba043c05c87f2823349648d5875718360f8c09b959905a202bcabe831c81430a5c43d9185080901860e4817d0c260f0405080030c4e103434a80611b5a21ec43e888110fe4604413918b101e0844ac083f50a8e1f6408c85db17aa06f60d896990ee104661c0811901b603b40d88bd5089a53ac03d96ff015e57d428986e52fce1d5c92c4119881a06f415c813d171a5abc0428bd52dfe05ec22680af023a4daa030c40d0c4e062c309828d0822508444386e303720a5c09e888110fe203c10886f510920e042e08061030205fc08e936f034a03241c483b30cbe046450192df072224bc82b90610e7e0a8c340905f065e411234ac4e3143a0fd43738b9f0d2a21ec43e91812316547c8d0867f0f671f64a3487170e364bb43a381f28dcf0fd43139421110e1b8c65080db01d625e444092a50942203c65c80af010e14e4082417d8782028400181c902fa0a5c43d9185080a23d41668c3c880b0b345ff417d87ea1014373860f22ea05f465f44058266103431381b9027a0a5c43e887f1146462c10887b30c1624e420247b387025abc3358d528deb1b8c06d828d0db614bc3a0873b0546042c85590b120aa021c042807d0cee499216cc7b305b11baeac68b8287830ad4050417d8c1e397a063c617018d028600181c901420f04b488c9502fa189c2a3829710fa2204413880f2b022ebc9ad83c519be176c2058cef231e036c0d843c18142000c12e84e3079a45e4b488a41175e0fd41c091d313460f0438b871b0eba1d64293c6f503e723c440c41b1810e5a0a050c003039207cc05088151056) (ReplayFast.packedGroup 6 0x556423986a72ea628dc2c285d10eea224c666837b1146061c30284d901ce1c5c43a855310e61fcc3f481250882060c01580d89127127c67288930a022ea2449c6050c6a233c41387050b5b004c647449f893e13b428585ad0c0a10e4616449f9126142c21c849f160522c66969481194d22be1499048915b5d8c6a58bd11cb632d2455c6090c6e23344679181104e22aca788d269157503c44e48a98e0a4fac64d489daf722f0244cc3c9112f17441c097d88a17142c44b880509da2ce244bc50b0026225c302889909da142a44cc30f163d225e285849f8c0a127a44ac0bf2d9918c65e8923b1731142e2858ce50026465c657450b8c0a224c2e88631119a4604a76850a91272cd45ae888f8c0a16b61ff8a168a17142c2d6488d81f2308243ccbc101f3174407c486d8ef62d3a410d40f1645207e40f830f0d5a2082427cc8f017e3392422c77b2fd9207e3038605103d20862768b2e903f13b45b741ed83da0134024884a9037175c95c47ff88062a6a133c267095e024a3cfc2c100251e663ca915c8af708142bd478b8aaa373a35ac16d20511a362f392c08b431734a78457b8f0e0d52251c5cf094502562aa84af04ce02522add2870aee1f3a257c045008215ea133c06900da51020aacae32a122cfa094c155025100be96a802f043a49c2017d039042a4132011c023005e087411190c4805f00bc872423fa326101c314818b037208fc05585a0824f0d2c12940e98c0e181467c4037893a12447a44013895e049c3468037095e099c465812700265de429d855b01d218d22adc2b5024e14ec00984af04ce232cbbc94ed0ab503a64669185056a1ad40748c33248633aa074c4b1185a03a467246b59752490c5be455baeba156a346c2b501ea14747e244af84ce18b425745b581ea3edc28ec0e301ca302227ec4cd008a134a27cc5e92b0912bebcc87e488970f3431543ed8d821ad42694127856a099c25780132f32049c297854507da17348d8979d2f550fb6297863711b21ff4b1e82bf09da2014586412784ce18b4bcc87e5024d096e3b7825a85fb15542da8077257100de31682672cea1c3430c84e32f32155412e818b0c520ad430084df2b4a0fb43f290b105fa13e427e90791f221a0401b872f0896361485a42fd8c521554065815905a606dc01380730ae616fc2e0877305f912be15a82672f3212bc2eb868d0c5a1f92257c0130a76099cbcc97790f32147407a80130a7618b413397992ef2001c3f2979f0d1a3f148519097095e1a7e2929088895f12bc3cd90aa8a3b099cbcc80130c5a1f9434685d70c5a5e643f297790a76425c31697990fca53b431485550a3a001c2da84af057e42ac1ca879d20d11a36316854b024d12fe6d2904288670dd41fa862a84cf10cc0098267097e1e7c34f86090d1a233c41389752f960474b63883118591a7e5be881b106218140ef8bca897f099c29d84bf056a3332133c53b0866004c34f878b04ce18240cc868d119e209cb2c917118320474b63478b8f165c2c43d8883230a229cae3868d0ffe18140ef8b808f172decc0686070c0a2efc0ef8bb884cf18240df420984ce082234fc69f0f15147634687730a3a233240cd6431b2a5b1a219c53b1032004c219881f0c1220c240fcbc90b9a272a40dcbb50f671ecc5e848198866004c3cf8c1516fa55d457f48158e3e3022219c01308660fcca6c819907e617344c98bb68867004c3cf881908660ad421b84bf180910ce304881508661a3240ccb7b12f62dfa40ac5cd182d1ffe5c38b7b0f67235ca56479f8a7618b43cf861b0a321a7e3a1869e8f3f1f943c540cb88ae032c28a455b897e156a3ccc7732fd91a7ea76869e8f1753b41c8805120d11dae1f997228e970e44028905c8e4b0a4c82546fb87ce069234fc0510722416a028c6fb00a21a7a383c4d72fa11bee02886fa82bb05740aa80268dff0e4483446fd81c6304a37dc38106ea2d0234fcb4f06f6340233dc36f18cd19a616883588cc30fd44bc45bd95aa18da17dc05505f516b63ec871f0ab7503c66c450b87fe5f0a279c40d0a15119e47793a90af11016189860085fb1f5c137c5ad1245096e22a97e2825b00742ad93fe8027004c418860305d202bc2008d6c818701b4b874013802650840619179025a080460c853f09d908062e885bc825b2c0c57d86050809030e8bc818915fe30b43028da30ba253c44688c210422096ca51826f0f6252dc8f691af023a04b40618c09235a009cbe38beb02ba08043b9838706a909be57f85d122f230b430294f11842062431687e51c8646bc4028c0884b745e461686051b46234410888cf23162bfc2e894f11842161460a837b23d230cca5b91ed023a030c8d6969317d630ac0e785d708ce080483e88f72095004ea76862922f20f9c0c485550c3a5084328956f04de096ca8381a505fa004c1dc80730c0216fc27086690cc21e2a202c3c70a7e5eaa1a9c095249e019c0db41538c5210348c781b902a6082a19bc467099d0c9e13c8b3484df55bc1944259858202e2126c821030506f603087df0171035e06b806101720aec3ef81bc845b03d47f14115803a04549ed40d780c2188c05c91f526f6101c0c483df0f625f5c3ef8df912ca0c8c991842b014a4de41e18337245102e603082590172185438487dd0f8e151c327864d0be615b428840b984b2)))) (q (q (ReplayFast.packedGroup 6 0x233c45188cd230214fc2e286050ef248f41bd87ab2e9e1d5c3b0875b0d422ab43e587030e6e07b481a81c105da159cb49818302fe1b3c041807d028223a4445883f0fd61d2495b925109b602cc27844c5866a23348c084c5066a23443fb88cf10aa23348c085c50ef2567ca23837b109e323c1d083990f561d5cb308aac895b14fc2e2862d0fca12b2212c4b90c0a002407c80b90b8a035431988cd119e4604413918b084a14fc2e280090c5a511c1cc954f095a2e6431880bf1f061cdc3c144258c0a002405c85c50c66233c41380d511522e6429f80bf084a3e4225cc0f9097216f4b3e80090a7e02e42e294b70ae2205a2dec0f90c5a1f9400480b90b8a14fc31684ac898b567c66644b9801203e405c86050b8a18cc4669181119e209cacf94470732553c15a8ba8895b428c84b85dd095a12e426384c508ea422483c8f1f21561a8c042935f256d03e62de800901ae03e42e287df1c024a4a13ac78528c903e600480d705820aec29f80f9284209d207cc53f0c0a171431988d3101e03e464c93bb0f7d03e630280f884eb18142e28633119a460413a959f0746322a2dec6990c560b042de80d50fbe379430285c50c6623348c0959f05762e4a34cc53f0c5616f431582c1057617143028633119a4604acf8699286e2eca2dec6050b8a18cc4669181119e209c2de462b801214022ded54f0732511a280c1bd04b21902229c14b0efa16620bbc78d013104162008d6881f31de4be3400981f204140bb879f165222dc5ae83c907ea106443e882729d22bb4311818910f64604a348773230a1ec40048555281e2d4c229862921c2056c30080eb01da206c18985be88a72d74ae38b0282ef03e445b810516ba10d45b7410588a603e4082879f02ee16f428084c88b7b0fd429d889688a722dc08280f908a513261e483c7193d114e3cf862d093e1f941fa85d12fb6225c85185d7099109be04285bc820b1e7c45b80f90ba205dc004862b020a349c137940e820b1744870853b01b603ac0768637119e234c8c5880f0fe6352c0e7884b015e034c0828453010e34fa3f9d4ad28423422315c8b701f222146164177904622dc3cf80f9195e537c5e54169879618241f981770c6618ac0b482728f9f4fac684479d87920f2c5ce40e981d230b23c8c977119d16b64c88c248b0f21cc5ce453396525374576430f8fe6306207cc53f01f10a6e4898b6281f3181414d830f05361e743cf80f90c0a2114591429b8f3a03e430288b7169e0fec436955881f314cc27685330c0a1e7c3ce829b0b5a00243e787910b0e181431a88d3101e4eec07c82b918cd1f3e3cf86050c6a233c8c582bb01f222c22d6c79f0f3a002430282bb0b59016e1bd83cf00b51e76a76829a8b5b21e42e888aa8b0f03e4653429b8536161c45b8aff0c0a1e7c57b853f061d161e3028830861b0f246b5429b8b0e0a6c0c4879f0012233c46988d92316203c3fe89c5116e16b431183eb23da5714052853f0c5a59d4302830d09da2232186c53f09620c349dd82b909da2faa186c30d17f116b63e7853f103e224a258c40924d10a6e2c3879f01aa0a6c29f85ad0ab610963a18f828537278431688b72cea23348c29245119e462c41391810f3e002444e949d2ada3cac37484090e2a1dcc09e80db0572476c258829b0f3a14ec212479d9c824c6c447442585721d0c39f8e23211a1e743ca905b2126109477f44b18f3e14fc31884b1115922de15d8008861b19845fb4177879605dc1868da7104a05c450848b3879a0f2c5c34177a2e20f2c18681771b4d1f3e3e794812f7d22661e48b76912730cca1b8bf8911f0e5c834887589d60ddc94e45878c0a161a251c3ff2e8902de0e9826a801300242518805167221d405b85fb110a303243ac4a3100a2ce42e894f119ba53b44188c0c90e74fac64f47f3aaea2e02251c53309451f3e2e88b088e4b174457044a3900a1e7c2518605001218d446688cf23161c943e782750ba22cfa3e7c4a30f3e201400486050c6a2334467918b0e4a02fca1b8b3f09d21efe1618c5c8e4b4604a078c99191a52b42018c8b070a0b449fb94ed17e91a665c984b1193116b67c8855b817e5dea2a9c5cd0ba22c0228dcfb90e4a4272285c5d10b9a2cda251c5330946142ca41873b0946425a285c4a30f3e00243028635119e228c44784b729c6139e372861b294d12de05e80bf1725128e3ef800888a7186c229449f87920f34661416982d2279a239c04f0ab5112e2a084a2877b0dcc1de444187ca139a186c609150d053e2fc814e833f0f440cf42fb861a0bea001c7b700050fa6201851a816b161405a42598f3e09621d4c4ab0f7d06fe0339390829f17ac34c414386de25fa092c3e90e161f3a074ca011701039e303844a805717441c084b680270f341e58bde801314ec24f802b0012142c07480e7024a18d446c87fd07e6004c1d48899193104966068c1304ea004c5fa40e7967e381c57c4009801213b40154009801200ac24f8b390c0a06fc2808b30816f18243028bac8013161424f802b01ce13b41f98b3912762b8c30297ed0c6a5d5446688cf11b2461441387fd035e45c4bca8919021e01740a78033016e0022073c02b093e142c06cc4ed15f100ae24f8ce5005633ac13a85ac8057127c59a850b1812100467286050c6a23348c281af027e050c4688211119e) (q (ReplayFast.packedGroup 6 0x18fca23426d8aaa17543088627110e1b8c0758153039e593425041d98ef62d52008c011058200440ec82bb04d90fe65b48089163909b61fc8b291672092c1368aed10be0f5405d882710aa56041388b6f0dca4652136c24904d90fe63f183f908c108fe11f832a89ef1f8c7c844c5a9da045a1fcc24907f22bdc4318af887f34fd41cfc0af01bd0dc6a418e5d0bd90d96b078b3285371de45b9401180220ad414d4327864e0d94915432796220dc45a0429b83b20044a24829b16de2ce4b488b5c85370c9c0ec801128920fd415f8279167e0fe43058d7515c6185c1f381a5023a0e7ca108b3080230764262801105722c5c5ae8b2907920dfcb1e970110fa2dac413829b15da035405d958116de1f7446583971f2d0a6e3128b5d162e58f443d85d50aaa55e404e8b0280230044592829b0fba004459284f715d21c14415880f05722c4c4d28b5b0a92176c32744f780222c9405f86f301be2bfa278d7392ff9004627884f7165e0fd4008965b15c1004630583f50022508459044f789e213dc1fa91c311ea2bca27bc3f52dee511c05c861707ea0ae4b7a887d1102462c4079481163a269435f8b6889e31f7423084f10fba520c39d8a3e89e302e427883f5288e24943fe963d05722c2a278c0b907ea51ccb7a44c583b2131413c8b35163e0fd447a8b3f09e2470c57144f18fba520c29a86f889b7490c41b87f92c4d13165ae8b2909ee2ce2136d495160507660ec82c103b20aec2628b2d16da09b45ba84db167909b65968b3d049609b458381d9079e2db41618b1b03a612e41568af084db2cf45968b6d04da2dd42628b2d09b71d7c94a426d83b22db413684c580ea2d2a136cb3d079e1f7c12582c31636074c25c8af129061b941e0826c89730304b6d870482570d74164812a83b312e45b08b6d00ea2d2c0ec87012e162dc443d88812302203c262940d16ad131615a90e1165a036cac941d989722d8458382b507e601d45a5837503b22cb225cc07516962d841e38b3d07e20dd4209887b097250445ab44b996c201d45a583c7167a0fc41ba841310f6461425c8b072302567cb4344b996c20fc4ac644b185a20c72256c10f1f211186087855088bf44b48a684931eb911061cb84b107290fe659a837f16190ec627583792539043e05f80bd15c10236087808c862f512c013430f827a00ea16dc3f52cb509d616d93ea841b177c8d241058296051c61240e988be11841d840318b8a0fec3c2820d0bbe556a012c03101d2009400480d72ad2508415685c5010634243bc837b062e240c453853b2865009601880e9004a002404180d70b8a180c13a8105061e070436f955702963092187c6df0e02306213ac3eb0fbe38043e541058dbe30b2074c009010600943038d61006203a40828d4a841b50540a58274820b1c04a108d1c81d300943038083100a0832012c03101d2041401280310012035a082c08300120c3c06b8ac9119a4604a0a8105055a07046934105959223348c08105185a567c15d8c0c861f020c004830f01ae2b2446887f70106002406b85c5055a34243bc837b062f1eac3ab94c2855b1f7c2cb82ac861f0fac31180d70b8a04145648c2d183223443ef87f70b3a1f2a074c0e90106002401283091ac103a601894210012020c0748ac9119a46041878d092b3e0aec668430f810600240748ac9119a46041d1959f1a96083615d8cf881d3358468c85d107f100c60418009006203a430486e72ef20fd410697990f3a1b2a106c701177103a60188083001203a40128bda81d32804018c083001200c430186090dce5de45e585c507be50ac6fd87df0f962ee45ce87570ef20dec1e787ab058623ec47e8b8b2302219c0e985ba8063020c074820d061e002401882fb91961ce43c14031861e2b2446688cf2302209c0188bcb1a96567c67282b52b0232ba018cac9119a46042e2818b080e0f6c0188bdf282a1de4acf8237178a2eb43ab82d1070a372c18b96a326a204c417d8257004d00c656488cf119a46048c588270ef2511cacf8399032e04742208cf9056600c2220d1a10eae372c401430f861e2b24467882708821f3c5e54441959223348c0959f0ef223443fb88cf104e17143ef83df08822ee41bd96a90f5511069f594e119a20ad464f430f959223344679181104e11049f5959f061e3422220cbdf07462ee2187d3eb1a3a334415995810b0d083604180091a8e00240418bdb0ba253c4aba86331a6e346446782d1070a0f6ca4b942b1ac103a6106808301d2182436f8b8081d311041068083061e50ac0744441841a020cbbc80e9088204142d6444181065de418783db088212b43ff40e9820a03a2256c2d11592233c31687e507b60e14a4b8105188111060828b80861f2b2446691852d960c3a106c00901061b9c5ed8d470012020c61e84010ba253c4aba955b04e634dc1068d1885b7048c43042d786a20b5c0af42ad87d6188c0c487b1080e591416d82ad064657148f6839326f202949724425844e13ca167c00901ae1402110c0852909070616881372b3256bc1c38440828343ac10f910e8167095c110871c8107020c2088605001214fc05980b881f30b3c3f440b38ef25fb2012c5c50049020e04194210849020e00480f901720cd4469880f0a7e109425c84ad098a020c64d93bb05723182041c3eb0c460cd446887f70422) (ReplayFast.packedGroup 6 0xaec09c41c9839210fc5e640ad84ae02b209cc2dd089602e400481530e9e04e42e0859e827318b416e844b00121424314840d231e054c0dc86c32cea17f401480db0f3e062c3f290a30b52422429d8637119a233c47c918b2462186409c845709ae481c83c852b0eae1c8428087bc8e9f02e42e8862d05ba112c00485090d8659d40a980290c5210340dc879f03161f9485185a9211248c430c813908ae481c83c87570ede1d9c0f890b50e42181c31988cf23164684bde8a1317311c862718681216213ec3dc46818d021b64bf286f08d8759ac004459f8aaa1dfa284c40d0b3e588c10596fd0a111a1e11581a08bfb181c3048af28bf32c24a4b8adc8b0f0f6c3ff453f8ef23cca274c0b116b912fe1f48025165615a45b9444b900a00c221fc30917c50fa60128b6a87370f641cd82730c6647f402e43658ba22ba2167c6070c122e1a11bc5452c8611343b394d30619072630387da82ab249cbe6408d8b86018202ec05d011a065a074d7d7004900c60188b310042301407480252fae1d4466b40e980622cc466685d1006200845058c0480671134afa87c126d100c6010803101d200cc01282cf167214fc4a2403382aa00cc16082368067055407481c92fae2cfc09b80330c0e18cc46688cf230a462cbde87571b960d920aac88501d32be401285d101d22de4a7082c117e903a6beb8c1301d2560c5fa40e98c0e17441ed94f10c66301c46782d1070a462c09b8c7c816318143c240338e9e1e72018c021006600c40128af9033250845714033804202c43cf825d09c61c340198749089a57d483c827f097d00ce05891790e1a03a412c80330f3e1d0c29d80f50c5a205c31b8fb70bba233c46c851d2bea209c3fe841b015e0e040aa40e9af3202c206cc3e50f9902c605880e907d2508429d80d8823f12d478f40d98c6e233c46c88270ffa047cacd841907e603621f4c5c10a1600cc2a280b90c3211342aa964329a6096c3b3830d83ba1b0a08fcc8f19d656045d440e9acd602c6018802515f22c7c1868b38806716143ce4031966a020c6724021900a18b4010803114622cc401297d719ae181c1f48ba507b2112c66985c515921fd446688cf11a61b948c088272316227ca8496bf234217e405780330162047408f87570cfe1d6491e854505f21b64667843f01d25d32225c8050f3e537c64543e9900a2cc41ee86210f76035c8fa85c5015e14ec27482c318a500c60188025167214fca108ae329ba07261608b1e806318b4beb83e9039200c459f85c528422ecca7082c1193100c61f480310f3a50841608586806318b4beb83e90392508416086071592233c8c588270b8a00c4b5f91a1023a1d5c6e594e10fe500c63038ac911a20844469889f119e462c2e283db080e062c5c983d72f7a00c43fa8757174e1b941688dcb0bfa04743e28bab08ba5a4c3d1844a87d35f5c1ed8407031618a43cf868707d22ecc59f872119310fa63cf82370c0e1e7c1ed87eb1032000491895d307d2537c3f9c99119191fae3038b9307ae17444c887f5174e1b9416886190aaa17f430087c50001161e57194e1163d08de57194df163d00864028021199a2cd43f987eb191e08dcbcc8cea846f2cd4012870d01721de42e8862d0f6e181c11b87e50f0a5f343ab8399119e209cac18ba90b0e1d223f5c5d10fd51fce2e8879f191e1faea70942117511fa633193a08f9f18243c242adafae0ab23dfd1932ff917e630c882723165afca8491a12a3e047405787570dca145c2fc86191022160234ac7790d291eee45b86878c424dec34381a68b0f18643e2844d2bea17e42c385808bfb17f4b44438b87164e7a0f9c6090c66233c8c5846d030a0f643fa87bd038a07ca293c67f0a4d04ce3c68133000d1e762e885c316751b863708baa8e9f5b1c28543698ba2170c57742d38e0a2caa0e0c5c10b864d1c1b48b72833705441694021900a07041fa819b2dea0084645419b900a0704208887b11064604453946b28d2503c05c8773199618a40ad972f103617040cd8cce838320143ce81c10043096429d8021286507063a787bb1046599c0e08b328e9f18241e586ed0e9e2c7a3cec8050f391eee4118ae28f3b10d44118b3e8f0b5f34a3888cc8efb1f9490947498c5a4d1c2ee90a28037182400d47378a76557a25cc5cf03350e963af87ab11f623f445a918b2d590bc616483cf10fa1cdc43382f086170f3c30684b9074a0c2a39bc87b10fa21c48c587ba8e3b1c5c38d87ea843f087c7e346f9823a4bca34cc0370d310eb61d69384806f1be401b845e8df3122c24b84991e991b9e12283968d973fcc7f2816f1ded1a8e7ae9773090a3d4a34cd7c11eb518fe02784588c6301dc0af42ef98020bbc60e45bd801604ea251c2c90b7909d61c09700841b1dec1fd84a3123a50620e6c1cd144505fe091817f041a09d2315c3330fad17b62e585ac841b083440e45df8f1a1f0c003425f87de0f24209887d030a048c164825e85df074c5f842e58a2a145c22b84df004d0b8e41382e30325097e433882703260bbc179826904be0b922cec3750b3916f61b991b912f107b61f58623291207b22ddc60d00bd16b63bc941d2b3d16761bf8c64847f4fc431287b10576185411f459781ca038c57c45918ebe0f4c04b452d8b2214b22c3c11d284514061ec83d715c107663bc81d888c3))) (q (ReplayFast.packedGroup 6 0x2c629d8173004a00c404083dd0ca218848fa838902fa201409994e501b6035c2e280af29ad02060b98025100a00c4010808101620f1c1b983f50cc221f444188272316229ca8281d71766181c07386350b82173c29786e083af20140b98031004202c4330887d104e541404083f5078e009412d81df0a82225a058c081100a1aaa040c08107ea14ec0188021078e225c0b9408181020e8c0b94081816205cc012803100421ec41f58a230172080401886290eae05cc01288050042062c29d837b0ba2020431b8cd9119a2344870815b11f21fdc06d87ab0ee6155491887070b7d02c60b980310042075c33080b11105075e0b981d7074700c401088050d0a33aa0ebc173004a0fac5118757006200840b985c50a7623fc31b41c786f65a4a0b9c805006200840e38b3b0012075c0be8ae32fae2cfc40c8173166d075e40281c7166a0fd459d800904b214ec58f96f50d5a220c59f88a703be142c31b41c7900a00c40108585038e075c25d97d70745075e2c281c7100a00c401082ad0745071e0188585100a112c010415586f617b2058c8a70e6d00c640280b102aa304c018868515f105560588805006205545fa8af9079e009404180e90e1230241fa86ed2dea0dcc5bc887b10fa21fc4418aad296e47b48c0885510ce1fdc4538757023a02bc3eb84b90ba2071c17a87af0eee169c0eb978c82ab02c4402803104b21c046fd8c0881f340dc2d3909b007a1cb4340909c816302c421c840102aa181c07c41558e322cfa058c0b1087200c40aa82590c8202e400481df0a161aac0cc84370a8315045d546ab80622cd4aba8ba882ab1aacbeb81548d5710042c287cf04b519063ef97d70012190234fcb5b0b9a1952058c439080202c406b800903be142ca6c40b188021a7c07497d701622ce234fc58500621b7c225467f807a1a0225dc02500622ce425d8ae289db13b45724655964a53845744619a9be2cba139c60704e517e61bd811d2e9116b607286fc865f17f41978af28b4307742a28516834f0e240d3457daece32ba2adc1d31e0d14de12596da83534a7c9fc81a884a75ed412945019fc23eac2c98fdc89df01a40af4473a81621ea236d29f27f2068a0bfc37b02fd114e90f901b00e606d212dc25b175105561c2815487472cec1d18b3e88972cec3808b34887f1de432a44338c3615f4239857887d30f1ca3343d78b96114a1cdc0090de90b9630c82e486e31f741b8418d8be6063201cd775007105f61ee87ba806f170401b405580aa05f21c2c025087d08260188cd48107138c041418d8bd60822096c18d025904560c6811486d30de42d64363857231d2181c4ef07de5f5216acc1f03a62fca114c1d306f208a2167c70101710aae68385a11a01070600181c084e71e4431a426385920d8ca28425b80621c045d74257a81e2f0211bc3c70865083ebeb806083fb1b0498841f3a9da035a0e4d44701ad0706a6f8c9a80370fd400d411fa9da02e2087c1b9021e047a0b4c73b0e86520a09fc55b217a2ff207cc53b01c65d4a04fd1010b264452032c56d055501660bb80b880571b0c12c400380060b7415a844a800700ac2e1800305f650840fe402b80060164a1083e8800700ac001966b284201949a3854503820da2032c02b0b820194b35800304ae50842fe85cd16b60c245b440658aaa096c30c8236805700ac316966b0006095c3f282dd284217f431988cd2302428c225809f08120b44a2f93f706b601942eb8633119a4614200846d2ab63cac37487150ee604f406d91db25761a7a04fc40129e2250c5ac839b15cd00aeb35805900062bdc58483d70c0e53c4167863315fa0f6c46782d1070a462c2fc95ff0f79000e2e89421013e00ac49e88cd0802181caad87750eee1dcc139813f027a233c23682570c5a1edc3f297db2a36061c27182dd089659d430c82d501f210240f193c30cd21aac10281dd21621b6400181f31731000e8518e41127a233c8c584010c0e556cbed86df0fde1d5c3ca820f2156000c18193c1240d03e68c58827194e2f0407c950904c6547a015c67f2842027c0b486df0802095c316802b2cd614040e4959b2146225c2eb85372f3919fea10867e8d57102410186688cff095cb358cb529c22f42299c2050cd1027e04f8257059f181c31988cf104e0164bed8bf9284253a45be409fa842095c02c966b18660b3c1fa809f1402226207cc6a7231646843a3918b07b2547c8d081c510e219fc36c80f88a13026403040358d861e3401a8b5487d3009421f8633004a23344679181104e1424a2f82d380120fa41698aee8a132c0c56e870515ed12fe260868c895b47e448f923c888b498cb9e443f8c12181457642aba73e15bc18d41fd804a002425f8aee8273120c8a3411f836a06e49479456821f515c025868c80cb2bbc4f98b5e80b304e42c2818b05ba112c08787491c86508402c80250d8646bc29d80d5095a14ca02cc5850d860c840cd82b9089a41e42a282b509c6508423a840d051a142407682a30556082c21f9055216a00a435584451112211c0fe806500b2047c8444509a12e463c7e285f3248e0a5407f8f1e821f0b742258509004a0ad43a1853b28420354299810f1f051b0e2c281768a5701ac049450985ba112c31682bb0a0359ac3f2443f8a8a1134a7582952eee4db212bc2dd0576112a09cc2dd0896) (q (ReplayFast.packedGroup 6 0xc68645538006348a2a0c00312c114ee0018b708a17000c5ab44f380062bc2276c00316e913ae0018b6689d3000c65544bb8006332225cc0031801117e0018cc08897000c659444980062c6a221c003190910de0018c64886b000c62d442f8006313a20fc00317e110560018c6c87d3000c63943a3800632221d0c00317410e6e0018bce8733000c5eb438580062f721b2c00317790d8e0018b8e8693000c6404335800631ea197c00319ed0c3e0018bb08613000c67d4303800633a2178c00318890bbe0018d5c85a7000c6aa42ab8006345214dc00319e109860018cba84b30f5448242578802210c48e88332ada06bc3b9830e846f08dc12b8259043240942c5910484b701dc03484d084b343a42c5901884af446410c90ec846f432480a90c6845303ac11342019e3e1a4c85141d78bb2189433641d18c4e471ca838260838307045c480bf1715070605d80bd189906660018c6d049e45ec1f441498d7a0524003417d814e034a0bbc003196635446a494ab19d100de34c803702ee117c247913282ef126cbcd4173800632ccaf98d0c8267000c17740f980065c92074c0030b3a34341bc8c7281cf000c67f96570fa9020e20d86eb010502de67182791a7d02361e383028107000c6088279187d02061f783d3082a51542f182f080ff3cd43de4075841200c6001807480574d8c0dc83ab2b85009600196f1000645e413c8d488043000c3e1401b90c62fe2004c44911f623f48c0886728f61f5a001c00301ce006c00481730042280400d817300120702010cb430dda2c8200dc00901062ed400480830a7613b2004c0210036009400485d10b86173412c80610c3220643af96dd164d0026004808c804b020c2e8832e8043039c00d802500620f1c3db802100a20e446cb91d310fa209c3618259017202dc384906103be02040a9807f00550206271802908ae1a0482b40318062006a012c02500360744018407f8332154a018c0830b860e6c12c80b90ba2077c34f4025804a096405c94ed0057006c0418725079e00ac2e883f5085e2b72015c08306c900962e1801b81ce00ac00d86090c66233c4139505231600948f48b6280570094041802b046e0c242fe402b81061ecc012c025005601fc3048633119a233c8c088272a0a5384018882080ff03a404180f92fae0e12015c025010600ac3048633119e236441387fd2a0a53840b98655073a2c8a015c083004a00ac03f853b0c6e233446c91810ffa198412b407f81062b9cb1a8654804b039c0418173004a182431988cf11b2209c3fe950501021952012c02502660fd438080b903be01fc2d9897880ff020c03f8aea826700940b98083026602e4a7689cb16f904ce4df88d10fee23348c080830caa0dec4c3870909c618b43db85850ef2112491e974f0eb61d84350853b0e2e1fc43e9889111da0d2437885dd213500960418025070a08dc57440f9810653c457340b7804a020c12c82d28107020c41180b6810702dc2e88083016e009401082b50402000c07c80d702fa326c29d8637119a233c46991812316203c0998d0f0c0e5ef43ab96431a0e06c406d90e1055504ce314817d053629c40ac940f09e63404097812881f3020c05b80250042161407c813302ed03e605b8003040203e429d862d0fca08a4683808704b503e605b80250042000c1f597d714461d5c0eb8383057213aa041c201016e000c041802500420ad419a85d101ce3054bed80f9183d0d2623a8545089a110c83640f987d62ac43848a2303da52dc2b880f8866b221405b4201816e174405b8201061316cc330429b81d65bf20e6c3eb039909ce5f680850ab50806073820084df5b1cab5964284b718b42c285dd08ba3d949b09148845302dc54a80248403080434280b68403008405b82b5040232d454e85d1045214ec31b88cd2302503c696825b1a9e438406d826f06c5096e05b85d10a7618dc46887f70422233c42a88cd23020dec1e780830ef2112491e94470f5a1d6c3b087170e360e8438e87d311d223b4378825b0df20decb4985670d9d096e0578270845302dc10085d1139630ca100c021016e009415a800301060fac3848a2303da187c3b181f10ba252dc2b885a7206e426c33f909c83af17443bc87ab11f6240c8c088b5114e48f456486370a3e107a0eac1d31e4502de05b800303aa2d3430380e706122d0a0eac1d5086a07540eb80b72c6a2d620ebc17303aa10d41fa80b7165e5bd443d8883230a460445394690a7602dc3b986370b82075c03082cd1b122c220ebc0b70b0a0a6a0eac53b04e602dc01082bb16c505ce15a802082670f740ea40b78006008405b8133056a020443d8883230a460445394690ee61de406b8a7103be0b3429d86370b82154cb97876904165bf40ac408187ea5bd40408418826702dc00480d707ea000c38087850c0a2d1a05bc0b72fae14ec1f58a230266035c0b985cd03be2d6a0b9c021016e0ad4beb853b00062d0c59281ed0c6e234c42882b91626074c11490350a8a2d6a099c75700062d0c01085c30ef250cc46887f70f560de415c8b12816f02dc073c2bb004102de5ae8335119e215400480d700062d0c01084e907420e6415a8b25017e039c05b8b1281cf0ae401040b186920262040c3c7164100c61598021810202c40b9880500620084aba8685176502060b980e90101) (ReplayFast.packedGroup 6 0x5f5c27383de89eb1744038836489cf1d3c05f80710c090f7e17981ab07be139c125805a89cf139c1e784f5290e016a27ad7d700e20e141e782c910a6216c45084f50bc60fec43843dfafae0aec2af42f3afae0bcc320865109d225d4415880f112a016a179c1912fae0bcc2d3845f12ea0d74306882b10522294434819f0eae1f2437284f485e75f5c179859d0e0a20ac40783df2a8210da1efd7d70b3a1c14415880f2fae167444a82b904110bce1ea97d703221d3c1ef82c906c2048c0c9882910d25aa4179455f8972181c2e885fd0c0a1a6412580bf079e520c94994b705920d843728757023a51fa0d5c1ab0abe0aec01897d70d46363c3bd8f3304111a8e32084db0cc106aea8d81ab0c6a00c432883730dfd06ae0d586a32a3618d437080310f4a1942351c7df0abf546c31943178156157a113c185078e089a171c0850785089e05d82e2839f0a3402d408f811e02440e78227062d165626c8594828b093cb33866082731a8c38381390e363d52082c145020a34da32dc65b30511d663f492d08ea31d441bd837908911d4621b83830b091d3e05f80bb07091d2e12e835d01762f4a0fac74903e915f61ae857d01762f2a3a4c70f009e4632050c21301411cde04487368e8f13ac15583730b651cde04384488e4b3e3493692a086bb02f405f814285230d741e3839d1c1e4114831887b0522502a390c363017a0d222f7c3870bdd1c768108f3902de443210fc21f1de23f3410b8fca843f087c77482191dcd087e112821e8e371c1c2408f628e3340d487a97331e5d1c1e3518139092e11fc7ab41398936126409c46fda22e447424d8f448d471a8cbb9849d090e4502068c0d11f7d1b2e25a93608cf7427478c816f201917a62f493a28c870e042f5cbeb08723152298c3810cf512c6334853087c30f8425845ab863a0b441ca414182823ce22c0c4832c5514ce193835f16850c161829108887f10f432144358f1a10fc00343d78bb648ba0a2c105028a30f20bac179201105ae365816b02ce05d4804416b9e2605ac77c43c58bd64e021d2c5eb26cd0e861bd97488717048c96b431187de0c42195c3f529610c661bd83188617008488f42c780964e0a0b1d6cb1971050e0a183a102c60c2c5bb8627058e2e641958ba307a6602409e8ae10e0e1d7c18c8b9f29da2e5c1fd877b0c550c663bc85cb07490b1e1fa816302860e841858b770c4e1f9c4248ba3173a182c8f4890b2302511c5cf94ed23c62e5a0b1c3a102c619142e0814306162ddc31392ab173e2b8452f87070ef22e5c20581b9027a0e942d5416382c62e642e0830b16ee0e84c04813d028650245cf81170e0e1de41d28ba282c7050c1d094090df9050e1d082c7173a151c0a192ab173d050e0a18b9902c6566cb80838115c10b1e0a18b9907420c2c5bb862704f22e4c20681b90cd604f45cd877115c1058e0b187dd0741058e0a18b9907ea0c2c5bb83a102c62e8cacd83c5172e2b841c0841710f64604a359469173e1dcc2ea8d8882c70e845ca861507ca1f2c06c92030eca2e740f382791726050c5cc8b9506162ddcb338b9715c255a45cf815b0a65050e1d08b9502862e5c3f18586828710d405a8b9e82630c841ed83d713ca050c0b1854d058e1d5c098831d06320e2c2c0470786f62b82185c30b15c11be6241848f22164b6c87f430b8dbe2e7c1d085d5061516ae3ee8ba286170c2c5cc83f307420e0437c959b1c52105c2d58b9e8df30e843ee86f88dfb1c045cf46f987422b8436f9409173d0c2e0d5843506162b8221ac67907410c2e5bb86df173d09c631287e30c261ea202dc2bb00b5091e1ea948b04e1082e0c5829d276a082a02dc05b00e21a64160869f07ba0b0c21a8693010a00c4104974303a63c1c123886501c63eb202dc2c10d3e0b0c21a830f07aa02ec3498383006208240e981230616064c19788292fae21a402d868486eb048c8f883748bf736d4a8692a2883b043420e8192896f0c3c21a8693010a00c4104812306ee0f0e7f58f0b040e53ca03ac29f00e90ab625b80bb1759092678b8f8901f63ef2038c5fb00e1091e020803f3029070e183846c82ab039421a40b18d26465c35540718df20aec160824901ae02c41569379080e06e42f391f5014603cc0388dc50386047412386ab0b4e1a7c0aa84ba848f465c10486930d0a0f3c2e5877906f61d7c00441558ebe0552058c3dd080e035c0c482472dbe17d42f391f526f6011c11380a501620f0a123c157048d1be612485de86eb0b24091970c80b71d7c02d40e981d21bd41ba80310b0903a637c803101d11be615c82bf0606465c22546f587020dec378c0310ab514ce20487870a650046a7685d50e95000e00180108bbf000c2ef430180060c0221dc00308751bb600194b28dd7000cb0446e180065722361c0032b691af60018d3a8d5b000c58346ab80062cb234fc003192d1a660018c108d27000c59e4685800633fa340c0031ac519fe0018be48cc3000c670465580062f1a328c0031a0919060018d388c6f000c6994635800634aa319c0031a7918b60018d588c3f000c5f0461980063592304c0031871181e0018b848c0b000c61f45fd800630a22e8c0031839173e0018c308b9b000c5b045c5800635422e1c0031a9116ce0018d428b4f000c651459d8006346a2c2c0031695159e0018d1e8ab7))))) (q (q (q (ReplayFast.packedGroup 6 0x1dcc01d8941027a116c0d642e384ba0bbc30e81890802508468b970b1a8a0f749fa94172b8a047400180a706f65d246ad86250aaa199a0c6c3eb0f623cac09e861d0312000cb65924501ae0444312855500761e1c30087dd03190b266678c630562327214ec2d323021044a3487730ef21dec05c81110c4a15542ea803b2af2056c61a42918dbe32e2147c2b519e505ae0b5800284d30dac680425f84be0df41bb855a84bf0fa41b98436847f302c61a886317f507de3a5950e82630e640988bd90fba07dc5bf8aeb047e1b7c5ea423fa8120e62105d40903d907de1cc813117b21f741cc813117b251241cc862702622f6430a864d028607dc06a874b1f2107de2a3839882630e64308823f17aa2bac12f8b7f03ee2f241348bb707b660249f8806f080e00041058bab07fe567c48f886f23f21fdc3f182c10b0e04c4088420b84160a74ac4800e84d32bac0fb8bc90732097c5bf9809027a08fc18c8bd484bf08fc5ea86df15d508fe0fb8bc90cf20e620fbc23f03ee04443db91b115d60d9c195423f83ee1dec08841f7ac922dfc0fb87b707322bac0ad91b107020cac3b985d52e5d07de5538bd4822318dc0888d35289207dc69281111a6a32a415d97d719b6218c697411183ee34940888bc300e2308c11f91791a5e0aec26d8cda847f04445e18ca903ee34940388c230576525466d411187b207dc692823f1a5e553c415885902220aec66d411183ee349408882c1195108fe11f8c230c1e07dc69291e52b1a10e44198cdb104e0acca668ca8847f18dc31388490baa07b20fbc3f503ee097c61141f783ee34d411f86370c4e0f342088de7082e21ec8c094470ce634c211fc1f71a6a34bc47a8ca907ea08fc1bf82bf18d108fe30583cd082e35d443e8bc32842462c8f48d02822f08fc08b41f78c6e07dca248ca883ef0a3c1348bc30176232c68181f716a10a3e3ee863684d310446f38637290628bc611873b0db5097e21c8cdb07ea56348c2887b2dea0ad4654420d96b63494a8d8c2a83df605c22c41ed8f1a50f400341db8126026c03684cc838f08640ed8269108223c45344075838e1a4c1e9807506f60c3c0f683032e161c0443d887d061223e48c586290aaa47a42f09653065619843b990e102b6036c40d85bf0536116c29c852883db01c40e3c05b0d3228a418141458062051432a8651038e142a0a2c1450363015c3db87e501d200c437f4145828a06c40188057281e247441395810582169a0d8c1b10289071e14f8056828b00c41b2814507f6071c27987d706661d7c02b41c780620d941e980568363529402b40e78fba36ba02bc05701ce00c40d5c0032fae173428596350b0906660cc855b07960d920ccc3c707a20e6a0a2c77b0ca904ae2d996530c6d049607180e50d3103ee15f80d481f303541b78f7c81cf039c2e296670c65039e161863301f20aec3bd80e681f30e8c31985c50062154c1e3965106210236b8080b880af08340e381ab01f606643118057024a1d5c12f812a80af023437882dd03da18d41b085cf08960fac1c8805706060ae40b983e91f92021407692c51e45015e02b8634811b05141b98031072203e404683231f6102361fa89791102203c43d886b07d6288c3ab808d023a212c057810302ce1dec46340f987ea25e4440880f06e600c407c84e92e021af40d886372b26077c3204145806217442d3865106ce587c43d91812a0605120ccc0fb041a071c0188199051e07bc14782910caa13a405d81f68523599c147c0310c6a112c1cd855b05920f3c05d812306ea05cc15c830307ee0f7a0ccc031033218d41cd855b06c2048c15f838d05c60fa20ccc031033207beb338650833300c41b982bf056a0e34b0e84b703de0a3c396829103310a3e30d851884bf188c09294b723da177c2b8819c8257173c2fe86e1296e00c408e85d10ca646dc4bc40fb841a071c0d580fb0e1604ac556825f0abe00c42e8425f8e1604ac55680db05ba1d5ca5b84e7023a173c04685fc825700c41c882bf056a039425b40fb841a071c0d584a300621bac1c880fb0dd600c41c88e0f097a021c785809b057208cc822812b0896169c274869f0d8603e4209828f08e504ae018812b0c6a0e6c2ad830307ee0b241ea812307bd04ae37580310722383c361956510f6460409585d106ca051405d803f1ef904ae361812b0caa02ec1de412b8256097c18744bd873216cc180863704be098207dc4bd1e1603ec07f8f7d20b6151406a44bd8062036c03d85e307860a5408e90ef097a131c3c585de8bc711d406d82130daa08ec119905f205e411433e86a50d9e1a6c474906311161cbc98a90ef20ae113406a44a3a9861d5c251855f81b600c4273c0e9296e0e4427380b900421e342b885cb2235139ea818328828b177c0a98144894712e42e785fd0dc20f24a5b8031023a128c2e8436f86ba1d3c22f42f38896170c431830284df18a4494420d838e18cc2e283670062154c1e396530b89071e0d5820d0fbe18cc17880710cfe1dec1b783fb0062154c09183d10592297c30c87d7123a247c41388670422071c0ca8680841b06ac179820d05e1071e2a981c704de0bba1efc1850176092c416420d8c6600c42a980710cfe061416084bb0576083434242f380620b040d582f309ce0f7c2fe80710ca9139e25c807102850f7e0d582f309ea) (q (ReplayFast.packedGroup 6 0x37e4178917018e472409840cb858209848cb805a818f032c06f87e30196037c0a780c722f22c9c09b8403282e0f74310842b0b0e5c6c0e18b452e562c520a7c0c70c42032c06f814f0fda1b7c06b414f81960b0c06580712842305c063917917f6026cb968272826f031c06f81ed0257189433940df81960b0c063833509d6021404d8031060218848bc846d1e0e074c13040cb80762d6c06580d701be50840888a5f1a0d037e01d85b301be189c06580d716b619c4165840b07d6341c0dc8d45027a0c6206fc03b01b220e44918c2b08020724065c03b018e032c01d85b30c4a031c0c485b10002465c671826d0baa48c461584df041a038ca1887731282533c17e815d243a1d242cf87e881b300ec1668c2a819745e465640c78076036469f80c7007609e467140c781b2032c01d8d3f0312037c6569449018e3514615860b059a20cc8c5803b1a8a47a4000820d024346bc68340df8076036469f80df023230aa06fc03b1a7e032c37989131a890366065807127ea02bc15d82c1047e036406f8cec81b301c415d82c1087208fa065c03b0b66016c01d85b300e21824169830101c20b0c160833504c2074c05f83cf049609acafe88528153546c1458110807700ecbf880a88077032c09080a92d22302c15c80cb01b204c409080a92d22302c01d8bfb029e056427888f5186a2c045f6808516022fb41be812b0a8e00ec5fd84110ef204dc60b8397292607520acc41116020ae45f6809b010a0df477583970ef204da0a7c3f501960484054803b17f65bd443d91810fb22204407812b11ea30d42a3969118162c04291852505722fb404d808529de3d847a980af0e7e1ce495d8515273e1c62090d6490151036606580a900760fd430791752c922fea065c0a90076032cb488c91081a04ac313841103721dec3bc811102b602e2065c0a907ea5bd4208887b2302032c55380b8819753b4a0781108153036401d91bf07ea104420c887b230a4604a2380b92b8e599c61d94ed022100ee01d80d9051e036401d80a9087230ea054c0d9007604ac0548d57019604c4063827919e5032e06c803b01520b6c6ab40a981b200ec8bc82b523625a3c679403b819604c48bc812b0822032c09883e70076000c054809b0242318c1be8085029e592460b414f8ce20e347854121819604c455381368153032c09882130152048412881108243000c1b396548153032c0988003079a02a408883672ca502a601d825d025602a4164866f182d032e1e683f508320fd4095841110f621f48c09447108602e202fc38703c100ee01d83c701b20fd402f897910f6461406582cd1875032e1e3803b00be1ed415a96911815017e58082b51ade2cda01dc0d907ea04ac0908b6912f221ec01d813101525044088403b87ea25e443d837302560f1c208805f077a16ec301829d015e0cac2a3870d0ee64ce406582750172056401d412188220b3c000812b0c4e062c1fa86110aaa180409085d507ce55bc0a7819d065104868ee813081b303641e58131078e0f2409594490fba327459383812d61036609587dd119604aca2480d902420fd48d384171102203c43d918500060b3461a8bfb047e550415c8bec81b30484095861528921f7406c854728f2104405c818d0e0225cc60b4121825604848f695030cbe04440f6877b000e16c4a24950323da189c0c586150f620c8c0699363014e16ba090c12b05360adc06a81f702410adea24812a855746bc088429b8256151c09586270c2a4a62127c7790171067630b86270aaa17540e88849033a0eac8bb95c282570fd420880310e8e13ac18083c712f221ec8c082b70e020aac31686290256093c0ad90e105361f5c2bd831f0ee653f215bc30109d60fd44bc887b230a0b3430442ab882200c415583972e1621ec8c0824f05720a6a09bc2dd0602185c1f181890002104405c8625026e17542aa862e856350f40b0878d270e40aa0f1c2b122ce078c8b542b185621e543d09164856345a43cb916083c71e6c8b1418d995a32743808cb882330ac405b818d0182138c00181190c4a15542ea9579104a078a158c0b7031a030427187e309b60ac400181190c4a175412b8da902610ac665e8291856633ca0f1c7e1119636a4098860d27d6512464e41198dbe0184a248290816f138c05b81112a36000a05bc1e309c60a340018119016d078e0c680c1035a21ec0f18ce30cca32443b5963d0262333c62b8251826e17ba0f1c18d018206b443d88250002138c12882b11a0e32b40f191af18de000c04d96aa85630004b1e9659059204c40f18189235e312a128c18d018206b443d970b195a06340d6882512ea04c40c4800109c6000c43d970b04a20ac463783e706f2110417041ad880246148c08f2b0fae517c09e8773007602e20c6c0c104c20c040c685b3078e35bc15a829a831b0c046fd82ef0c1647a4485918524860acc14d40c1835a20cc43e80c106025c2c921805b0b6503060c681310e0a20ac42c80c1035a20cc795813d123a1004a2f87d70ee61dec01d811100c202e414591952486344c3728cef0cba0adc63c418d835a20cc795813d10fa2474271840106120634171430988c21f5c2ab80d6835b097441387050262138c8c59481059a461443d82e3035a138c191854b0a6a56f20d6c2cd104e1c14098883912461004a2f87d701ae) (ReplayFast.packedGroup 6 0x3061f587b700ae188c060815702a2069a060c0c107d61c2405b80c703f203b403380cb0f8a00ecaa285dd2e25032e3db8057081657ba063c7b726ee015a060c3eb14461edc02b818b0f6243840ad86290aaa48c40ef80cb09ba15c40e6884b02521e1ca5f8388816f00c42c285cd03561c040f940a980b6465c25c40978936120c882407f8ba600ee03f803b015202dc68385b3107a35140608813012d03063a1803b015216cc05b8d07107a351403f8097007602a42d980b71a0e20f46a2807f0c22031c09880c1015e542441281ad24ea30aa060c03b015201fc060832d0b650306054803b0b6602dc683883d1a8a031c09886e52bc20424656870d1a7d01fe01d80a9016e341c2d9807f107a351203fc0a90076030465685b30baa35045ad80c7016e341c03f87570c2204c42b495e12b02000436f8d3f0dca209461585472a5646043139447281e47ac088819b01be180426f81190a2a15bc06c4119aa5a5c5206fc55d09f1036617c933908ae1092060c0a9007616cc2ea8d4116b602dc68380010dbe30ac0c580c1015200ec2d985d51a82031c5ad81312892351430783d90b8202dc683807f0eae18440c2891d123e24844918827231608443fc954f032e5424a8f8d3f023a02bc3728547056a55fc28b8ce318de135c072871f044214b443b40c1a88e503c15591ea816f00ec05485b3018e04c405b85c10baa2d6c6a0877902fe04f40a581470222255c61540b7815200ec2d980c11a8a02dc313807f0eae00ec05485b30c22031c09881850fba559c32387c71a7e554c29786e527fa183426c8558816f02a401d80c7026203046a2807f0eae30ac05b8d3f239e32b405d83d10b66036441988270326047498385f1100103063af807e812f031c098860f00fe1d5c01d80a90b6618440c28d3f2aa60a6426c882b105e1794452854d28ba165203fc0a9007601fc6a287b10b66184404b818b0c4e03042ea85550c02032c08c94b51a0e037c5ad41198aaa17543b683e50f061c3c27f843281bf025c060803b015216cc2ea80cb0222031c09883d107f618aa065c15b21c215cc403972e80130dec2e5877900110306054803b1a822d6c2e58779018e04c40608d0707a2048c1bd8008818302a401d807f1a8a1db484f80a9007601fc6a28d410b661f7401d80a90b662d6c2e0807f1a8a1de404b8627018e04c44658d0702fe04f40a5872b0221025e054803b0b6630ac04b85d501822d6a04bc03b015201fc6a285b30fba00ec054807f1a8a30ac05b8d3f080216cc06381310e2232b41ea80bb01b220cc41c88271246064c08e8097288e350204bc6250aaa28fc283878a80ff032c01d80a90b6601fc0958d4080ff031c09880a92342242c8c080010c1e0f6401d807f012e567c0888c2b19c6062c5ad96dd053e048465640cb8076031c054955304aa04c2060c6df1a8102d620386272a464fc4c0487e30576161c99540a9819602d42bf80cb016a045c05480c7026203046ab870501bd030605480c70262542416081f6816b032c09b9449018e04c405480b5019604dc8ca86e5023204b40608c9d2fae25d465b412d87aa02ec1e09486823304b406080b5018e04c40a6814f02460464688414f8152031c098819504b233b41598cb6829b04dc06587e1025a030405a80a9018e04c4388814d0802053c09186df1a25053e063813104b232741d08cb8829b032c3f091950f62189451f84fb2a4248c209bc12d0152031c09881370682048c12c8cbd052204b405480c7026204dc1a093eb0c1a355c1bd8123016a032c1fe974904e2356a09bc0c11a2e02d406580e3018e04c4a18877904ae344a096c0b501822d1406381310006032c3f197d70a8e2da451f8dd300c1037e1608cbc818302d40608587018e04c40f280cb0fc204646ab80cb0fc22da436f812b1ab5030605a80a90196031c098811101be0474b5f812d0fc20302096c20b0195037e0f680b50222032c0638131231a1db412b80c1aa362da205acb010152031c09880b518760d0460b80cb0fc6502409b40b581961f8405a88cb182d02d606587e1160202a4063813107a24fac091860d032630d438880bb17f502a606580c1015257e408b8c17019602a43f088ca8153032c3f180cb281202d4060812d0152305c06f81378b0e0ac2054c0df018220948c288270196031c09896cb04ae02a4689412d816a037c06088271a2e02a461d40b581961f8c06588250182037cc04813d105e245c4148211116a46040638131025a1704a0481ed00c202d4be485870ef2345c003859904420d342a791a12a3e48f4acf90550eba1b64354883a825b032c31388490582031c0fb855081bf032c001857f104a46141668b008183031c09895dd01be032c063813107a220a44348825230a04b48ca821b28925f5c3ab82c300060dec09182f5098a04dc060873b01cd030606081d302c62fea060cc4b18ee03045f641378196512410d85712fae031c0fb80d51ee904b606586110fc6031c0988829042220948c28b6902460dec096862730125b3c325412d98762da406587e32d9650246ad40df81be044406587e305ba20a44348211104a21ac06381310c2204dc0018123033e274c3ab821b1ab618942ea870f0aaa46343a481f50d1e29742db813b0cb2078c963812c826f1f8cbeb85470afe28fc61d814d1ab5))) (q (ReplayFast.packedGroup 6 0x16c1e991f7015e58fc42b875f298100ce010811d026a04bc01982c3022e0b7401080b50ea2113416083dd0c4206a4038805b2fd20ecc054805307fa038406b807b037e4cf403696c91f663eb47d78fb5028e1a2401e81ed0d62222492a81e481af11342a2974901ae175c19b40338586089404d82c1004201c402d82bb0152038407a8ee48043045c16e80b505820aec16180210852109c3a184210e7202c401993430292097417292370002137408a40338ea200cc123c09b044a3c2a019c7c52bea5b1c26f95ef052a10fc067402182ba045c16e805b016a0b04161825706c610bc22482530c1e092c05d82470dca008412e82c306c60b0421780bb022e0574ac08021105e245c30783d3016a0aec01997b5250205547d2425da68657d212bc257022e0b7416082c303a61aac042825d0292160c78f425d8582050c08b86ab010a048c77b811702ba0b040a186ab068220bc48b80b52fae485c16183d3052a00cc04d425782ba045c1e982dd00b602d416082bb0586095ca49903504ba3c1c103809b29e65b1c99490ce84bb0404135836304ba10ba135c0850d5613cc12ed63f2c2e560212bc11705ba02d416082c30a8a026c112972d1e0d094e1b181230891089604480870891045e018805b058610dc2c28085012e045c1b280e1248620dc407825482bb0b0405a97d7058612ec1d1805b09da02140ae807105e20384018855303a60f3cb6981030ff658fa0aec4ed0cfe02ec1354117812e13d205ac0b5022e016a05ac2c1016a05741ae86f682bb094c018805b07ba01c405a82c105760b0cba1853501ca057407a83fd1f5a3edc5248e590e8202fc7dd8225085d095608180af2fd1094e129800305820aec03893f52c2602d4161853501ca095c7db8549010d094e00182c305824fd415d8071016a0e7c5f48bf506e2550460997571015045e13c80b4820f02bc083878f101102d615d80b500e203d412a80e500060b041618117010a095c22f82530c09095e12b93f484a7525412a4117989a52545f740b58006095416082c301aa02d462681c1069252545f786270cd6094a05ac2c3058209540728003010a09b43f180b5057603d408b813f0dba14bc09580031dca2954103825d09de0efa08bc0b5057603d416080d50eaa095205ac2c104aa000c1369809027a1f8c04280e504de02d44158829101e0844085852f0c9e170411040b58582045c66181430fc6000c1a08c9f281202d2137c2c104aa000c13680850c4e0394125826f02162174404426f8cd604aa136c45f06de0e14135c3d5012e048c0e9853704b1098606e8f0e84bb525465f425585820aec161805b18b209545d6807127ea303407a80e30252021412bc1651dc909560c882c10576048406a84f700b5094e04d80871dbd039e2ec80e684a3110c714841e847f150c923422d849e001a10dc0dd20f90836308867484170fa4a7682ce83f30ad409241f7ab8e181a0f9c4750d9d07b623a931c83cb11d4231403b892600ea0f1c49500750786248803a8113022401d41d58a7a00ea0e8c48f0075073e246803a839b126401d41c98b9200ea0e1c5c7007506ae244803a834f121c01d419f890a00ea0cec4830075066e240803a832f11fc01d419588fa00ea0c9c47b0075063623c803a831711dc01d4185893a00ea0bcc49b007505c624b803a82c71b3401d415d80e202a20acc13503a1055e1f1868680bb0f6402e40338a8a00ca0a9c37d06e60d9c62f414f864e14cc589414da6c25f3c01b414b8d1e18fa0a4c0170b7904e6245803a821f043c38e41379e2a423407f8fba826305246cf412d81c603945f44087810e00ea095c539007504a600182bb22f201c40948af7232e2be2094c7e30006151c32781290bb600ea094c53901c6000c03882bb0fc6151c1164121855a0d746494119a04a44640b78f3c80f31b1403c8625241d03f67ca80fd2daa3dca088c0692d4e475c0af410f821e05e435a4037806e135401d410f9eb605c478040dd88ba00ea03ac0750d09025e018809701ba154c16184372fae167405e860d0a6a043c6fd85a6821f5bcca6640dd806203742d382c1012d037601880dd04125604125885d104903760e78097806206440cc855b012e17440749718812f00c42ad8191028a2a8ca768566804300ec043825d0062064409180211dee4d0c76f402184a63dd417f92f8801f0aec08c800f0c4e0444010400f8232025c281850f0e1a10348c781b91406003c0028564812f046404b803b0a8a048408780dd0041043e206810e8043015c3db80208243046415c8097007615142068395021f01c415a800f021d008607480208233025c01d8153008e5b1a007d5a1001e033a088c0310721025e23a82bb0572026c08483950242025c23a8111023203b491382b905760e54084809b0dfa04a43f287b700ad04a6314840d0c26168c324409785720aec1ca810908ea026c04b81218a8e1d0c39b8f4482330ae415d839502121e3408c85470e860c2a08cc2bb057211d404d811101da487c0848395012f025c39f8f450df2445a04bc58f0b02025c8804111881a09bc8e380570f6e0aec15c80e9004200c41c7402180421df2084c10907060dfc1b68b4e821314c479340fd81fe03f4770408b811600ea06fc4d3027200ea06cc077271d032e1b287010735031e268889b0075) (q (ReplayFast.packedGroup 6 0x21478581bf272201a40db86290bbd035e0378437069201c41f4841507de162402b406f800601c412f802b00de035c7858085041610da06bc1bf29ca4e42037c071072d00ae06b91770056189c30b899700de01c416280eb0941035e06b861d05d1035e03882c5081a035c0d180eb01da12820d1d18f036a179c0d1898d218509ae03888748057185c313802a82b3158c0ac4269872e0d42131c26300d226349c891bc84c7189c9b181b900ce0eac962417b82f6032a12ec06d25f109667d9803b1dc9095612a906c84af01fc2cb4195832a44ac7a481a72241065612b803b032a44fa12bcf53031a3d6a12acf11032a41ea129cf0d033a41aa126c5230e25092e31f857503cb195c0f28015243908fe2d58396844f3a8c0bc8eb4844308847a29117033a05e488592db2239089678681cf1e2908867a290ff03a2445a104c1d120e107ee07b920d06a107dea16935d2036476a0f9d0171e0a085c80e41ed8e7e037a0f2c65908aa13820edc4a70ade07bc238414387960f240a1412f825e3c420e9cf13033e3c3a0d6d16102f2454a09acf15026a3c4a0d4d05920ae064c82f417b8246025a0a2c0dd0392166a065c14500660e6c018836501965c2c30f887b230a53b40fb40818ebe02020bbc75f0bd905cea41817702f61f7c07491ed015e00c4a4187df05720e5cb948173145e04ca0bdc177290600c4104869f0d321f7c18185ff0d2505de31180311bf203a415a82090d32320c1814169a8422bea056c5430bb611341d384cd006e01b40488389004e491c05580ac82ab0fd443d887d2302209c8c594690fb21e0435387172342547cac0852681f7037484440f98a3e14847ea40f18a6a170a06bc0190a95025600c809501ae02f429a80fb1f05035e07485c3012a00c415c832f07e216741e5841310fa089c06b409580660064001803104be0e5c82d80030062097c1cb80f9012a1edcb3b409580ae14d404a85c2803300cc2a48545003205540b4803101e2000a06bc0d70b8505562a4803100321514001825f02ee03e415a817b1efa5a6c1a5827f250217ec0aa8fb082f712dc0018721010a3c2c9948dc682ef00642a48031072d00662a4854504261b5415f803302f603541b7803100321edc02b80e90642000c7c380f90e5e1cec12182311f163e2476f8f7b0d4219dc03e8115822a07ea00cc2bf0a92151401982b902ee03a400c417b80660afc2a4854501d200c40bd81690572006600c9669065e23d4342401988be169c25d869f0c1600620bdc2b905e5057618180f384f2170a078c6f5072e59da007c0a301e6003c078414f829e0574633836118c105761af8268826b0784786412fa11a078c8364117822e3c3478a81931e1d04b609580dd20f504a63a9878880eb01d41044117822e41c40ca907e822f06ac0f1906a818f012c0634115908e239c0f940d78022035c1e6841101d20ad4198832e81af004402b8095882200c42ce843b2e1621ec8c294ed0c0a490c15a832e8023117c30880110fba0bec264800304ea32fc31285d501ae01fc04380951ec90046001849f1986117c30883f508220e04b808417197e21ec43e81ad10862ff40a194210d7e01fc00840e785be039c88185932235039e2c5830481c33c2c82e816f2005035e2a480e6816b1524b02823f089a176c39a833b00b7076c01b4033816a00842a386130fc6016c3268033004202d4beb86250dbe018202dc05b016a00842bf82bb0b2d00ce01980b5004215fc16082bb01c2508406b40e180b602d4010857f0576165c161812d010a151c3f182c10c9e0f1478f809b052a130490440d797ee465c60240a9849a040a02dc0b5004215fc15d829680a74e7c9c68289240900ce02980b50042151c3f197d700b60d6c138864f00c2038c2e080330252505c0a3950b023a2afa019c0b500421f8c2a3864f0bb602d401086130a8e1f8c02d864d0bee0b0c15d82c10afe014c16e827101c603d4beb8061078a25441c984230066144428b84572f6a033c00e80a5243e057c944812b0a0100ce161809b058202d401087e30a8e0b74a4982710c9e00ccbeb873501ae031c2b7856d0a1a02a206bc09b05ba11ac90f87e92f6a0524054c75f0e49016e05a80210afe0aec07a82c305760b0405a802100a6038cbeb805b00c200cc2a387e304c6035c07080a9161a0dec08a40a98dde0ff405481290bf2505a054c0a915be04567e885cb0256176c7e940e1988e312458583fd0806051ca46838b0285035e010805301c61f8c1bc8fd881530dec1bc8b0d16161bbc56f405b816a09c4010405380660b0c05a82c10042151c16e94930afe1f8cbeb82bb04e2193c03080f50b82014c3af805b17ce0da45fa405b83a6465c5f44053a06a433c01ecf0701fe3eb2019c0b5004215fcbeb803316120aec05a97d7004215fc2d680f505860b042a382dd292609c47d68061007a074ca4a8c5c807b14fc64c4033858602d416080210a8e0b74a49857f2fae0aec0198c0305aa03d42d68fac806700f416180b5058200842bf97d7057616b4019827100c100ce0a3950b106620d4413821100662e442e58220807b02d401085470afe1f8cbeb82bb04e2193c2d680612a1620dc40782550bb6021a019c12304b23144042837702f5008605a80210c424dec1608021022e02d4161815d023a00cc22486ab03a6) (ReplayFast.packedGroup 6 0x63e02685150a261cc42f98070814706540518195031e3d2c0c58f54833303842b5814c83271cfc3a0808c831f06540ce81d1224506367d98fb903c23eea0c0c04500da54c2053c0cf01aa029cb6c4139827205c40c04139831a065c09c9124831b44b40c69140830305dc0cf81e1224105b6055816d012e0034202417f809a063c8e8417b814a20520bbc1772256448c0cd913282ef05dc89f8193229905de0c581cf228d00260ed800882eb1ccc004402b80560022029c053001102d605a8008815b02b40044173886200220b6c20d001101e603c800882cf075c0044111822200220aec1ef0011056e0fa800882b30f5c00441558d0600220a9c3c50011053e2f4800882930e94004413b8cd60022099c6bf0011049611e8008823f212400441158cda0022016c02d0011044e1968008820728fc004410192820022079c6e3001103c6120800881df463400440edb0320022075d1c7001103a6a04800881cf4d8c00440e1a556002206dc1bb0011035e93a800881974a6c00440c9a4120022062c6250011030631d8008817b18e400440bb8baa002205bc5db001102c62ec80088157184400440a98fba0022052c627001102763f18008812b151c00440918a860022046c64f0011020e326800880fb192c00440758c920022038c647001101be322800880d318f400440578c2e0022027c615001101363098008808f1de4038404180da4e3a01ec0b902c21e340734031a8920022014c0690105009611b8223042a4072010c00b2705002601080250052090c014800901d200c401e8fb08063002401482b9024900a601280290c3a0024018805701d20e5c1238041008e15542eb84af08ce21948178fb103f204ca023c00901d2015c014861d004a00c41cb82470082173c2e883c701190106103804100de02e2020c5550bae12bc43280e31f610096004803100ae03a40128397048e3c2c00c808520b610dc1f4841f01fe0f1c1f98da704a221ec2eb918503660382012c025001200f615c80f4804b010401480090062015c074807d010e006436a813705720afc0128075008e00f407f905b212208c4457403d84263ec47db8fbf072208c411c803d0d420c847d7867d0229011e3968fc500120492020c029001200c40748f0b1dca08c415c82bf1e12009403a82931e321cb478f40298062015c065819902f602541cb80290082011c026804f057e4d0a027c397218614bc00c86e7046208e439d872f010e107478a8f0704923c6478480bd038d0136018802900ae00240bd8095072e02940204047812a00c412183968083011c00c8ff1008203fc0808fa51eea0afc9474029806202541cb805702f6032c004800d001600a4026801901223fc477b80ff013a3e92026c0570012032c0188095072e00a40bd8047810e01061218ef6805300a410980470082013c02680a90032021c76f8f0d1e0e02f405d868923e654ea054c041008e002c00690c3013b0ae4077409580ae05ec0748feb012a011c0208f7d1e16021c080801920b50256018800901d2015c0bd8feb0292066408990032cee027404a80b9028e09d42e740958196077c04a409d810e2c3a004c0090361020606e80b880df13bc0a3900280af008404e86ad0012015c28585cd00de1aac01885850dda0202037c09d0d5a002402b85cd0a16000c271854100de00c4279858502aa0e7204ec021013a13b4b2485cc813b000cbeb966b01d2173404e884d01721a4c0ef82b9072e091a052d2630275020e77c844701c101ee039922080d301ec070816d02e90096a5b83eb006203a40418ab10e12288c0b985710aee0a3401280f5024a02c40348fb11f724cec16287a704b1020e1f587b700ae47b43118189064657140528083051a02a40b9408381d2020c17940a98e06102416c81e703e25a92051c1cd032e04e47a34097812e028c75381851afd028e0e681711b0d025e1138d82811f40042cd400980660022034c52f0032021caea4009816e03a420580c900d2032c0bd8097006253b405c85cb0ef205fc09e81b9036a17cc06d808f0032025492387c5015e1c2400480a8811f114c2ee821a80d3032406280ed016e0324034807f2842156c3f285c50ebe53b405c85dd0ef245943ac916280d303c4a10855b018a1b5403487e50b8a1d7c051808f1eda035c3ac97050171028e00c80c5016e03a405190e1017205dc15c83028147028c07580ab0606491c0794069818201a406240f1a842031400480ed818201a615c815c8013031405b80870daa01ec2ad85c500d21d7c06b80b90632059c00440d78fca0064314815b0bae206c01b928b089a03c48ae40c9816e55a408f40c5816e03a4007817b006253b41cb80b907860214ab483e8816f1734018809d29da14ea04ec7010b0901c61fa917d28d100ae30885db0ade15742b6977c801f003c018802a80df01c405b85cd09da0ad4b488692805700ac038800f01d20e5c0609676801f00ac8bc80710c42003c0d288c927e6031413282c4801f00ac31383ab0376548c03780c90cbe003a037c02b0a8e00ac9b783ab02b21e4c36d402ba84200aa034c3c707a61712015c003005601a403780870c4e19aa037c2630c4e01c4057806f0816471c0dc809d01b604f42e08103101a0844135818080df0e347858153029d01a6038802b0006097c037838d01ae)))) (q (q (ReplayFast.packedGroup 6 0x84c25a84a70162483403780b900a601f4216802b273a003c32b865b00f6483c12d83550212050404580ff010a07647eb408b8ef23d0a03ec01f0122084c253806f00a617cc14481c080570244015842c80df0a0413f842c80570124053401f842602fc00f80650022053200fc01f01ca02fc10990cb0179007e07292bb042601f49539835003e026c050839502ee03a420580f5043e165c0b1808b00221c6429180c31ecd007e03e80bf01ca00ac06292bb009a084c04d80a101b64aec037801e80fb084c04d80bf01ca00ac01b80c5009a049403e40e9881205da015d2bb04264d84a16901b0066019405c81a31e4a00ac2c681e1030a3d3a072c7412f9e0314026819a817f084c96d80be81b710a404140c38e5a007a05fc011042602fc061869d273a019408940c3a576084c0c082bc817f084c0c092bb2a6604ac38c40a38b52058204ac4cf0145014607181c6807702ac032807080573c940f9858d1ed243ec10b90e28037013403a401982960682008c019012a000c04380190e8200cc3a1801b01364b2411d82b90f7e00ac00880a5015601f2015c011014a00640d381b701d6036cc1a88d5076a102c18a80510351006e3a18f1e802300cc00d80bf0021006e015801b00321d0401d40bf85720192057c0ef25160402015c019012a006c00180af0056019405f874301d102fe05c856b039204e484c402b812a006439e814b270600ac074816a815f0ae4008401b8022006415c809a802300cc04a80c3015e3024616801b0032025400180c3015e3024616851d010e004402b852f020e0ba2057c0c3003202540018087002214bc07681c701ca074412b841b00ae220443f880f042204340c180af017e04749c98bf481db025400c8003010e14bc085880f110236b2061c401012a000c00c80870a5e5a02008c033003202540018087018603d412b80ed00de3c7c061809501ea006412b80ed00de049c7c880c3012a000c0e8851d0032026c04a873b259208ec15f977106ba0042076c019012a000c0438f130136049c7c2872f04660afc28d8120818703d404a80030032067c0438dbf1b7a3b940ad80c326c201b497b800d031a0c4c076419f83b6025400180190a5e021c0cf809b057e28f409f41db81ea02540018019010e3dc40938ee4833f006404a8003010e03d477680f5003202540018087033e1d04778419f80320254001808701ea067c777806f1de9008601b802101bd075e2908fa883a7000c05b811e83a30e0428e41c58a463f3a0d7c51f0a4a3f42082c535020901de03c920f00ee0d620c3c1fd10ca037a02ec60f07b2061c3bc84011ba6517ca18891d1246209c0e2883900ba06ba0d1cf25034606140f941c781ca30320e0c04d0a2a1ce404141bb8d1a01d20bac17501bd06e605182c701bd06d6074874301c105760ae825483671e3435d8789081216920d8c78d0d761e243a9834e825f015c0994117825e045c11241ab814a1caa0d3c04506a50696203816083473c0c77e81e11e0902f605d8037012202ec01d4099818a02c4038408985a2241ca4f96b280cb02ec05b809900ca001c04380890ef22c62032c065016e026c05d80bc822f04bc0bc8208817b4bc49538116813302dc05d809b00ca068c78680bd0131068e05b809b00ca3c340d18f15039e069409741a3816e026c0d18f11034b01bc78f41a3815614bc0cdc73f010505f678680bb016e025404ccf1102ba073cbe78f1480cb02ec01581bd013202dc015809b017606f404e80a902fa01bc78892f1285a01920bec08701120fe45538b12809702ac0c492f30df61804025817c832f02ec05b8d711e1e25c4861804b033905fe2ae856f02fe115c0cb80bb016e35c4788819d0336430c4b88f0e833b157405586010fa24dd2015c0330055019678a819b1e1d00ae05b809b017602e40158003010e15ac130402b805611bc05e8e410a0900ae05b802b072e0ec404d8220805702dc04d802b072a0424110402b805601942b7856d05a2067418e939f0e1a06920cec0b701360eac0d38195835606540d1819d1ed506ae8ac914503563d820d3c0bb016e241c953901b0cd100ae03280bb0ade15b405b809b000648bc0158397072a08fc1f083e301aa021c77181c1003e3dac7b089070347066c0ca402b816e026c0154065817615bc2b680b701361a3c36b937f0d7201949179383034e00ae01581a2834f02ac1ca823f075a10f4052808280cb02dc34786d70d664dfc35c80bb0ade15b422b873500ca1b9c1ca81a5047e5dbc1dd83e1075a0b1415782290889069605597f902e6020a032c0b70ada15bc04d8065034a088413e88ef28b204220d2c09b0636068a032c0b7013601940d1c3b10441062e3bc8b5e82bb094c0c581d11e1d056e2b580c504960574006800b243a0c4c32b856102b5002603680450011065e05581890df64bcc96f80d2832b452c0bc8f5882ef0e5c3348394826b00849c180de80c7018c09a8f59032e3d8209ac1cd034e4512031d1531eca06748a4403b826a00ec0f1818520dd0026031800882db4bcc18b84a0807700ec09a416b887a05aa092c135007606140f181248077426401d90708273074c0c281ab20f9025e09c92fd0145008604b8021244d025e2b580010aaa031405580970c02079422c863f001605b206ec1c901ba44fa09cc13902ed) (q (ReplayFast.packedGroup 6 0x10200ec00d0756005c03692c4802f00ec001800f025e00a2006c12f007a012400b80510076003c0178011056a012c006839707620114152801d036210f40af80932f4a019a00ec2d70961003601782b5007a012401d800f00ae00441f192c5001a00740af8055a2ae5be200ec2d107c60624017801109620a9402a82a0801b0f8c0c4865b001a08ac0ab84e501a64dc4063400d801a0074059404b825e00f40248017001e00bcad382a3088a49cc258804b005e0044942812900ca0fb201ec00f00ca00f2024c189005e00441d583b7077210242208109054e0aa40224017801604bc01d800f005e004415a9323002e0194acc803d072e0ec410184b128da06c402281290da2061a00bc03b005e0ad49918017025e003c22284ef00ca004406f87292b320e5c02440518022014403281ec80a3019439f812f002213f4295872d001e081c27795a7007600bc03582e7056a10241a78165009756641cb403f80962bd45898973161500ee0328011011a016c039807900de0194062803b005e0ad400780110e721cb434682e700f600fc0b080f728421024134403f805e01f401f844d03ee014203ec02f06b64a14084407b80221ce434683a900f217cc02982bc80e701bc032805b002217cc06f80b5013501be032819280b7019402d406b80220e54084804480cf004407e405b8022055201dc00f00ae0044ad3803b00ca023439f80df00f601cc93985168077003cad3973900221ce439a803b018a019402d80df089a25c201dc011007501561178eb2809b02e4026843480530584014403d872a042401e402f80ca01540174063815615541334055802202940784051813600441ca81090232043c03f81791e7500be0328011011a1cfc008808d0e5a00bc031809d00ce0154035841b10f646040288535211a422c3cd946880a303d40288ef3181901ae61685350b69015607a806b145e14746de8fb12b5a0e541a18339067e0154ae6406b945e17aa033c003013a0e0c32140638022023404e82c4805f004404687390022023408f80a9018a01842fb85f5013a1a340b982c52ff20a0c13b91790a121e341a392eb005e012c58e8adf00ba2bd2026c39502121e34042808a80971b7cab48bea80930ec4022c045220206bc888404581f20714883403f962628bc57a4031a5920044018803f0d920654081846a807f00c43648195007e1b0402281e302f244c48af856d0f31011636481950d823d847b781cf1ea215b43ca8f6c806304ac8ac8031228a040c011403f8022018c018803f008a45640e68f6a808b06140b88f60807f018c01881ad1ec900c608197ce805b30cc0a3808f2d95009e07d80b8804b4bcc0c492df0095008e0198080803f050c01888b28037006c011801f002205d2011c21300c9006e02682130092006c04d820700464ca4016811101cd006e109801b0136008c024801f009a081c277802700660b14386802526621cb409884bf0105009610980490046026c012932900660b14386801f007e01bc21680a700d64e4201fc2130092008c04d8025265200cc162870d003e0114260852b02265fe40534027841e02e2012c049004e1b4436980a08037006c10980b10135006e06282130092006a011c2130092013404d802d004603cc01182130136012402680250996035a012c21300ce5cdc151807d005d008e10995a70066084c04d80230996081c277807d0092007c05c8025007e4e4499e809f0e5a0b9ca3681090f1a02fc0d78284813f02e405e8745055206c41aa8109017e027c0eb9020813f164c04f85211fad02fe3bc9108817b077439386c705ce51b43c640258426026c01184c10092398c0a982130092026c26087928047084c0248023004e013439a81ba8047084c10384ef00fa026c024801f099a13f499e80bd05664e7c01281bd004502f600f807d0426081c27780490136133427e933d089e02e40129549273a044a03ec2130136012400f807d017a0ad439f872d099a13f49cf933d11be029a05ec2130092023403ec03304260e5403e82b5040a195c109809b0982132c024801f27de1c8c05f873902a602f406440bf8426026c26084cb0092007c28a80bd837e029eae795cd0a42267203ec397072a0b44204809b0162130402481dd0f12282428a40498122026a013c4c30135009611b8025044608748609013217d00960138025042a43e42c590f2804f437486a858b202d007e024801f0122009c25484b3031d009e024801f00fa113c05386c5004d029e02681cb09ba1682013c21300fa060401382bc80fb007c0248027085a5e2c15e80c9012212d40a440498426029c00f807d0122012422680368093007c03e80270091029e036939081430134186407d803e12a435b8091009a0c3425984a901221a2c3468114809302c490682bc804f084c01397f9004e007c25380910226084ca9940278426007c053807d0142084c32b846508d2009c14480c90be602440e04027a792024421696d909f2012435784df03d607a401382f704f6046c19e81a50729028600f8213009a0244053807d0142072c34b842d0d1a01d4058920f050e01bca49830724ee5ed2050c04d0141029e048804d0d6e12a434881cb014313748b682891cc501f6109807d00da5cda03ec07d003e02441098037089e11449ce9499022501f6019801f0122) (ReplayFast.packedGroup 5 0x3843c64015801e004402780a90105003e019801501c6003a00ac00f003259fc374800f818a02e40528779001e001c00b8015003e011a00bc00d018a4cc415c85a4802b029400b80f50a3a05ec7df400f818a02e40079569018a02e400780a50e0205a2007c0a5001a0044007812b0a6a008461680cd17f2465c0568c08801f031405c80a515fe00440078015002e03d428e817b1fbd00563bc80110b96006c38a84ad0029006e8a880c122bd005600680110ef203143c69331036616943a6875303fe0d3c09e8145004202dc889400f801e090c006400f801e030405b8030801f003c00a4019818a093a00ac0c50459003e00a800f018a006406f8037285a07f42268003011a1cb433d801b0a463e9c7dc816f1dc9006e845900702de3c4200cc0c50bce17c400c942d0d821294968857880330314034800f004e02441008002802f0ae40064015848a0032007c0a5018a00ec0b0400d8066004400680650119003600880e1001e003401480170022005400e806501bd0056007804d0069003e00680290022569c0078015003a1cb400c401580b2003e00a80c50162018a006c02f056a00540068029001e059c05c8017005e004401f801b018200e439c872d007a0af49cf802a807b0a8c90680188073003400a8011052a13040e0401b801e00a400a8167017200fc00d8663072e0e54168802f0812005c0088149023e575c029803900ee04c49cd80de8073005400781670036198c00b8011268a575c1ca81870686573cae682bd0a461484255872d2105003e1ad800d0052005c0088003001e0354055806501c2053c05c8039007e021401e813f145e15f201ec06501563e1c7bc8edf043212bc2958f7a80770d141164029802a029409d4021816e064a00cc235049a034200bc73f0022023405b801580ca026c006802f002202340a4806f01be008408f80c5243e005400582b50e72033c91b400f856a00ba006c02f001a0ad4007400d80760034095809b000600441f583e3002e01940109227012e03740a580af0171005e01d800d0136015c0328016801f00ec02b97b1001d005e0058011004204d404a814d018a1cfc038400f801a026c01d801100ca0084913809703720062006c00d002e0e5c1f1802f056a00ec02b97b0801b005c1ca839705a20f8c01782b5001a00ec0078057025e483c908840f00aa18c200bc00d001e015c00b8133003b00bc204920d003a111406c82e703f50076906802f081212c494286c10251005e006803b0006003c0088109002e02c4aa180a301721de488a8105204d005e00692f5003a005c0078057005e0044ad3806d258a0ebc157872d0132))) (q (ReplayFast.packedGroup 4 0xa7c00a80bb00c2032c0438009006600643bc86df000e006c60a801d83564c2400f401b801e004405d80cb004600cc004800d00be002c01080d50afa3b7c1ab8f808033003c07880bb0f1a1a540034013801e06242059523035603ac0a8838902d9002600d801d0012002c1c080128017003c168800d070e004406580f10176005403092d90756022400f4009801e0044065801d010e009407880bb00460054030800100160e040098009003e0c94be7897102fe04da004c00f01e215b42b780cb02b20024819907b210a3fbc17681d51771004e0078011019600740438025002a03c405d8061004200640098274804b003c00880cb01e202ec00a8061000202ac0128021004e04b4007801101060974008873f022d009e00886fb25e64c8cb90815d1202045a012c00f0aba15bc012401d801e004407880bb002a01840058003003a009c8bc8ca5008d009e3808ae4803b003c008801501e202ec030800b28422a9c579400b801e04ec00880e1001e00440008191002a01840e1801d003e1b2c90f97cf12e204ac08b800b2186388c0ce4021802a018400f86cb02f9007e008812c8013003c0008009032d007600780110046047c0cc907c8037003c09d812b036a00d404380111e220e041754019802207541758f10802f1dec1908011000e) (q (ReplayFast.packedGroup 3 0xc002805700ea170405d9421002601840118b4315fe16e42c84005801e00240198017002a00140018b4f03a62d8c574811f017601840c5805d003e001c57f9309035500160078015001200cc0028011003203c406580bb00c21de436f8007003a2df2002c00f0022005400480330032003400d8005023a048c68780ab01e2032c05d800b0bde020c04380211a961ce406a8042800b003c008800501e2032c05d808700463bdc3658fee800b006c0088009006600640078033002a002400880ab01e2032c05d856f010617040438061004600843bc802d1a961ce420581ab01d60014021401b801e0044078800f0022) (ReplayFast.packedGroup 1 0xf0022001400080cb010e0092000c00f0022074c0008033001200545b18017169e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37977 : (runProg 6 (evenMask 217) (s37977,get4 s37977 0) p37977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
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
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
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
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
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
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h63 h64 h72 h76 h80 h88 h103 h106 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s37977 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,(R (R Z7294 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z970,Z4308,Z970,Z970⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5217,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2328 109),Z6272,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u8 Z148 8),Z3617,(R (R Z7456 u16 16) u80 80),(R u8 Z148 8)⟩,⟨(R u88 Z1134 88),Z4514,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1824,Z5385,Z1824,Z1824⟩,⟨(R u49 Z2528 49),Z6540,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3861,Z7697,(R u8 Z366 8)⟩,⟨Z1344,(R Z4927 u76 76),Z1344,Z1344⟩,⟨Z1957,Z5587,Z1957,Z1957⟩,⟨Z2768,Z6771,Z2768,Z2768⟩⟩,⟨⟨(R Z590 u16 16),Z4139,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1432 60),Z5064,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u106 Z2187 106),Z6000,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3012 63),(R (R Z6937 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3436,Z7345,(R u65 Z30 65)⟩,⟨Z1003,Z4347,Z1003,Z1003⟩,⟨(R u88 Z1641 88),Z5247,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u109 Z2364 109),(R (R Z6317 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3658,(R (R Z7472 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u88 Z1179 88),Z4547,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1842,Z5437,Z1842,Z1842⟩,⟨(R u49 Z2576 49),(R Z6600 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z462,Z3884,Z7733,Z462⟩,⟨Z1360,(R Z4953 u76 76),Z1360,Z1360⟩,⟨(R u39 Z1984 39),Z5641,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2817 120),Z6793,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z718 u80 80),Z4171,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1474 29),Z5097,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2219,Z6062,Z2219,Z2219⟩,⟨(R u60 Z3066 60),(R Z7015 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R (R Z7409 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1031,Z4397,Z1031,Z1031⟩,⟨Z1731,Z5283,Z1731,Z1731⟩,⟨Z2473,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z267,Z3735,Z7494,Z267⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4603,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1859,Z5476,Z1859,Z1859⟩,⟨(R u113 Z2615 113),(R Z6652 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z516,(R Z4072 u76 76),Z7770,Z516⟩,⟨Z1394,(R Z4979 u76 76),Z1394,Z1394⟩,⟨(R u8 Z2048 8),Z5711,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6836,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4214,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1498 93),Z5127,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2242,Z6120,Z2242,Z2242⟩,⟨(R Z3183 u61 61),(R (R Z7079 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3540,(R (R Z7439 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1102,Z4447,Z1102,Z1102⟩,⟨(R u39 Z1783 39),Z5341,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2511 113),Z6436,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3771,Z7553,(R u8 Z308 8)⟩,⟨Z1310,(R Z4906 u76 76),Z1310,Z1310⟩,⟨(R Z1920 u103 103),Z5527,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2720 113),Z6720,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4101 u76 76),(R Z7822 u64 64),(R Z561 u76 76)⟩,⟨Z1416,(R Z5007 u76 76),Z1416,Z1416⟩,⟨(R u106 Z2170 106),Z5805,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z2961 60),(R Z6862 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z920,Z4256,Z920,Z920⟩,⟨(R u93 Z1531 93),Z5178,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2299 45),Z6196,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3306,Z7150,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3392,(R (R Z7300 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z983,Z4322,Z983,Z983⟩,⟨(R u93 Z1590 93),Z5224,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2333 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u8 Z160 8),Z3632,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u8 Z160 8)⟩,⟨Z1140,Z4519,Z1140,Z1140⟩,⟨Z1828,Z5410,Z1828,Z1828⟩,⟨(R u49 Z2532 49),Z6552,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3868,Z7703,(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1348,(R Z4935 u76 76),Z1348,Z1348⟩,⟨Z1963,Z5599,Z1963,Z1963⟩,⟨(R u120 Z2774 120),(R (R Z6780 u16 16) u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4146,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1444,Z5073,Z1444,Z1444⟩,⟨Z2197,Z6008,Z2197,Z2197⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6941 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3454,Z7370,Z35⟩,⟨(R Z1015 u24 24),Z4352,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u88 Z1650 88),Z5253,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 Z2421 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,(R (R Z7477 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u88 Z1183 88),Z4566,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1847,Z5444,Z1847,Z1847⟩,⟨(R u49 Z2587 49),Z6608,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z483 u42 42),Z3938,(R Z7740 u64 64),(R Z483 u42 42)⟩,⟨Z1370,(R Z4957 u76 76),Z1370,Z1370⟩,⟨(R (R u39 Z1999 39) u47 47),Z5657,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z6805 u64 64),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z722,Z4184,Z722,Z722⟩,⟨(R (R u29 Z1483 29) u61 61),Z5104,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2224,Z6072,Z2224,Z2224⟩,⟨(R (R u60 Z3073 60) u64 64),Z7057,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,(R (R Z7415 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1039,Z4404,Z1039,Z1039⟩,⟨(R Z1736 u42 42),Z5315,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2483 u80 80),Z6366,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z291,Z3741,Z7515,Z291⟩,⟨(R u29 Z1255 29),Z4616,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1863,Z5501,Z1863,Z1863⟩,⟨Z2628,Z6668,Z2628,Z2628⟩⟩,⟨⟨Z521,(R Z4078 u76 76),(R Z7781 u64 64),Z521⟩,⟨Z1402,(R Z4985 u76 76),Z1402,Z1402⟩,⟨(R u120 Z2073 120),Z5720,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u49 Z2901 49),Z6840,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4219,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1502 29),Z5138,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2251,Z6140,Z2251,Z2251⟩,⟨Z3206,Z7084,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z116 65)⟩,⟨Z1114,Z4462,Z1114,Z1114⟩,⟨Z1801,Z5353,Z1801,Z1801⟩,⟨(R u113 Z2515 113),Z6496,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3794,Z7579,(R u39 Z320 39)⟩,⟨Z1322,(R Z4910 u76 76),Z1322,Z1322⟩,⟨Z1940,Z5537,Z1940,Z1940⟩,⟨Z2743,Z6735,Z2743,Z2743⟩⟩,⟨⟨Z568,(R Z4115 u76 76),(R Z7842 u64 64),Z568⟩,⟨(R u60 Z1420 60),(R Z5019 u76 76),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2174 106),Z5956,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u106 Z2989 106),Z6872,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z932,Z4266,Z932,Z932⟩,⟨(R u93 Z1535 93),Z5194,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2314 109),Z6212,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,(R (R Z7189 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3397,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z22 65)⟩,⟨Z988,Z4328,Z988,Z988⟩,⟨Z1606,Z5230,Z1606,Z1606⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z6306 u16 16) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z183,Z3639,(R (R Z7464 u16 16) u80 80),Z183⟩,⟨Z1161,Z4531,Z1161,Z1161⟩,⟨Z1832,Z5421,Z1832,Z1832⟩,⟨(R u113 Z2552 113),(R Z6568 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3876,Z7708,(R u1 Z421 1)⟩,⟨Z1352,(R Z4940 u76 76),Z1352,Z1352⟩,⟨Z1971,Z5608,Z1971,Z1971⟩,⟨Z2780,(R (R Z6785 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,⟨(R (R Z1462 u76 76) u124 124),Z5086,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2204,Z6024,Z2204,Z2204⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,(R (R Z7401 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u88 Z1020 88),Z4369,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5263,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6332 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R u8 Z249 8),Z3703,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u8 Z249 8)⟩,⟨(R u88 Z1228 88),Z4572,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1851,Z5458,Z1851,Z1851⟩,⟨(R u49 Z2591 49),Z6624,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4054 u76 76),(R Z7747 u64 64),(R u106 Z495 106)⟩,⟨Z1382,(R Z4966 u76 76),Z1382,Z1382⟩,⟨(R u39 Z2031 39),Z5666,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2877 120),Z6811,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4198,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u93 Z1487 93),Z5110,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2232,Z6084,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7071 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3512,(R (R Z7420 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z4427,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1751,Z5325,Z1751,Z1751⟩,⟨(R Z2487 u80 80),Z6392,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R Z295 u72 72),Z3760,Z7529,(R Z295 u72 72)⟩,⟨(R u93 Z1281 93),Z4686,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1867,Z5512,Z1867,Z1867⟩,⟨(R u120 Z2660 120),(R Z6688 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z550,(R Z4084 u76 76),Z7801,Z550⟩,⟨Z1408,(R Z4992 u76 76),Z1408,Z1408⟩,⟨(R u45 Z2096 45),Z5745,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2933 113),(R Z6847 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z883,Z4231,Z883,Z883⟩,⟨(R u29 Z1506 29),Z5146,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u60 Z2261 60),Z6156,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u63 Z3229 63),Z7120,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R (R Z7447 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z1119 u24 24),Z4472,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1815,Z5367,Z1815,Z1815⟩,⟨(R u113 Z2519 113),Z6512,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3813,(R Z7587 u64 64),(R (R Z348 u72 72) u103 103)⟩,⟨Z1329,(R Z4916 u76 76),Z1329,Z1329⟩,⟨Z1946,Z5546,Z1946,Z1946⟩,⟨(R Z2755 u56 56),Z6742,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z575,Z4124,Z575,Z575⟩,⟨Z1424,(R Z5042 u76 76),Z1424,Z1424⟩,⟨(R u106 Z2178 106),(R (R Z5970 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2994 u124 124),(R (R Z6886 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z941,Z4278,Z941,Z941⟩,⟨(R u29 Z1555 29),Z5203,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2318 109),(R (R Z6233 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3325,(R (R Z7194 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3424,Z7321,(R u65 Z26 65)⟩,⟨Z993,Z4334,Z993,Z993⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5238,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z6312 u16 16) u80 80),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨(R Z191 u76 76),Z3647,(R (R Z7468 u16 16) u80 80),(R Z191 u76 76)⟩,⟨(R Z1173 u24 24),Z4535,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1836,Z5429,Z1836,Z1836⟩,⟨(R u113 Z2556 113),Z6584,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3880,Z7712,(R u65 Z447 65)⟩,⟨Z1356,(R Z4946 u76 76),Z1356,Z1356⟩,⟨Z1975,Z5619,Z1975,Z1975⟩,⟨(R u63 Z2802 63),(R (R Z6789 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z695 u16 16),Z4166,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1468 29),Z5091,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2212 u47 47),(R (R Z6042 u16 16) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u60 Z3056 60),Z6998,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R (R Z7405 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u88 Z1026 88),Z4378,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5272,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2466,(R (R Z6341 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u8 Z259 8),Z3719,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u8 Z259 8)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4598,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1855,Z5467,Z1855,Z1855⟩,⟨(R u113 Z2605 113),Z6636,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4062 u76 76),(R Z7758 u64 64),(R u106 Z505 106)⟩,⟨Z1390,(R Z4970 u76 76),Z1390,Z1390⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5675,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6831,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R Z773 u80 80),Z4207,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1492 93),Z5118,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2238,(R Z6098 u64 64),Z2238,Z2238⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7075 u16 16) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3531,(R (R Z7435 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),Z4434,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1761,Z5331,Z1761,Z1761⟩,⟨(R u113 Z2507 113),Z6416,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3764,Z7536,(R Z299 u72 72)⟩,⟨(R u93 Z1293 93),Z4703,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5521,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2682 49),Z6704,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z556,(R Z4097 u76 76),(R Z7807 u64 64),Z556⟩,⟨Z1412,(R Z5000 u76 76),Z1412,Z1412⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5774,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z2947 60),(R Z6855 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z904,Z4246,Z904,Z904⟩,⟨(R u29 Z1510 29),Z5155,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2273,(R (R Z6176 u16 16) u80 80),Z2273,Z2273⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7127 u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨(R u88 Z1125 88),Z4494,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1820,Z5376,Z1820,Z1820⟩,⟨(R u49 Z2524 49),Z6528,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3854,Z7612,(R Z352 u103 103)⟩,⟨Z1336,(R Z4923 u76 76),Z1336,Z1336⟩,⟨Z1951,Z5557,Z1951,Z1951⟩,⟨(R Z2760 u56 56),(R (R Z6764 u16 16) u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z585,Z4132,Z585,Z585⟩,⟨(R u60 Z1428 60),Z5059,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u106 Z2183 106),Z5988,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z6932 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z959,Z4294,Z959,Z959⟩,⟨(R u29 Z1565 29),Z5211,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2322 109),Z6252,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3335,(R (R Z7200 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R (R Z7296 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z979,Z4314,Z979,Z979⟩,⟨(R u93 Z1580 93),Z5220,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2329,Z6280,Z2329,Z2329⟩⟩,⟨⟨(R u8 Z152 8),Z3618,(R (R Z7457 u16 16) u80 80),(R u8 Z152 8)⟩,⟨(R u88 Z1135 88),Z4515,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1825,Z5388,Z1825,Z1825⟩,⟨(R u49 Z2529 49),Z6541,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3863,Z7698,(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1345,(R Z4928 u76 76),Z1345,Z1345⟩,⟨Z1960,Z5588,Z1960,Z1960⟩,⟨(R u120 Z2771 120),Z6772,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z591 u16 16),Z4142,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1433 60),Z5067,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u106 Z2188 106),Z6002,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u63 Z3016 63),(R (R Z6938 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3437,Z7346,(R u65 Z31 65)⟩,⟨Z1004,Z4349,Z1004,Z1004⟩,⟨(R u88 Z1643 88),Z5248,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2365 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z221 65)⟩,⟨(R u88 Z1180 88),Z4548,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1843,Z5438,Z1843,Z1843⟩,⟨(R u49 Z2578 49),Z6602,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z471,Z3885,Z7734,Z471⟩,⟨Z1362,(R Z4954 u76 76),Z1362,Z1362⟩,⟨(R u39 Z1987 39),Z5645,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2820 120),Z6795,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z719 u80 80),Z4172,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1475 29),Z5100,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2220,Z6064,Z2220,Z2220⟩,⟨(R u60 Z3067 60),(R Z7030 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨(R u88 Z1032 88),Z4399,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1733 u42 42),Z5301,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2475,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z281,Z3737,Z7495,Z281⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4604,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1860,Z5479,Z1860,Z1860⟩,⟨(R u113 Z2616 113),Z6656,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z517,(R Z4073 u76 76),Z7771,Z517⟩,⟨Z1395,(R Z4980 u76 76),Z1395,Z1395⟩,⟨Z2067,Z5712,Z2067,Z2067⟩,⟨(R u120 (R u88 Z2886 88) 120),Z6837,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4215,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1499 93),Z5128,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u60 Z2248 60),Z6128,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3195,(R (R Z7080 u16 16) u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3543,(R (R Z7440 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1105,Z4450,Z1105,Z1105⟩,⟨Z1789,Z5342,Z1789,Z1789⟩,⟨(R u113 Z2512 113),Z6440,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3773,Z7555,(R u39 (R u8 Z309 8) 39)⟩,⟨Z1315,(R Z4907 u76 76),Z1315,Z1315⟩,⟨Z1924,Z5532,Z1924,Z1924⟩,⟨Z2731,(R Z6730 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R Z562 u76 76),(R Z4103 u76 76),(R Z7831 u64 64),(R Z562 u76 76)⟩,⟨(R u60 Z1417 60),(R Z5010 u76 76),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2171 106),Z5809,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z2978 106),Z6863,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z926,Z4258,Z926,Z926⟩,⟨(R u93 Z1532 93),Z5181,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2301 45),Z6200,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u120 Z3310 120),(R Z7151 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3393,(R (R Z7301 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z984,Z4324,Z984,Z984⟩,⟨(R u93 Z1591 93),Z5225,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2337 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z161,Z3633,(R (R Z7461 u16 16) u80 80),Z161⟩,⟨Z1146,Z4520,Z1146,Z1146⟩,⟨Z1829,Z5418,Z1829,Z1829⟩,⟨(R u113 Z2549 113),Z6556,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3873,(R Z7704 u64 64),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1349,(R Z4937 u76 76),Z1349,Z1349⟩,⟨Z1968,Z5602,Z1968,Z1968⟩,⟨(R u120 Z2775 120),(R (R Z6782 u16 16) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4147,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1450,Z5079,Z1450,Z1450⟩,⟨Z2198,Z6012,Z2198,Z2198⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6942 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,(R Z7397 u64 64),(R u1 Z36 1)⟩,⟨(R u88 Z1016 88),Z4362,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1655 u80 80),Z5258,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6324 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3682,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z233 65)⟩,⟨(R u88 Z1184 88),Z4567,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1848,Z5449,Z1848,Z1848⟩,⟨(R u49 Z2588 49),Z6612,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4050 u76 76),Z7741,(R Z484 u42 42)⟩,⟨Z1375,(R Z4960 u76 76),Z1375,Z1375⟩,⟨(R (R u39 Z2001 39) u47 47),Z5658,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u120 Z2874 120),Z6807,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z724,Z4190,Z724,Z724⟩,⟨(R u93 Z1484 93),Z5105,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2225,Z6074,Z2225,Z2225⟩,⟨(R (R u60 Z3075 60) u64 64),Z7060,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,(R (R Z7416 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),Z4414,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1737 u42 42),Z5317,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2484 u80 80),Z6368,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z292,Z3756,Z7516,Z292⟩,⟨(R u29 Z1260 29),Z4673,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1864,Z5509,Z1864,Z1864⟩,⟨(R u60 Z2642 60),(R Z6672 u64 64),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z522,(R Z4079 u76 76),(R Z7786 u64 64),Z522⟩,⟨Z1404,(R Z4986 u76 76),Z1404,Z1404⟩,⟨(R (R Z2078 u72 72) u103 103),Z5723,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u49 Z2908 49),Z6841,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4220,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1503 29),Z5139,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u60 Z2252 60),Z6148,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3207,Z7089,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R (R Z7444 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z1116 u24 24),Z4463,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1812 u103 103),Z5357,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2516 113),Z6500,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z340,Z3799,Z7580,Z340⟩,⟨Z1323,(R Z4911 u76 76),Z1323,Z1323⟩,⟨Z1941,Z5540,Z1941,Z1941⟩,⟨Z2751,Z6737,Z2751,Z2751⟩⟩,⟨⟨Z569,(R Z4116 u76 76),(R Z7852 u64 64),Z569⟩,⟨Z1421,(R Z5023 u76 76),Z1421,Z1421⟩,⟨(R u106 Z2175 106),Z5960,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2990,(R Z6873 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z933,Z4270,Z933,Z933⟩,⟨(R u93 Z1536 93),Z5197,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2315 109),Z6216,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3319,(R (R Z7191 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3399,Z7307,(R u65 Z23 65)⟩,⟨Z989,Z4330,Z989,Z989⟩,⟨(R (R Z1627 u16 16) u24 24),Z5233,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2357 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3641,(R (R Z7465 u16 16) u80 80),(R (R Z188 u72 72) u76 76)⟩,⟨Z1167,Z4532,Z1167,Z1167⟩,⟨Z1833,Z5422,Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z6572,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3877,Z7709,(R u65 Z434 65)⟩,⟨Z1353,(R Z4941 u76 76),Z1353,Z1353⟩,⟨Z1972,Z5611,Z1972,Z1972⟩,⟨Z2785,(R (R Z6786 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R Z692 u16 16),Z4154,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5088,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2209,(R Z6028 u64 64),Z2209,Z2209⟩,⟨(R Z3051 u127 127),Z6963,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,(R (R Z7402 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u88 Z1021 88),Z4370,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5266,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6336 u16 16) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u8 Z250 8),Z3706,(R (R Z7484 u16 16) u80 80),(R u8 Z250 8)⟩,⟨(R u88 Z1229 88),Z4582,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1852,Z5459,Z1852,Z1852⟩,⟨(R u113 Z2602 113),(R Z6628 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z502,(R Z4055 u76 76),Z7748,Z502⟩,⟨Z1383,(R Z4967 u76 76),Z1383,Z1383⟩,⟨(R u39 Z2032 39),Z5667,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2878 120),Z6812,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z750 u47 47),Z4202,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1488 93),Z5113,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2235,Z6088,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7072 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3527,(R (R Z7421 u16 16) u80 80),Z88⟩,⟨(R u93 Z1076 93),Z4428,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u106 Z1753 106),Z5327,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2491 49),Z6396,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3761,Z7532,(R Z296 u72 72)⟩,⟨(R u93 Z1286 93),Z4687,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1869,Z5515,Z1869,Z1869⟩,⟨(R u120 Z2666 120),Z6692,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z551,(R Z4086 u76 76),(R Z7802 u64 64),Z551⟩,⟨Z1409,(R Z4993 u76 76),Z1409,Z1409⟩,⟨(R Z2107 u42 42),Z5755,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2934 113),Z6848,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z894,Z4234,Z894,Z894⟩,⟨(R u29 Z1507 29),Z5148,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 Z2262 60),Z6160,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7121,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R (R Z7448 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z1121 u24 24),Z4490,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1817 u103 103),Z5368,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2521 113),Z6516,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3816,Z7599,(R (R Z349 u72 72) u103 103)⟩,⟨Z1330,(R Z4919 u76 76),Z1330,Z1330⟩,⟨Z1947,Z5549,Z1947,Z1947⟩,⟨(R Z2756 u56 56),Z6744,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z579,Z4126,Z579,Z579⟩,⟨Z1425,(R Z5045 u76 76),Z1425,Z1425⟩,⟨(R u106 Z2179 106),(R (R Z5972 u16 16) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2999,Z6890,Z2999,Z2999⟩⟩,⟨⟨Z954,Z4280,Z954,Z954⟩,⟨(R u29 Z1556 29),Z5206,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2319 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3327,(R (R Z7195 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,Z7323,(R u65 Z27 65)⟩,⟨Z997,Z4336,Z997,Z997⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5241,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6313 u16 16) u80 80),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3649,(R (R Z7469 u16 16) u80 80),(R (R Z192 u72 72) u76 76)⟩,⟨(R u88 Z1175 88),Z4536,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1837,Z5432,Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6588,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z455,Z3881,Z7716,Z455⟩,⟨Z1357,(R Z4947 u76 76),Z1357,Z1357⟩,⟨Z1976,Z5620,Z1976,Z1976⟩,⟨(R u63 (R u39 Z2804 39) 63),(R (R Z6790 u16 16) u80 80),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z696,Z4167,Z696,Z696⟩,⟨(R u29 Z1470 29),Z5092,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2214 u47 47),(R (R Z6044 u16 16) u80 80),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u60 Z3060 60),(R Z7000 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R (R Z7406 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u88 Z1027 88),Z4379,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5275,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2467,(R (R Z6342 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R u8 Z261 8),Z3721,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u8 Z261 8)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4599,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1856,Z5468,Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z6640,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4065 u76 76),(R Z7762 u64 64),(R Z506 u76 76)⟩,⟨Z1391,(R Z4973 u76 76),Z1391,Z1391⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5693,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6832,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R Z774 u80 80),Z4210,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1493 93),Z5121,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2239,(R Z6100 u64 64),Z2239,Z2239⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7076 u16 16) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3533,(R (R Z7436 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1091,Z4435,Z1091,Z1091⟩,⟨Z1765,Z5335,Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z6424,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z300,Z3765,Z7537,Z300⟩,⟨Z1304,Z4704,Z1304,Z1304⟩,⟨(R u45 Z1879 45),Z5522,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2694 49),(R Z6708 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z557,(R Z4098 u76 76),(R Z7814 u64 64),Z557⟩,⟨Z1413,(R Z5002 u76 76),Z1413,Z1413⟩,⟨(R u109 Z2122 109),Z5777,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2950 60),Z6856,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z906,Z4247,Z906,Z906⟩,⟨(R u93 Z1527 93),Z5159,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u106 Z2279 106),Z6180,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7130,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨Z141,Z3614,(R (R Z7453 u16 16) u80 80),Z141⟩,⟨Z1127,Z4495,Z1127,Z1127⟩,⟨Z1821,Z5377,Z1821,Z1821⟩,⟨(R u49 Z2525 49),(R Z6532 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3858,Z7621,(R u8 Z354 8)⟩,⟨Z1341,(R Z4924 u76 76),Z1341,Z1341⟩,⟨Z1953,Z5572,Z1953,Z1953⟩,⟨(R u120 Z2762 120),Z6766,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4134,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1429 60),Z5060,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u106 Z2184 106),Z5992,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z6933 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z960,Z4295,Z960,Z960⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5212,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2323 109),Z6256,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3337,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3357,(R (R Z7298 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z980,Z4318,Z980,Z980⟩,⟨(R u93 Z1581 93),Z5222,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2331 45),Z6284,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u8 Z158 8),Z3619,(R (R Z7458 u16 16) u80 80),(R u8 Z158 8)⟩,⟨(R u88 Z1137 88),Z4516,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1826,Z5403,Z1826,Z1826⟩,⟨(R u49 Z2530 49),Z6544,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3864,Z7699,(R (R u8 Z375 8) u16 16)⟩,⟨Z1346,(R Z4931 u76 76),Z1346,Z1346⟩,⟨Z1961,Z5593,Z1961,Z1961⟩,⟨(R u120 Z2772 120),Z6773,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4143,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1440,Z5068,Z1440,Z1440⟩,⟨Z2189,Z6004,Z2189,Z2189⟩,⟨(R u63 Z3018 63),(R (R Z6939 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,Z7347,(R u65 Z32 65)⟩,⟨Z1005,Z4350,Z1005,Z1005⟩,⟨Z1645,Z5249,Z1645,Z1645⟩,⟨(R u109 Z2409 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3675,(R (R Z7474 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u88 Z1181 88),Z4555,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1845,Z5441,Z1845,Z1845⟩,⟨(R u49 Z2579 49),Z6604,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z473,Z3886,Z7735,Z473⟩,⟨Z1368,(R Z4955 u76 76),Z1368,Z1368⟩,⟨(R u39 Z1996 39),Z5653,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6799,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4182,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1477 29),Z5102,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2222,Z6068,Z2222,Z2222⟩,⟨(R u60 Z3068 60),(R (R Z7038 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R (R Z7412 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u88 Z1033 88),Z4402,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1734 u42 42),Z5305,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2478,Z6352,Z2478,Z2478⟩⟩,⟨⟨Z282,Z3738,(R Z7500 u64 64),Z282⟩,⟨(R u88 (R Z1248 u72 72) 88),Z4614,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1861,Z5494,Z1861,Z1861⟩,⟨(R u113 Z2617 113),Z6660,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z518,(R Z4074 u76 76),(R Z7775 u64 64),Z518⟩,⟨Z1396,(R Z4981 u76 76),Z1396,Z1396⟩,⟨(R u120 Z2068 120),Z5715,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2887 120),(R Z6838 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4216,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1500,Z5129,Z1500,Z1500⟩,⟨Z2249,Z6132,Z2249,Z2249⟩,⟨Z3202,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3559,(R (R Z7441 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1112,Z4451,Z1112,Z1112⟩,⟨Z1799,Z5347,Z1799,Z1799⟩,⟨(R u113 Z2513 113),Z6444,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3774,(R Z7556 u64 64),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1316,(R Z4908 u76 76),Z1316,Z1316⟩,⟨Z1936,Z5533,Z1936,Z1936⟩,⟨Z2734,(R (R Z6733 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z563 u76 76),(R Z4104 u76 76),(R Z7832 u64 64),(R Z563 u76 76)⟩,⟨Z1418,(R Z5015 u76 76),Z1418,Z1418⟩,⟨(R u106 Z2172 106),Z5855,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2979,(R Z6868 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z930,Z4262,Z930,Z930⟩,⟨(R u93 Z1533 93),Z5185,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6204,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7173 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3394,(R (R Z7303 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z985,Z4326,Z985,Z985⟩,⟨(R u93 Z1593 93),Z5226,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2338 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z165,Z3635,(R (R Z7462 u16 16) u80 80),Z165⟩,⟨Z1148,Z4529,Z1148,Z1148⟩,⟨Z1830,Z5419,Z1830,Z1830⟩,⟨(R u113 Z2550 113),Z6560,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3874,Z7705,(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1350,(R Z4938 u76 76),Z1350,Z1350⟩,⟨Z1969,Z5603,Z1969,Z1969⟩,⟨(R u120 Z2776 120),(R (R Z6783 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4148,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1460 u76 76),Z5082,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2199,Z6016,Z2199,Z2199⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6943 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R (R Z7398 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z1017,Z4363,Z1017,Z1017⟩,⟨Z1659,Z5259,Z1659,Z1659⟩,⟨Z2435,(R (R Z6328 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z244,Z3684,(R (R Z7479 u16 16) u80 80),Z244⟩,⟨Z1186,Z4568,Z1186,Z1186⟩,⟨Z1849,Z5454,Z1849,Z1849⟩,⟨(R u49 Z2589 49),Z6616,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z491,(R Z4051 u76 76),Z7742,Z491⟩,⟨Z1378,(R Z4961 u76 76),Z1378,Z1378⟩,⟨(R (R u39 Z2003 39) u47 47),Z5661,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6809,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4191,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u93 Z1485 93),Z5106,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2229,Z6076,Z2229,Z2229⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7068 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R (R Z7417 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u29 Z1050 29),Z4422,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u106 Z1749 106),Z5318,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2485 u80 80),Z6384,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z293,Z3758,(R Z7521 u64 64),Z293⟩,⟨(R u29 Z1267 29),Z4675,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1865,Z5510,Z1865,Z1865⟩,⟨(R u60 Z2648 60),Z6676,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z531,(R Z4080 u76 76),Z7797,Z531⟩,⟨Z1406,(R Z4989 u76 76),Z1406,Z1406⟩,⟨Z2083,Z5738,Z2083,Z2083⟩,⟨(R u113 Z2921 113),Z6842,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4229,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1504 29),Z5142,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u60 Z2259 60),Z6152,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3208,Z7101,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,(R (R Z7445 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z1117 u24 24),Z4470,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1813 u103 103),Z5358,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2517 113),Z6504,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z343,Z3810,Z7581,Z343⟩,⟨Z1327,(R Z4912 u76 76),Z1327,Z1327⟩,⟨Z1943,Z5542,Z1943,Z1943⟩,⟨Z2752,Z6739,Z2752,Z2752⟩⟩,⟨⟨Z573,Z4122,Z573,Z573⟩,⟨(R u60 Z1422 60),(R Z5024 u76 76),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2176 106),Z5964,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u106 Z2991 106),(R Z6882 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z934,Z4274,Z934,Z934⟩,⟨Z1553,Z5198,Z1553,Z1553⟩,⟨(R u109 Z2316 109),Z6224,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3320,(R (R Z7192 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3413,Z7309,(R u65 Z24 65)⟩,⟨Z991,Z4331,Z991,Z991⟩,⟨(R (R Z1628 u24 24) u64 64),Z5236,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2358 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3642,(R (R Z7466 u16 16) u80 80),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1169 u24 24),Z4533,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1834,Z5425,Z1834,Z1834⟩,⟨(R u113 Z2554 113),Z6576,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3878,Z7710,(R u65 Z440 65)⟩,⟨Z1354,(R Z4942 u76 76),Z1354,Z1354⟩,⟨Z1973,Z5612,Z1973,Z1973⟩,⟨Z2787,(R (R Z6787 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z693 u16 16),Z4155,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5089,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R Z2210 u47 47),Z6032,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u60 Z3054 60),Z6984,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,(R (R Z7403 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u88 Z1022 88),Z4374,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5268,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z6338 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z255,Z3716,(R (R (R Z7485 u16 16) u64 64) u80 80),Z255⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4583,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1853,Z5462,Z1853,Z1853⟩,⟨(R u113 Z2603 113),Z6630,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4056 u76 76),Z7750,(R u106 Z503 106)⟩,⟨Z1388,(R Z4968 u76 76),Z1388,Z1388⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5670,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z6817 u64 64),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R Z771 u80 80),Z4203,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1489 93),Z5116,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2236,Z6092,Z2236,Z2236⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7073 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),Z4430,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u106 Z1755 106),Z5329,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2505 49),Z6408,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3762,Z7533,(R Z297 u72 72)⟩,⟨(R u93 Z1287 93),Z4688,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1870,Z5516,Z1870,Z1870⟩,⟨(R u120 Z2673 120),Z6696,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z554,(R Z4087 u76 76),Z7803,Z554⟩,⟨Z1410,(R Z4996 u76 76),Z1410,Z1410⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5756,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2942,Z6849,Z2942,Z2942⟩⟩,⟨⟨Z895,Z4235,Z895,Z895⟩,⟨(R u29 Z1508 29),Z5151,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u106 Z2269 106),Z6164,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7124,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3594,(R (R Z7450 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u88 Z1122 88),Z4491,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1818,Z5371,Z1818,Z1818⟩,⟨Z2522,Z6520,Z2522,Z2522⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3823,Z7606,(R (R Z350 u72 72) u103 103)⟩,⟨Z1333,(R Z4921 u76 76),Z1333,Z1333⟩,⟨Z1948,Z5553,Z1948,Z1948⟩,⟨(R Z2757 u56 56),(R Z6747 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z580,Z4128,Z580,Z580⟩,⟨(R u60 Z1426 60),(R Z5049 u76 76),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2180 106),Z5976,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z6902 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z957,Z4290,Z957,Z957⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5208,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2320 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3331,(R (R Z7196 u16 16) u80 80),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3432,Z7326,(R u65 Z28 65)⟩,⟨Z998,Z4345,Z998,Z998⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5242,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6314 u16 16) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3651,(R (R Z7470 u16 16) u80 80),(R (R Z193 u72 72) u76 76)⟩,⟨(R u88 Z1177 88),Z4545,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1838,Z5433,Z1838,Z1838⟩,⟨(R u113 Z2558 113),Z6592,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z459,Z3882,(R Z7722 u64 64),Z459⟩,⟨Z1358,(R Z4950 u76 76),Z1358,Z1358⟩,⟨(R u39 Z1981 39),Z5623,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u63 Z2805 63),(R (R Z6791 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z714,Z4168,Z714,Z714⟩,⟨(R u29 Z1471 29),Z5093,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2215 u47 47),Z6052,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u60 Z3061 60),Z7010,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R (R Z7407 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u88 Z1028 88),Z4380,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5279,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2469,(R (R Z6344 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u8 Z262 8),Z3722,Z7490,(R u8 Z262 8)⟩,⟨(R u88 Z1238 88),Z4600,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1857,Z5471,Z1857,Z1857⟩,⟨(R u113 Z2613 113),Z6644,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z512,(R Z4070 u76 76),(R Z7767 u64 64),Z512⟩,⟨Z1392,(R Z4974 u76 76),Z1392,Z1392⟩,⟨(R u8 Z2043 8),Z5700,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 Z2883 120),Z6833,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z776,Z4211,Z776,Z776⟩,⟨(R u93 Z1495 93),Z5122,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2240,(R (R Z6110 u16 16) u80 80),Z2240,Z2240⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7077 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3536,(R (R Z7437 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1095,Z4436,Z1095,Z1095⟩,⟨(R u39 Z1770 39),Z5338,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2509 113),Z6428,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u39 (R u8 Z304 8) 39),Z3767,Z7546,(R u39 (R u8 Z304 8) 39)⟩,⟨Z1307,(R Z4904 u76 76),Z1307,Z1307⟩,⟨(R u109 Z1905 109),Z5523,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),(R Z6712 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z558,(R Z4099 u76 76),(R Z7816 u64 64),Z558⟩,⟨Z1414,(R Z5003 u76 76),Z1414,Z1414⟩,⟨(R u106 Z2164 106),Z5781,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z2957 60),Z6857,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z907,Z4248,Z907,Z907⟩,⟨(R u93 Z1529 93),Z5160,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6184,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u120 Z3304 120),Z7137,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3615,(R (R Z7454 u16 16) u80 80),(R u8 Z146 8)⟩,⟨(R u88 Z1132 88),Z4496,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1822,Z5380,Z1822,Z1822⟩,⟨(R u49 Z2526 49),Z6536,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3859,(R Z7622 u64 64),(R u8 Z357 8)⟩,⟨Z1342,(R Z4925 u76 76),Z1342,Z1342⟩,⟨Z1954,Z5575,Z1954,Z1954⟩,⟨(R u120 Z2763 120),Z6769,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z587 u16 16),Z4135,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1430,Z5062,Z1430,Z1430⟩,⟨(R u106 Z2185 106),Z5996,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u60 Z3009 60),(R (R Z6935 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z962,Z4296,Z962,Z962⟩,⟨(R u29 Z1567 29),Z5213,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2325 109),Z6260,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3339,Z7254,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3359,(R (R Z7299 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z982,Z4320,Z982,Z982⟩,⟨(R u93 Z1582 93),Z5223,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2332 45),Z6288,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u8 Z159 8),Z3620,(R (R Z7459 u16 16) u80 80),(R u8 Z159 8)⟩,⟨Z1138,Z4518,Z1138,Z1138⟩,⟨Z1827,Z5406,Z1827,Z1827⟩,⟨(R u49 Z2531 49),Z6548,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3866,Z7701,(R (R u8 Z376 8) u24 24)⟩,⟨Z1347,(R Z4932 u76 76),Z1347,Z1347⟩,⟨Z1962,Z5598,Z1962,Z1962⟩,⟨(R u120 Z2773 120),(R (R Z6779 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4145,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1441,Z5071,Z1441,Z1441⟩,⟨Z2191,Z6006,Z2191,Z2191⟩,⟨Z3045,(R (R Z6940 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,Z7351,(R u65 Z34 65)⟩,⟨Z1009,Z4351,Z1009,Z1009⟩,⟨(R u88 Z1647 88),Z5252,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u109 Z2412 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3677,(R (R Z7476 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u88 Z1182 88),Z4556,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1846,Z5443,Z1846,Z1846⟩,⟨(R u49 Z2586 49),Z6606,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z480,Z3923,Z7739,Z480⟩,⟨Z1369,(R Z4956 u76 76),Z1369,Z1369⟩,⟨(R (R u39 Z1998 39) u47 47),Z5654,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6800,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R Z721 u80 80),Z4183,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1478 29),Z5103,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2223,Z6070,Z2223,Z2223⟩,⟨(R u60 Z3072 60),(R (R Z7053 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,(R (R Z7414 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u88 Z1034 88),Z4403,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1735,Z5313,Z1735,Z1735⟩,⟨Z2482,Z6360,Z2482,Z2482⟩⟩,⟨⟨Z290,Z3739,Z7513,Z290⟩,⟨Z1254,Z4615,Z1254,Z1254⟩,⟨Z1862,Z5497,Z1862,Z1862⟩,⟨Z2626,Z6664,Z2626,Z2626⟩⟩,⟨⟨Z519,(R Z4075 u76 76),Z7776,Z519⟩,⟨Z1401,(R Z4982 u76 76),Z1401,Z1401⟩,⟨(R u120 Z2070 120),Z5719,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u49 Z2895 49),Z6839,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4218,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1501 29),Z5133,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2250 60),Z6136,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3205,Z7082,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,(R (R Z7442 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1113,Z4452,Z1113,Z1113⟩,⟨Z1800,Z5352,Z1800,Z1800⟩,⟨(R u113 Z2514 113),(R Z6448 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3793,Z7562,(R u39 Z315 39)⟩,⟨Z1321,(R Z4909 u76 76),Z1321,Z1321⟩,⟨Z1937,Z5536,Z1937,Z1937⟩,⟨Z2742,Z6734,Z2742,Z2742⟩⟩,⟨⟨Z567,(R Z4114 u76 76),(R Z7841 u64 64),Z567⟩,⟨Z1419,(R Z5016 u76 76),Z1419,Z1419⟩,⟨(R u106 Z2173 106),Z5874,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u106 Z2982 106),Z6870,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z931,Z4264,Z931,Z931⟩,⟨(R u93 Z1534 93),Z5193,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2313 109),Z6208,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,(R (R Z7188 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,(R (R Z7305 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z986,Z4327,Z986,Z986⟩,⟨(R Z1604 u127 127),Z5229,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2339 45),(R (R Z6305 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z177,Z3637,(R (R Z7463 u16 16) u80 80),Z177⟩,⟨Z1160,Z4530,Z1160,Z1160⟩,⟨Z1831,Z5420,Z1831,Z1831⟩,⟨(R u113 Z2551 113),Z6564,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,Z7706,(R u1 Z408 1)⟩,⟨Z1351,(R Z4939 u76 76),Z1351,Z1351⟩,⟨Z1970,Z5606,Z1970,Z1970⟩,⟨Z2777,(R (R Z6784 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4151,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1461 u124 124),Z5083,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2203,Z6020,Z2203,Z2203⟩,⟨(R Z3049 u124 124),(R (R Z6944 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,(R (R Z7400 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z1018,Z4364,Z1018,Z1018⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5262,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z6330 u16 16) u80 80),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨Z247,Z3688,(R (R Z7481 u16 16) u80 80),Z247⟩,⟨Z1200,Z4571,Z1200,Z1200⟩,⟨Z1850,Z5455,Z1850,Z1850⟩,⟨(R u49 Z2590 49),Z6620,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4052 u76 76),Z7743,(R u106 Z492 106)⟩,⟨Z1380,(R Z4964 u76 76),Z1380,Z1380⟩,⟨Z2030,Z5663,Z2030,Z2030⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6810,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4194,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u93 Z1486 93),Z5109,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2231,Z6080,Z2231,Z2231⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7069 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R (R Z7418 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u29 Z1057 29),Z4426,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1750,Z5322,Z1750,Z1750⟩,⟨(R Z2486 u80 80),Z6388,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z294 u72 72),Z3759,Z7525,(R Z294 u72 72)⟩,⟨Z1278,Z4676,Z1278,Z1278⟩,⟨Z1866,Z5511,Z1866,Z1866⟩,⟨(R Z2651 u56 56),Z6680,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z536,(R Z4083 u76 76),Z7800,Z536⟩,⟨Z1407,(R Z4991 u76 76),Z1407,Z1407⟩,⟨(R u45 Z2095 45),Z5741,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2928 113),Z6846,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4230,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),Z5143,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2260,Z6154,Z2260,Z2260⟩,⟨Z3209,Z7119,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R (R Z7446 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z1118 u24 24),Z4471,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1814 u103 103),Z5363,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2518 113),Z6508,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3811,Z7582,(R Z347 u72 72)⟩,⟨Z1328,(R Z4915 u76 76),Z1328,Z1328⟩,⟨Z1945,Z5545,Z1945,Z1945⟩,⟨Z2754,Z6741,Z2754,Z2754⟩⟩,⟨⟨Z574,Z4123,Z574,Z574⟩,⟨(R u60 Z1423 60),(R Z5027 u76 76),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2177 106),Z5968,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u106 Z2992 106),(R Z6883 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z936,Z4276,Z936,Z936⟩,⟨(R u29 Z1554 29),Z5199,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2317 109),Z6228,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3323,(R (R Z7193 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,Z7314,(R u65 Z25 65)⟩,⟨Z992,Z4332,Z992,Z992⟩,⟨(R (R Z1629 u16 16) u64 64),Z5237,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2359 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3644,(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z190 u72 72)⟩,⟨(R Z1172 u24 24),Z4534,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1835,Z5426,Z1835,Z1835⟩,⟨(R u113 Z2555 113),Z6580,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3879,(R Z7711 u64 64),(R u65 Z446 65)⟩,⟨Z1355,(R Z4943 u76 76),Z1355,Z1355⟩,⟨Z1974,Z5615,Z1974,Z1974⟩,⟨(R u63 (R u39 Z2801 39) 63),(R (R Z6788 u16 16) u80 80),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R Z694 u16 16),Z4156,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5090,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R Z2211 u47 47),Z6036,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u60 Z3055 60),(R Z6991 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,(R (R Z7404 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1023,Z4377,Z1023,Z1023⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5271,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6340 u16 16) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z256,Z3718,(R (R Z7486 u16 16) u80 80),Z256⟩,⟨(R u88 Z1232 88),Z4584,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1854,Z5464,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z6632,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4058 u76 76),(R Z7753 u64 64),(R u106 Z504 106)⟩,⟨Z1389,(R Z4969 u76 76),Z1389,Z1389⟩,⟨(R u39 Z2035 39),Z5674,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2880 120),Z6830,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z772 u80 80),Z4206,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1490 93),Z5117,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2237,Z6096,Z2237,Z2237⟩,⟨Z3158,(R (R Z7074 u16 16) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3530,(R (R Z7434 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),Z4431,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 Z1756 106),Z5330,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2506 113),Z6412,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z298,Z3763,Z7535,Z298⟩,⟨(R u93 Z1292 93),Z4702,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1871,Z5519,Z1871,Z1871⟩,⟨(R Z2678 u124 124),(R Z6700 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z555,(R Z4088 u76 76),Z7805,Z555⟩,⟨Z1411,(R Z4997 u76 76),Z1411,Z1411⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5759,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2946,Z6850,Z2946,Z2946⟩⟩,⟨⟨Z900,Z4236,Z900,Z900⟩,⟨(R u29 Z1509 29),Z5152,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u106 Z2270 106),(R Z6168 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7126,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,(R (R Z7451 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u88 Z1124 88),Z4492,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1819,Z5373,Z1819,Z1819⟩,⟨(R u49 Z2523 49),Z6524,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3830,(R Z7611 u64 64),(R (R Z351 u72 72) u103 103)⟩,⟨Z1335,(R Z4922 u76 76),Z1335,Z1335⟩,⟨Z1950,Z5554,Z1950,Z1950⟩,⟨(R Z2758 u56 56),(R (R Z6749 u16 16) u80 80),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z581,Z4130,Z581,Z581⟩,⟨Z1427,Z5058,Z1427,Z1427⟩,⟨(R u106 Z2182 106),Z5980,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6907,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z958,Z4291,Z958,Z958⟩,⟨(R u29 Z1564 29),Z5209,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2321 109),Z6244,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3333,(R (R Z7199 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3434,Z7344,(R u65 Z29 65)⟩,⟨Z999,Z4346,Z999,Z999⟩,⟨(R u88 Z1637 88),Z5245,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2363 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z194,Z3656,(R (R Z7471 u16 16) u80 80),Z194⟩,⟨(R u88 Z1178 88),Z4546,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1840,Z5434,Z1840,Z1840⟩,⟨Z2575,Z6596,Z2575,Z2575⟩⟩,⟨⟨Z460,Z3883,(R Z7732 u64 64),Z460⟩,⟨Z1359,(R Z4952 u76 76),Z1359,Z1359⟩,⟨(R u39 Z1983 39),Z5638,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z715,Z4170,Z715,Z715⟩,⟨(R u29 Z1473 29),Z5096,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2217,Z6060,Z2217,Z2217⟩,⟨(R u60 Z3062 60),Z7011,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,(R (R Z7408 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z1029,Z4386,Z1029,Z1029⟩,⟨Z1712,Z5280,Z1712,Z1712⟩,⟨Z2472,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u8 Z263 8),Z3733,Z7492,(R u8 Z263 8)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4602,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1858,Z5475,Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z6648,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z513,(R Z4071 u76 76),Z7769,Z513⟩,⟨Z1393,(R Z4977 u76 76),Z1393,Z1393⟩,⟨(R u8 Z2045 8),Z5708,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6835,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z830,Z4212,Z830,Z830⟩,⟨(R u93 Z1497 93),Z5125,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2241,(R (R Z6112 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7078 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3538,(R (R Z7438 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1101,Z4446,Z1101,Z1101⟩,⟨(R u39 Z1782 39),Z5340,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2510 113),Z6432,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z3769,Z7548,(R u39 (R u8 Z307 8) 39)⟩,⟨Z1309,(R Z4905 u76 76),Z1309,Z1309⟩,⟨(R u109 Z1906 109),Z5526,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4100 u76 76),(R Z7817 u64 64),(R Z560 u76 76)⟩,⟨Z1415,(R Z5006 u76 76),Z1415,Z1415⟩,⟨(R u106 Z2166 106),Z5802,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 Z2959 60),Z6858,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z908,Z4254,Z908,Z908⟩,⟨(R u93 Z1530 93),Z5163,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2298 45),Z6192,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u120 Z3305 120),Z7148,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3616,(R (R Z7455 u16 16) u80 80),(R u8 Z147 8)⟩,⟨(R u88 Z1133 88),Z4506,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1823,Z5384,Z1823,Z1823⟩,⟨(R u49 Z2527 49),Z6538,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3860,(R Z7696 u64 64),(R u8 Z360 8)⟩,⟨Z1343,(R Z4926 u76 76),Z1343,Z1343⟩,⟨Z1956,Z5579,Z1956,Z1956⟩,⟨(R u120 Z2764 120),Z6770,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z588 u16 16),Z4138,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1431 60),Z5063,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u106 Z2186 106),Z5998,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u63 Z3011 63),(R (R Z6936 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z967,Z4306,Z967,Z967⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5216,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2326 109),Z6264,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3341,(R (R Z7293 u16 16) u80 80),Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37977 ok37977)
