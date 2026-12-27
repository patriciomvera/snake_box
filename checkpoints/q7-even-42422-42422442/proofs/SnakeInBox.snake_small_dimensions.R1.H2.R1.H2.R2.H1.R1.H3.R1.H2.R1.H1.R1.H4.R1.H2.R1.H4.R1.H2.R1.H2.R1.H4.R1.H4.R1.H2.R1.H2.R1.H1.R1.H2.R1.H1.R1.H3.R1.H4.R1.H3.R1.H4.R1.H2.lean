import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s31564 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293523) (lf 57349) (lf 57349)) (node (lf 127554490237064) (lf 6641611576436974796824) (lf 127554490237064) (lf 127554490237064)) (node (lf 119311039013001) (lf 1130485978969063432) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241445) (lf 82473304375316) (lf 15638241445) (lf 15638241445))) (node (node (lf 110511187370119) (lf 3506559) (lf 110511187370119) (lf 110511187370119)) (node (lf 64325255864341) (lf 7084360466799689891884) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206733) (lf 16845832248) (lf 15101206733) (lf 15101206733)) (node (lf 7449960527) (lf 134153572876356) (lf 7449960527) (lf 7449960527))) (node (node (lf 117108257235091) (lf 107214061289518) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526425) (lf 900815588220796974) (lf 12953526425) (lf 12953526425)) (node (lf 135804116066455) (lf 1130531064315183192) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805122822326) (lf 9076689904751377694788) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 828746454143238280) (lf 1008911876090257472) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926681115941660810297348) (lf 918834384776822838) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305037) (lf 9002947931467330224136) (lf 15101305037) (lf 15101305037)) (lf 3408159))) (node (node (node (lf 1597579) (lf 3539291) (lf 1597579) (lf 1597579)) (node (lf 3020201997) (lf 8264952076524132401176) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 1130493675819008012) (lf 1679437) (lf 1679437)) (node (lf 7986798663) (lf 7305739397988488773654) (lf 7986798663) (lf 7986798663))) (node (node (lf 5167751181) (lf 918841536568459288) (lf 5167751181) (lf 5167751181)) (node (lf 9002839869819446395028) (lf 7379562415175108132908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 1130531060825522212) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753462198504) (lf 129756868477016) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 30238247673875) (lf 918833285130903604) (lf 30238247673875) (lf 30238247673875)) (node (lf 1548349) (lf 9298122879135705120814) (lf 1548349) (lf 1548349)) (node (lf 5973401625) (lf 140754334679156) (lf 5973401625) (lf 5973401625)) (node (lf 2056427) (lf 9002947965552190685254) (lf 2056427) (lf 2056427))) (node (node (lf 19193315342) (lf 1135017068199903304) (lf 19193315342) (lf 19193315342)) (node (lf 127008023060679) (lf 7896107289032050409536) (lf 127008023060679) (lf 127008023060679)) (node (lf 193520556802128) (lf 134149814779916) (lf 193520556802128) (lf 193520556802128)) (lf 3326247))) (node (node (node (lf 13221568645) (lf 3211625) (lf 13221568645) (lf 13221568645)) (node (lf 3154468879) (lf 9298023787849274884120) (lf 3154468879) (lf 3154468879)) (node (lf 130306155323589) (lf 1130511268139532302) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908967) (lf 108862657576996) (lf 1908967) (lf 1908967))) (node (node (lf 95667109314694) (lf 878300894926897196) (lf 95667109314694) (lf 95667109314694)) (node (lf 105015777091735) (lf 8265060173910305767468) (lf 105015777091735) (lf 105015777091735)) (node (lf 134705007206549) (lf 1130512370469748792) (lf 134705007206549) (lf 134705007206549)) (node (lf 64329148440629) (lf 17181868148) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 118209782145159) (lf 1135014320561684532) (lf 118209782145159) (lf 118209782145159)) (node (lf 2072765) (lf 9298023803242437673012) (lf 2072765) (lf 2072765)) (node (lf 123709622493385) (lf 7674521149379438624776) (lf 123709622493385) (lf 123709622493385)) (node (lf 17249050849) (lf 9076870055333542608976) (lf 17249050849) (lf 17249050849))) (node (node (lf 12148056197) (lf 116561319460942) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453641) (lf 9298122889031309770816) (lf 44535120453641) (lf 44535120453641)) (node (lf 876647) (lf 108861181181966) (lf 876647) (lf 876647)) (lf 3522875))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 532527) (lf 7896161310237346398232) (lf 532527) (lf 532527)) (node (lf 61028197523471) (lf 1130531059751780372) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429788191944845590572) (lf 107764488110136) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1543675923) (lf 1008900880973979692) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 7822230230848925761582) (lf 35737953558553) (lf 35737953558553)) (node (lf 12618104419557713788998) (lf 1130538759554515012) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1103514964915290292) (lf 9076897053841562697766) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 48932092846101) (lf 900825483422728227) (lf 48932092846101) (lf 48932092846101)) (node (lf 614467) (lf 8265105214304626065460) (lf 614467) (lf 614467)) (node (lf 2056413) (lf 7969822176946659196936) (lf 2056413) (lf 2056413)) (lf 3178761)) (node (node (lf 127005875364007) (lf 1135024762163740739) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 7896161338824648720460) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990819) (lf 7305793436785970806798) (lf 1990819) (lf 1990819)) (lf 3375433)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 7527055291976643887128) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 1130504670667014152) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 118757188632596) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490004101) (lf 783709901133471768) (lf 13490004101) (lf 13490004101)) (node (lf 93091568007182266614972436) (lf 7822230229749414133804) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5704933395) (lf 16846094424) (lf 5704933395) (lf 5704933395)) (node (lf 16040911023) (lf 118760544075846) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147957909) (lf 1008913530592428078) (lf 12147957909) (lf 12147957909)) (node (lf 172627352502314) (lf 7822338317239982850094) (lf 172627352502314) (lf 172627352502314)) (node (lf 9076770979996205891734) (lf 1130538760896692312) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913337) (lf 9002947964452679057476) (lf 7986913337) (lf 7986913337))) (node (node (lf 972878684850667656) (lf 1135014321366990912) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 117111478853765) (lf 9298077847537477845046) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980353237) (lf 1153040260990173192) (lf 16980353237) (lf 16980353237)) (lf 3522847))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 7527091320773662916632) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 1130517865075179532) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 8560181045397803286550) (lf 15638257863) (lf 15638257863))) (node (node (lf 13758472325) (lf 954870333587488792) (lf 13758472325) (lf 13758472325)) (node (lf 31339772796967) (lf 7896071249239915102252) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974708232082422267924) (lf 1130538757407031332) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140753327947984) (lf 17181638744) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 47832447000599) (lf 98961281540148) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074925) (lf 7527091336166825705524) (lf 4094074925) (lf 4094074925)) (node (lf 5973385289) (lf 7674476113383164837896) (lf 5973385289) (lf 5973385289)) (node (lf 1711436585662906428) (lf 9076770970644182138950) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 417827) (lf 112155421147203) (lf 417827) (lf 417827)) (node (lf 1035945575462789314) (lf 7822338327135587500096) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 141302345490641) (lf 7969876222341210996748) (lf 141302345490641) (lf 141302345490641)) (lf 3326257))) (node (node (node (lf 11074183301) (lf 3195245) (lf 11074183301) (lf 11074183301)) (node (lf 7449468943) (lf 7896107267041817853976) (lf 7449468943) (lf 7449468943)) (node (lf 130305886822541) (lf 1130531059349127182) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960523) (lf 134151425392676) (lf 7449960523) (lf 7449960523))) (node (node (lf 11678113926) (lf 864785690951942188) (lf 11678113926) (lf 11678113926)) (node (lf 135802102669463) (lf 1008900880974069804) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834406036) (lf 1130533261190987832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852433461) (lf 7969885242734605287460) (lf 7852433461) (lf 7852433461))) (node (node (lf 7896026202252887867526) (lf 107214598160438) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565935550638) (lf 9298059832039456702516) (lf 105565935550638) (lf 105565935550638)) (node (lf 1008925627905638600) (lf 101164197019656) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304157438144) (lf 9076843038133824847960) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8412526040113556504708) (lf 123158389325902) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 8265060189303468556360) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925349) (lf 129751902421006) (lf 1925349) (lf 1925349)) (lf 3440961))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 3691421747) (lf 9298167903037351002136) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 1130504671606538262) (lf 1712209) (lf 1712209)) (node (lf 15906726061) (lf 127555697705016) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 1135014320024813612) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 819750794927980590) (lf 4362543157) (lf 4362543157)) (node (lf 119311441748167) (lf 1130531063107223622) (lf 119311441748167) (lf 119311441748167)) (node (lf 974963) (lf 9076689898154307928120) (lf 974963) (lf 974963))) (node (node (lf 10330573028832560988168) (lf 918839888039215168) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1663171) (lf 7527136373262611120182) (lf 1663171) (lf 1663171)) (node (lf 1728715) (lf 7969876220142187741192) (lf 1728715) (lf 1728715)) (lf 3457291)) (node (node (lf 12416508069) (lf 1135030264486920288) (lf 12416508069) (lf 12416508069)) (node (lf 128107132035271) (lf 9298122895628379537484) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852597349) (lf 7674737325460087685134) (lf 7852597349) (lf 7852597349)) (lf 3375437)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 15772000427) (lf 8264925054926368129048) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443753096) (lf 1130522262853320712) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1892455) (lf 7969930269934786052116) (lf 1892455) (lf 1892455))) (node (node (lf 9814001136676590682123) (lf 878300893584719896) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 103916265447589) (lf 7084369473998944649260) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 16846323828) (lf 14295916691) (lf 14295916691)) (node (lf 16040960209) (lf 118761215164496) (lf 16040960209) (lf 16040960209))) (node (node (lf 117110136316053) (lf 819754099167117364) (lf 117110136316053) (lf 117110136316053)) (node (lf 2056381) (lf 954858784151945262) (lf 2056381) (lf 2056381)) (node (lf 53332287348821) (lf 1130538761970434152) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852597337) (lf 8781623064364780814404) (lf 7852597337) (lf 7852597337))) (node (node (lf 14765162636) (lf 109962102161480) (lf 14765162636) (lf 14765162636)) (node (lf 7822338331541218279556) (lf 1135007169977630774) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2072797) (lf 7674485122781442850828) (lf 2072797) (lf 2072797)) (lf 3260709))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884109) (lf 8264961083723387158552) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344237589254090412032012) (lf 1130534357749841932) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911015) (lf 8560262110191096102934) (lf 16040911015) (lf 16040911015))) (node (node (lf 122891) (lf 1008913529116033048) (lf 122891) (lf 122891)) (node (lf 30239992635415) (lf 900814488709169196) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530389) (lf 1130517866820010022) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986896947) (lf 17181769832) (lf 7986896947) (lf 7986896947))) (node (node (lf 5838921751) (lf 954870335466537012) (lf 5838921751) (lf 5838921751)) (node (lf 12953559213) (lf 8264961099116549947444) (lf 12953559213) (lf 12953559213)) (node (lf 6510288921) (lf 9076437670186895654920) (lf 6510288921) (lf 6510288921)) (node (lf 141304224719069) (lf 9076870049835984470086) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1466531) (lf 954875284275494988) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 954868679756595264) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 141302345441489) (lf 8560262104693537964044) (lf 141302345441489) (lf 141302345441489)) (lf 3424565))) (node (node (node (lf 1543577607) (lf 3244399) (lf 1543577607) (lf 1543577607)) (node (lf 855780147877691534) (lf 7822338305145354944536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707800064226900869260) (lf 1130485979774369812) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15772246187) (lf 107763280150566) (lf 15772246187) (lf 15772246187))) (node (node (lf 122889) (lf 918828892922937388) (lf 122889) (lf 122889)) (node (lf 9076653869361651925142) (lf 8265105209906579554348) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 140754334187576) (lf 1761367) (lf 1761367)) (node (lf 134706483601589) (lf 7969822193439333613606) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 13745439023113) (lf 963870381587218467) (lf 13745439023113) (lf 13745439023113)) (node (lf 141300197744825) (lf 8265060178308352278580) (lf 141300197744825) (lf 141300197744825)) (node (lf 1008925627771322520) (lf 118756383326216) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3260675) (lf 9076897081329353392216) (lf 3260675) (lf 3260675))) (node (node (lf 10847144907794593103878) (lf 963886881576763476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 1135017065582280776) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925351) (lf 17181032462) (lf 1925351) (lf 1925351)) (lf 3178821))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (node (lf 16308936883) (lf 7379481350381815316524) (lf 16308936883) (lf 16308936883)) (node (lf 53331750412361) (lf 1130522263792844822) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676909) (lf 135252279214136) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 864786790262095907) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 9297978763947629002798) (lf 12416639157) (lf 12416639157)) (node (lf 122610110881943) (lf 1130538759688732742) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 9076770962947600744504) (lf 7986667575) (lf 7986667575))) (node (node (lf 119307280507029) (lf 105558351306816) (lf 119307280507029) (lf 119307280507029)) (node (lf 42336097181701) (lf 8265006136212335362102) (lf 42336097181701) (lf 42336097181701)) (node (lf 1810525) (lf 7674737322161552801800) (lf 1810525) (lf 1810525)) (lf 3195157)) (node (node (lf 15637880999) (lf 7084324427007554584600) (lf 15637880999) (lf 15637880999)) (node (lf 128106595147913) (lf 1135024762163740750) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693637) (lf 8707800029585975410702) (lf 7315693637) (lf 7315693637)) (lf 3490125)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 7379508360984463310872) (lf 1417261) (lf 1417261)) (node (lf 99740291179273090748661770) (lf 1130537656016338952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274535) (lf 118757322850326) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 878307490654584856) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 7822239236948668891180) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 1130504672546062372) (lf 1744981) (lf 1744981)) (node (lf 17248919785) (lf 134154378182736) (lf 17248919785) (lf 17248919785))) (node (node (lf 117110136283269) (lf 900818892459933748) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466539) (lf 7896161322331974303790) (lf 1466539) (lf 1466539)) (node (lf 6510288983) (lf 1130537662861443182) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862694456) (lf 1153049061109858372) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 19193315342) (lf 954873085252239432) (lf 19193315342) (lf 19193315342)) (node (lf 1630279) (lf 9298167919530025418806) (lf 1630279) (lf 1630279)) (node (lf 53332555800657) (lf 107761535320076) (lf 53332555800657) (lf 53332555800657)) (lf 3211559))) (node (node (node (lf 4630814725) (lf 3260771) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763674252) (lf 864774696573861912) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724082885) (lf 16845488142) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266164902) (lf 9076897045045469675542) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301985295) (lf 783720896249823267) (lf 5301985295) (lf 5301985295)) (node (lf 11437512781245968695318) (lf 9298059827641410191404) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 121510599237781) (lf 1130534359494672422) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880243) (lf 134156391448686) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615582834823) (lf 1008905279020490804) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548469) (lf 864790089736650804) (lf 1548469) (lf 1548469)) (node (lf 119311441764505) (lf 6789068426640514777096) (lf 119311441764505) (lf 119311441764505)) (node (lf 25636552814) (lf 8707836094666878156880) (lf 25636552814) (lf 25636552814))) (node (node (lf 10773348927598900822020) (lf 1008918479804039244) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259987013) (lf 7896161332227578953792) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153045214564909264) (lf 90169483231246) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3506487))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 1071961176664227982) (lf 954846689524039704) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028331806791) (lf 1130504671472320532) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792429645) (lf 130853024677926) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5435924489) (lf 954857684640227372) (lf 5435924489) (lf 5435924489)) (node (lf 1515577) (lf 7084360467899201519662) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 1130531062973005892) (lf 65426915254295) (lf 65426915254295)) (node (lf 134705544077493) (lf 1153035864956862502) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 48929945346057) (lf 1008906378532118582) (lf 48929945346057) (lf 48929945346057)) (node (lf 140750441922744) (lf 1135006070466002996) (lf 140750441922744) (lf 140750441922744)) (node (lf 190221686292554) (lf 134149546344456) (lf 190221686292554) (lf 190221686292554)) (node (lf 3416479) (lf 1153056760912593012) (lf 3416479) (lf 3416479))) (node (node (lf 15503581351) (lf 1135023662652096579) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874249) (lf 954875276826361932) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 1153012773601722382) (lf 1990891) (lf 1990891)) (lf 3162439))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 8929043885775664726162) (lf 7895990184446622285868) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 1130537656955863062) (lf 6510223437) (lf 6510223437)) (node (lf 139104127590605) (lf 118760409858116) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10182836929063844724740) (lf 918829992434565166) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416639129) (lf 7822284274044454305838) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 1130533262801600592) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805928259798) (lf 7674737355146901635140) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 101715094446217) (lf 954870336271843392) (lf 101715094446217) (lf 101715094446217)) (node (lf 55530505150469) (lf 7822320307239519846454) (lf 55530505150469) (lf 55530505150469)) (node (lf 6241820749) (lf 9076689871766028861448) (lf 6241820749) (lf 6241820749)) (lf 3424537)) (node (node (lf 15637717129) (lf 7822194189957278826520) (lf 15637717129) (lf 15637717129)) (node (lf 128107668906181) (lf 9298167937122211463254) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 8560262105793049591822) (lf 6778560549) (lf 6778560549)) (lf 3440975))))) (node (node (node (node (node (lf 548869) (lf 3342675) (lf 548869) (lf 548869)) (node (lf 1044936279761125512) (lf 6715398552731947221016) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128107132035209) (lf 16845438984) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 6789077440436839301140) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490004103) (lf 3539327) (lf 13490004103) (lf 13490004103)) (node (lf 64324987297813) (lf 7379508371979579588652) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206729) (lf 16845930564) (lf 15101206729) (lf 15101206729)) (node (lf 7449731119) (lf 135253084520516) (lf 7449731119) (lf 7449731119))) (node (node (lf 12147925139) (lf 954858784151855150) (lf 12147925139) (lf 12147925139)) (node (lf 864792845495992472) (lf 8265042160611307880494) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076798002144061571270) (lf 1130533263338471512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1112522164304265398) (lf 1153030369411907652) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972861642219094152) (lf 1008913531800387648) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 97926681115943859833552900) (lf 7822338321638029361206) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16980386013) (lf 1153035862943596552) (lf 16980386013) (lf 16980386013)) (lf 3440927))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 7315234853) (lf 9297969744653746339864) (lf 7315234853) (lf 7315234853)) (node (lf 59928551710789) (lf 1130504670935449612) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986798631) (lf 7674674279463350894614) (lf 7986798631) (lf 7986798631))) (node (node (lf 11610988683) (lf 83568118751256) (lf 11610988683) (lf 11610988683)) (node (lf 9002857884217955877012) (lf 7527136367765052981292) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632900) (lf 1130533259848810532) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 130857723298000) (lf 130856380121176) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1677910023) (lf 918841538447507508) (lf 1677910023) (lf 1677910023)) (node (lf 4362575925) (lf 9298167915131978907694) (lf 4362575925) (lf 4362575925)) (node (lf 53332287332425) (lf 140754334695542) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072701) (lf 1153035867104346182) (lf 2072701) (lf 2072701))) (node (node (lf 303139) (lf 1135017065582231619) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 8265042170506912530496) (lf 118210990497927) (lf 118210990497927)) (node (lf 193520556769360) (lf 135249326424076) (lf 193520556769360) (lf 193520556769360)) (lf 3457327))) (node (node (node (lf 10000375941) (lf 3228009) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 7527172385566955733016) (lf 7449468971) (lf 7449468971)) (node (lf 114912724033677) (lf 1130512367651176462) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908965) (lf 114360215797796) (lf 1908965) (lf 1908965))) (node (node (lf 9597698182) (lf 819749701120606252) (lf 9597698182) (lf 9597698182)) (node (lf 135802505339063) (lf 9298077842039919706156) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470204565) (lf 1130517868027969592) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566565) (lf 17181884534) (lf 8389566565) (lf 8389566565))) (node (node (lf 819738705199775878) (lf 864791194952532022) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953575607) (lf 900818886755680308) (lf 12953575607) (lf 12953575607)) (node (lf 123709622493337) (lf 7969669054559328321544) (lf 123709622493337) (lf 123709622493337)) (node (lf 17249050817) (lf 1153055658985029712) (lf 17249050817) (lf 17249050817))) (node (node (lf 15369412773) (lf 117653516173379) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745223) (lf 9298167925027583557696) (lf 57730333745223) (lf 57730333745223)) (node (lf 876611) (lf 114358739402766) (lf 876611) (lf 876611)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3539321) (lf 9597689991) (lf 9597689991)) (node (lf 532525) (lf 9298113859841822457880) (lf 532525) (lf 532525)) (node (lf 12322785372643846045710) (lf 1130537656821645332) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 13429720636300764741676) (lf 108863999754296) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5570224147) (lf 1008913530458210348) (lf 5570224147) (lf 5570224147)) (node (lf 4362543159) (lf 7896017207143898185774) (lf 4362543159) (lf 4362543159)) (node (lf 12617969311018801217558) (lf 140754334285892) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 9298262528114529304756) (lf 1153055656166457382) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 48932092846089) (lf 900825489529700416) (lf 48932092846089) (lf 48932092846089)) (node (lf 680003) (lf 9298122882434240004148) (lf 680003) (lf 680003)) (node (lf 1827027) (lf 1153022668803866632) (lf 1827027) (lf 1827027)) (lf 3211529)) (node (node (lf 127005338427527) (lf 1135024766928781398) (lf 127005338427527) (lf 127005338427527)) (node (lf 119310502125765) (lf 8265096220299510841420) (lf 119310502125765) (lf 119310502125765)) (node (lf 8929278100447367282850) (lf 7674728318260832927758) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408201)))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 1106053) (lf 1106053)) (node (lf 3154485291) (lf 783709903281045528) (lf 3154485291) (lf 3154485291)) (node (lf 8560226109437932765320) (lf 1130511267736879112) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 134150351650836) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490135177) (lf 783715955561054232) (lf 13490135177) (lf 13490135177)) (node (lf 93091568025198314593222676) (lf 7896017206044386557996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102158438002440724053245970) (lf 16846225512) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 131407344877742) (lf 127556637229126) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14295441557) (lf 1135002774548742190) (lf 14295441557) (lf 14295441557)) (node (lf 1564861) (lf 7896125293534955274286) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061472918) (lf 1130533264412213352) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986815065) (lf 1153035866970128452) (lf 7986815065) (lf 7986815065))) (node (node (lf 972878684850651272) (lf 918844286085726280) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 125908377247941) (lf 954863182198456374) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810645) (lf 9076842994153359736840) (lf 1810645) (lf 1810645)) (lf 3178789))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 819738700300075032) (lf 95119232770189) (lf 95119232770189)) (node (lf 59929625468997) (lf 1130522263121756172) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638257831) (lf 9002902903167637831702) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758734477) (lf 963853888912908312) (lf 13758734477) (lf 13758734477)) (node (lf 31339772698647) (lf 8265006130714777223212) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726246480931749908) (lf 1130504672680280102) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1990771) (lf 130857453863016) (lf 1990771) (lf 1990771))) (node (node (lf 3691175955) (lf 107214463942708) (lf 3691175955) (lf 3691175955)) (node (lf 8389107765) (lf 819754093462863924) (lf 8389107765) (lf 8389107765)) (node (lf 5973385241) (lf 78074452492296) (lf 5973385241) (lf 5973385241)) (node (lf 1711436585126035516) (lf 1153040265150922822) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1351843) (lf 112163272900684) (lf 1351843) (lf 1351843)) (node (lf 963880284776317062) (lf 7896125303430559924288) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 123709890961617) (lf 8560172032700990390284) (lf 123709890961617) (lf 123709890961617)) (lf 3277107))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 61026049777679) (lf 8265042148516679974936) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629901) (lf 1130533258372415502) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040960235) (lf 135250937036836) (lf 16040960235) (lf 16040960235))) (node (node (lf 95667109314694) (lf 900814494413422636) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968320663) (lf 1135001672419491884) (lf 135801968320663) (lf 135801968320663)) (node (lf 9002984002601856041108) (lf 1130534360702631992) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329169461) (lf 8560262117887677497380) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870386017198214) (lf 954863187500105782) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1581121) (lf 918833285265195060) (lf 1581121) (lf 1581121)) (node (lf 1008925627905638552) (lf 107761266884616) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3187075) (lf 1153049062452035672) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 138546787237955) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 9298077857433082495048) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 130851414065166) (lf 1990885) (lf 1990885)) (lf 3506497))) (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (node (lf 92487031301390908245950482) (lf 6641611587432091074604) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523156041) (lf 1130511268676403222) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639757) (lf 129754720993336) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161191059) (lf 810743601377476654) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 7822239238048180518958) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 1130533262130511942) (lf 135804250415315) (lf 135804250415315)) (node (lf 974951) (lf 1153030368606601272) (lf 974951) (lf 974951))) (node (node (lf 10330573028832560971784) (lf 918839882200670272) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1728707) (lf 864791189248278582) (lf 1728707) (lf 1728707)) (node (lf 2056403) (lf 8560172030501967134728) (lf 2056403) (lf 2056403)) (lf 3490059)) (node (node (lf 11208532105) (lf 6420241640352802766872) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614601) (lf 9298167931624653324364) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258181) (lf 7969885230639977381902) (lf 7047258181) (lf 7047258181)) (lf 3391821)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 9297942723055982067736) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 1130531058946473992) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 101165136543766) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 819744752580083736) (lf 9597722763) (lf 9597722763)) (node (lf 101716973625493) (lf 7379517379178834346028) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 16846340214) (lf 16309215443) (lf 16309215443)) (node (lf 17248936169) (lf 127557308317776) (lf 17248936169) (lf 17248936169))) (node (node (lf 12147925125) (lf 878301994975412276) (lf 12147925125) (lf 12147925125)) (node (lf 1564851) (lf 963865983540903982) (lf 1564851) (lf 1564851)) (node (lf 48934106603593) (lf 1130534364192292972) (lf 48934106603593) (lf 48934106603593)) (node (lf 7852597305) (lf 9076770969544670511172) (lf 7852597305) (lf 7852597305))) (node (node (lf 14765490324) (lf 109956397858883) (lf 14765490324) (lf 14765490324)) (node (lf 8412634141899923931268) (lf 9298113876334496874550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101321431) (lf 7969669056758351577100) (lf 15101321431) (lf 15101321431)) (lf 3309861))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 846771849111306380) (lf 9297978751853001097240) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827885064449117683724) (lf 1130537656284774412) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781959) (lf 9002983967960930648086) (lf 16577781959) (lf 16577781959))) (node (node (lf 122887) (lf 1134996726496591896) (lf 122887) (lf 122887)) (node (lf 65424633159703) (lf 7822320301741961707564) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 1130522264866586662) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896691) (lf 134156257230956) (lf 16577896691) (lf 16577896691))) (node (node (lf 84023517546404981246148614) (lf 963869287243235380) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1581245) (lf 9297978767246163886132) (lf 1581245) (lf 1581245)) (node (lf 5973286937) (lf 1152999579059339272) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345000124) (lf 9076897071433748742214) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351717) (lf 963882476215304259) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 963875879145553984) (lf 1646665) (lf 1646665)) (node (lf 1013431976714764496) (lf 82472901722126) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3359031))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260774) (lf 7896125281440327368728) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898132620) (lf 16845537300) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023324234301610) (lf 114360350015526) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435940873) (lf 918828887084392492) (lf 5435940873) (lf 5435940873)) (node (lf 9076626847213796245654) (lf 9298122878036193493036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106587207) (lf 1130512371275055172) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664461525) (lf 9076626837863919976486) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31337759301653) (lf 963870381587324982) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115624304824) (lf 9298077846437966217268) (lf 106115624304824) (lf 106115624304824)) (node (lf 761939) (lf 127552476479496) (lf 761939) (lf 761939)) (node (lf 3293443) (lf 1153055659521900632) (lf 3293443) (lf 3293443))) (node (node (lf 10847144912192639614982) (lf 1008922871206674499) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 9298113886230101524552) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 6789140487533087719438) (lf 1990887) (lf 1990887)) (lf 3195205))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (node (lf 12282388627) (lf 7527055302971760164908) (lf 12282388627) (lf 12282388627)) (node (lf 5436465225) (lf 1130531059885998102) (lf 5436465225) (lf 5436465225)) (node (lf 16980484301) (lf 17181376568) (lf 16980484301) (lf 16980484301))) (node (node (lf 46732801122323) (lf 864786796906020910) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107974297) (lf 7379562416274619760686) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804250415303) (lf 140754334302278) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 1153040264211398712) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462601) (lf 107215269249088) (lf 101715094462601) (lf 101715094462601)) (node (lf 46734143692805) (lf 9298023804341949300790) (lf 46734143692805) (lf 46734143692805)) (node (lf 6510321749) (lf 7969885227341442498568) (lf 6510321749) (lf 6510321749)) (lf 3277077)) (node (node (lf 15637733513) (lf 7379472332187444281368) (lf 15637733513) (lf 15637733513)) (node (lf 119311039013061) (lf 1135030259721961550) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693605) (lf 9002947934765865107470) (lf 7315693605) (lf 7315693605)) (lf 3539277)))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 3020251173) (lf 7527082313574408159256) (lf 3020251173) (lf 3020251173)) (node (lf 15772262603) (lf 1130538755527983112) (lf 15772262603) (lf 15772262603)) (node (lf 7986864231) (lf 134150485868566) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624270987) (lf 900803493190197272) (lf 13624270987) (lf 13624270987)) (node (lf 6936804533563976614036) (lf 7896026213243641315372) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135158341) (lf 1130511269615927332) (lf 64327135158341) (lf 64327135158341)) (node (lf 15906709713) (lf 135253889826896) (lf 15906709713) (lf 15906709713))) (node (node (lf 7822230218758660702340) (lf 900818886352986164) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056371) (lf 8265096203806836424750) (lf 2056371) (lf 2056371)) (node (lf 53332287348761) (lf 1130538762373087342) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693417238545760312) (lf 1153055658179723332) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 19193315342) (lf 963880277192015939) (lf 19193315342) (lf 19193315342)) (node (lf 47834058006599) (lf 7527172407557188288576) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585320401323098192) (lf 114358605185036) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3309923) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763625100) (lf 7822284261949826400280) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724082829) (lf 1130493675953225742) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908841) (lf 1153056754604359702) (lf 1908841) (lf 1908841))) (node (node (lf 5301723147) (lf 783720904101576748) (lf 5301723147) (lf 5301723147)) (node (lf 101717107957927) (lf 918828887218683948) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771141) (lf 1130537658029604902) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056519836713138) (lf 135255903092846) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118207768879239) (lf 1008913530995081268) (lf 118207768879239) (lf 118207768879239)) (node (lf 16980091061) (lf 7822284277342989189172) (lf 16980091061) (lf 16980091061)) (node (lf 123709622509769) (lf 7969660047360073564168) (lf 123709622509769) (lf 123709622509769)) (node (lf 3129462) (lf 8781623070961850581072) (lf 3129462) (lf 3129462))) (node (node (lf 12148121765) (lf 1135019264605519939) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 8265096213702441074752) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153045214430691536) (lf 91268994875406) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3359035))) (node (node (node (lf 4764852231) (lf 3252619) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 963853888912998424) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523106831) (lf 1130511268542185492) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792429613) (lf 134151559610406) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 663565) (lf 954870334929666092) (lf 663565) (lf 663565)) (node (lf 35737953558581) (lf 7379508373079091216430) (lf 35737953558581) (lf 35737953558581)) (node (lf 47834326425623) (lf 1130533261996294212) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135041812513980628) (lf 8560262118987189125158) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48932092846103) (lf 1008913531129298998) (lf 48932092846103) (lf 48932092846103)) (node (lf 140750441906360) (lf 7896161325630509187124) (lf 140750441906360) (lf 140750441906360)) (node (lf 1827037) (lf 135249057988616) (lf 1827037) (lf 1827037)) (lf 3449251)) (node (node (lf 12282290311) (lf 1135023667417153620) (lf 12282290311) (lf 12282290311)) (node (lf 57730333745161) (lf 963882476215320652) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925315) (lf 7231952417295469838350) (lf 1925315) (lf 1925315)) (lf 3211591))) (node (node (node (lf 4899151881) (lf 3408255) (lf 4899151881) (lf 4899151881)) (node (lf 1482805) (lf 8264925065921484406828) (lf 1482805) (lf 1482805)) (node (lf 6510223433) (lf 1130538756467507222) (lf 6510223433) (lf 6510223433)) (node (lf 139104127393965) (lf 127556503011396) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 83418980840614172431630340) (lf 918829986596020270) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953526453) (lf 7896071250339426730030) (lf 12953526453) (lf 12953526453)) (node (lf 118211661586583) (lf 1130534362313244752) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805928259766) (lf 7969885260326791331908) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 119307280490633) (lf 963875879145439267) (lf 119307280490633) (lf 119307280490633)) (node (lf 97926681115943860034904130) (lf 7896107283534492270646) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8389369941) (lf 1153030365385375752) (lf 8389369941) (lf 8389369941)) (lf 3490073)) (node (node (lf 15637880969) (lf 7895981166252251250712) (lf 15637880969) (lf 15637880969)) (node (lf 119310502109321) (lf 1130480481410842632) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906709733) (lf 9002983963562884136974) (lf 15906709733) (lf 15906709733)) (lf 3457359))))) (node (node (node (node (node (lf 548871) (lf 3375445) (lf 548871) (lf 548871)) (node (lf 127555698213000) (lf 7084333434206809341976) (lf 127555698213000) (lf 127555698213000)) (node (lf 128107668906121) (lf 1130493675550572552) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676933) (lf 7969669061156398088212) (lf 15906676933) (lf 15906676933))) (node (node (lf 10268778629) (lf 774708756306296856) (lf 10268778629) (lf 10268778629)) (node (lf 93091568025198314593337380) (lf 7527082324569524437036) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329734856) (lf 16845946950) (lf 123159329734856) (lf 123159329734856)) (node (lf 13503516619794991923246) (lf 17181474884) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295408787) (lf 963865983540813870) (lf 14295408787) (lf 14295408787)) (node (lf 499763) (lf 9298059828740921819182) (lf 499763) (lf 499763)) (node (lf 8191327264458147414166) (lf 1130534362850115672) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913385) (lf 7969930296323065118788) (lf 7986913385) (lf 7986913385))) (node (node (lf 972878684850667668) (lf 1135012670153392192) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 117111747322053) (lf 7896125297933001785398) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843421) (lf 8560262102494514708488) (lf 1843421) (lf 1843421)) (lf 3473695))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 7315365933) (lf 7084369463003828371480) (lf 7315365933) (lf 7315365933)) (node (lf 59928820162629) (lf 1130511268005314572) (lf 59928820162629) (lf 59928820162629)) (node (lf 6912794663) (lf 7969822184643240591382) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758472331) (lf 107212584894488) (lf 13758472331) (lf 13758472331)) (node (lf 9002857885867424645268) (lf 864785691690139692) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 1130534359360454692) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140753462198480) (lf 134154915053656) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 3691192343) (lf 98961281417251) (lf 3691192343) (lf 3691192343)) (node (lf 4362575917) (lf 7084369478396991160372) (lf 4362575917) (lf 4362575917)) (node (lf 6510288981) (lf 5239505895649074839560) (lf 6510288981) (lf 6510288981)) (node (lf 1711436585663037532) (lf 8560262136579375169606) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 319523) (lf 1135017070347386952) (lf 319523) (lf 319523)) (node (lf 127007083520135) (lf 9298059838636526469184) (lf 127007083520135) (lf 127007083520135)) (node (lf 123710025179345) (lf 17181016076) (lf 123710025179345) (lf 123710025179345)) (lf 3178801))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 3154436111) (lf 900803493592891416) (lf 3154436111) (lf 3154436111)) (node (lf 130306155323533) (lf 1130517865209397262) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908937) (lf 118758262374436) (lf 1908937) (lf 1908937))) (node (node (lf 95667109314694) (lf 878301994438541356) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717107859607) (lf 954857684640317484) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406084) (lf 1130522266074546232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389566549) (lf 7305793448880598712356) (lf 8389566549) (lf 8389566549))) (node (node (lf 963853893275631750) (lf 900827140072210486) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953575599) (lf 7822320306140008218676) (lf 12953575599) (lf 12953575599)) (node (lf 119311307448473) (lf 9076473698983914684424) (lf 119311307448473) (lf 119311307448473)) (node (lf 141304224555201) (lf 8707908156658962727000) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 99517413499013) (lf 117660831105102) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 918844280381472840) (lf 48933166964745) (lf 48933166964745)) (node (lf 106994141370981130044981282) (lf 118756785979406) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375425))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 167130062766124) (lf 8265105198911463276568) (lf 167130062766124) (lf 167130062766124)) (node (lf 12322920481182758551566) (lf 1130538756333289492) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980484331) (lf 114361557975096) (lf 16980484331) (lf 16980484331))) (node (node (lf 10109185075051545919507) (lf 1135001675037114412) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 3825655833) (lf 8264952088618760306734) (lf 3825655833) (lf 3825655833)) (node (lf 12618104419557713788950) (lf 1130517868967493702) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1135041811574325428) (lf 1153029269094957112) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10330428896601853558792) (lf 900825483422752832) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1614019) (lf 9298167918430513791028) (lf 1614019) (lf 1614019)) (node (lf 1827019) (lf 7305793433487435923464) (lf 1827019) (lf 1827019)) (lf 3293449)) (node (node (lf 127005875298439) (lf 1135030262339436640) (lf 127005875298439) (lf 127005875298439)) (node (lf 110514274869385) (lf 9298113888429124780108) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876069) (lf 7969876223440722624526) (lf 1876069) (lf 1876069)) (lf 3457353)))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 7822203197156533583896) (lf 11745468587) (lf 11745468587)) (node (lf 8560262138234951729288) (lf 1130512367248523272) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 135249863294996) (lf 15369543845) (lf 15369543845))) (node (node (lf 900803497552822404) (lf 810737553325326360) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101716973740197) (lf 8264952087519248678956) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 16846258284) (lf 14430150867) (lf 14430150867)) (node (lf 16040960233) (lf 135253218738246) (lf 16040960233) (lf 16040960233))) (node (node (lf 99516071190661) (lf 1135002771931029550) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548467) (lf 8265060175009817395246) (lf 1548467) (lf 1548467)) (node (lf 9076798001593970114710) (lf 1130534363923857512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986815033) (lf 8560262135479863541828) (lf 7986815033) (lf 7986815033))) (node (node (lf 12684796045) (lf 918844280247222339) (lf 12684796045) (lf 12684796045)) (node (lf 117111747289221) (lf 963870381587415094) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353229) (lf 1153049057083326472) (lf 16980353229) (lf 16980353229)) (lf 3195173))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 7822239225953552613400) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 1130531059214909452) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 7969930271034297679894) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891447050372) (lf 963877532842246168) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424767508519) (lf 9298023798844391161900) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400518164) (lf 1130511269750145062) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986913395) (lf 134155988795496) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832446984211) (lf 954862087988478004) (lf 47832446984211) (lf 47832446984211)) (node (lf 8389107757) (lf 7822239241346715402292) (lf 8389107757) (lf 8389107757)) (node (lf 6510288969) (lf 6789041405042750504968) (lf 6510288969) (lf 6510288969)) (node (lf 14020088509751603462204) (lf 9076843028238220197958) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1368227) (lf 954875282128011340) (lf 1368227) (lf 1368227)) (node (lf 1035937878814244998) (lf 8265060184905422045248) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 141302345474265) (lf 7969885229540465754124) (lf 141302345474265) (lf 141302345474265)) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (node (lf 11142328842320922066958) (lf 9298059816646293913624) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854109071898132676) (lf 1130534357884059662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 17181212708) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739465) (lf 900814488306475052) (lf 1006739465) (lf 1006739465)) (node (lf 7010591510958326464662) (lf 7896161321232462676012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 1130537659237564472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 1153040262869221412) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963870385950048390) (lf 954863182198366262) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575929) (lf 7822338320538517733428) (lf 4362575929) (lf 4362575929)) (node (lf 977398781112287384) (lf 108860778528776) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3195139) (lf 1153051261475323992) (lf 3195139) (lf 3195139))) (node (node (lf 10846928735012479320070) (lf 138551552344142) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 954873077803106376) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 134149948997646) (lf 1876163) (lf 1876163)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 12282405043) (lf 6715398563727063498796) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 1130512368188047382) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484325) (lf 130854232637496) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013723795) (lf 878300895061114926) (lf 12013723795) (lf 12013723795)) (node (lf 4362543129) (lf 7896026214343152943150) (lf 4362543129) (lf 4362543129)) (node (lf 119311441748119) (lf 1130534361642156102) (lf 119311441748119) (lf 119311441748119)) (node (lf 974935) (lf 7969930289725995352120) (lf 974935) (lf 974935))) (node (node (lf 84122774184073) (lf 918841539252813888) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 7822284278442500816950) (lf 1613893) (lf 1613893)) (node (lf 2056395) (lf 9002893888271801679880) (lf 2056395) (lf 2056395)) (lf 3457297)) (node (node (lf 15637733541) (lf 6641602569237720039448) (lf 15637733541) (lf 15637733541)) (node (lf 128107668906183) (lf 1135023662652096590) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047258149) (lf 8560181040999756775438) (lf 7047258149) (lf 7047258149)) (lf 3440973)))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 6715425574329711493144) (lf 15772016811) (lf 15772016811)) (node (lf 7181279307) (lf 1130533257969762312) (lf 7181279307) (lf 7181279307)) (node (lf 7986815079) (lf 108861718052886) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476770955) (lf 864780748853870616) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025317) (lf 7527091331768779194412) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 2097403) (lf 14430134419) (lf 14430134419)) (node (lf 16040927441) (lf 129756331606096) (lf 16040927441) (lf 16040927441))) (node (node (lf 14295408773) (lf 864790095440904244) (lf 14295408773) (lf 14295408773)) (node (lf 1564843) (lf 1008901980485697582) (lf 1564843) (lf 1564843)) (node (lf 5973401685) (lf 1130537662727225452) (lf 5973401685) (lf 5973401685)) (node (lf 7852466233) (lf 1153040265016705092) (lf 7852466233) (lf 7852466233))) (node (node (lf 14765490316) (lf 109964249645128) (lf 14765490316) (lf 14765490316)) (node (lf 8412670170696942895236) (lf 8265105215404137693238) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15034212566) (lf 9076473701182937939980) (lf 15034212566) (lf 15034212566)) (lf 3326245))) (node (node (node (lf 2483200005) (lf 3195235) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763674276) (lf 7379562404179991855128) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947084) (lf 1130538755796418572) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 9076770944255903072278) (lf 16577781927) (lf 16577781927))) (node (node (lf 385039) (lf 1134990677303123992) (lf 385039) (lf 385039)) (node (lf 11437233557518980268054) (lf 7896107278036934131756) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 134704470319253) (lf 1130531060959739942) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662515) (lf 135255768875116) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615582834835) (lf 963869282075697204) (lf 100615582834835) (lf 100615582834835)) (node (lf 16980123837) (lf 7379562419573154644020) (lf 16980123837) (lf 16980123837)) (node (lf 123709622509781) (lf 5534689829625983565832) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445872513899808129212) (lf 1153055658313941062) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10773348927599370608674) (lf 1008918477656555596) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535120453701) (lf 1008911876090347584) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153045214564942040) (lf 7969669057857863204878) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3408183))) (node (node (node (lf 4764803079) (lf 3309935) (lf 4764803079) (lf 4764803079)) (node (lf 1071952929991475342) (lf 8265060162915189489688) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854107422429315212) (lf 1130493676355878932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 118758396592166) (lf 1941613) (lf 1941613))) (node (node (lf 663567) (lf 94563235029036) (lf 663567) (lf 663567)) (node (lf 9076653869361651826838) (lf 9298167914032467279916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 1130517868833275972) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461493) (lf 7969876236634862157862) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48929945346069) (lf 963877534855512118) (lf 48929945346069) (lf 48929945346069)) (node (lf 1153027620231151800) (lf 954862082686828596) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 761931) (lf 129751499767816) (lf 761931) (lf 761931)) (node (lf 3326211) (lf 1153055660595642472) (lf 3326211) (lf 3326211))) (node (node (lf 12282355879) (lf 1008922877850550356) (lf 12282355879) (lf 12282355879)) (node (lf 57730333810761) (lf 9298122893429356281928) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892547) (lf 7674593210272011567118) (lf 1892547) (lf 1892547)) (lf 3293509))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 16308953267) (lf 783720898397323308) (lf 16308953267) (lf 16308953267)) (node (lf 6510223439) (lf 1130533258909286422) (lf 6510223439) (lf 6510223439)) (node (lf 16980484269) (lf 108864805060676) (lf 16980484269) (lf 16980484269))) (node (node (lf 29138736029701) (lf 900815593925050414) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953526455) (lf 7527136368864564609070) (lf 12953526455) (lf 12953526455)) (node (lf 119311441649815) (lf 1130522267685158992) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805995245751) (lf 9076897063737167347768) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 119307280507017) (lf 954868685058244672) (lf 119307280507017) (lf 119307280507017)) (node (lf 55531042086981) (lf 7527172402059630149686) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510321741) (lf 8560181037701221892104) (lf 6510321741) (lf 6510321741)) (lf 3211543)) (node (node (lf 12416491657) (lf 7527046284777389129752) (lf 12416491657) (lf 12416491657)) (node (lf 128107132035269) (lf 9298122900026426048596) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 9076734911060837531662) (lf 7852564549) (lf 7852564549)) (lf 3359055)))) (node (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 7315234859) (lf 810731501045317656) (lf 7315234859) (lf 7315234859)) (node (lf 13758980235) (lf 140754333794312) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 135249997512726) (lf 7449927751) (lf 7449927751))) (node (node (lf 909820592747806859) (lf 900827138058944536) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 9002857885867424759972) (lf 8264961094718503436332) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610181) (lf 1130512369127571492) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248919761) (lf 17181573200) (lf 17248919761) (lf 17248919761))) (node (node (lf 1237015) (lf 900827139937992756) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 9298113871936450363438) (lf 2056363) (lf 2056363)) (node (lf 5973401673) (lf 140754334629998) (lf 5973401673) (lf 5973401673)) (node (lf 2072827) (lf 7969930297422576746566) (lf 2072827) (lf 2072827))) (node (node (lf 2342934) (lf 963880284506996808) (lf 2342934) (lf 2342934)) (node (lf 98531217785703672605851654) (lf 900825483825446976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401323098192) (lf 118756651761676) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3260711))) (node (node (node (lf 10000343173) (lf 3342691) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 7896071238244798824472) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1130494775464869902) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621353597059760200) (lf 101166076067876) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 43433863536651) (lf 783720897659125804) (lf 43433863536651) (lf 43433863536651)) (node (lf 135802102669491) (lf 7822338316140471222316) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307415701) (lf 1130538757541249062) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 17181818990) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 1135006073083625524) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548461) (lf 7896071253637961613364) (lf 1548461) (lf 1548461)) (node (lf 123709622509721) (lf 82472499068936) (lf 123709622509721) (lf 123709622509721)) (node (lf 3129454) (lf 1153040265822011472) (lf 3129454) (lf 3129454))) (node (node (lf 11611185285) (lf 1135019269370642508) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852103) (lf 9298113881832055013440) (lf 48933703852103) (lf 48933703852103)) (node (lf 843877) (lf 101164599672846) (lf 843877) (lf 843877)) (lf 3391803))) (node (node (node (lf 2617434119) (lf 3375481) (lf 2617434119) (lf 2617434119)) (node (lf 4362461229) (lf 1008889885857792024) (lf 4362461229) (lf 4362461229)) (node (lf 61028331806735) (lf 1130512368053829652) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792233005) (lf 135251071254566) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 663561) (lf 963864884029186092) (lf 663561) (lf 663561)) (node (lf 31339772813337) (lf 7527082325669036064814) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426781003799) (lf 1130534361507938372) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041812513980596) (lf 9076770953051996094502) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31337759285257) (lf 1135007172595253302) (lf 31337759285257) (lf 31337759285257)) (node (lf 565315) (lf 8265096207105371308084) (lf 565315) (lf 565315)) (node (lf 1810643) (lf 17180983304) (lf 1810643) (lf 1810643)) (lf 3482023)) (node (node (lf 15503646887) (lf 1008923970718318659) (lf 15503646887) (lf 15503646887)) (node (lf 99135164195684672269221896) (lf 1008918473160114252) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925283) (lf 7674674275065304383502) (lf 1925283) (lf 1925283)) (lf 3293511))) (node (node (node (lf 9740205143286557491204) (lf 3441023) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31339638464533) (lf 9297942734051098345516) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 16845668388) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298226494919463764140) (lf 129755526299716) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268876947) (lf 95662746484771) (lf 10268876947) (lf 10268876947)) (node (lf 106115288703129) (lf 8265006131814288850990) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804653068487) (lf 1130537660848177232) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805928128694) (lf 8560181070686570725444) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 119309428007061) (lf 963875879145463872) (lf 119309428007061) (lf 119309428007061)) (node (lf 97926090784102505085681668) (lf 8265042165009354391606) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389369933) (lf 7969930263337716285448) (lf 8389369933) (lf 8389369933)) (lf 3522841)) (node (node (lf 101166211170440) (lf 8264916047727113371672) (lf 101166211170440) (lf 101166211170440)) (node (lf 128106595131529) (lf 1130481580922486792) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 9076870019049658892302) (lf 16443580645) (lf 16443580645)) (lf 3539279))))) (node (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 127555698196616) (lf 7379481339386699038744) (lf 127555698196616) (lf 127555698196616)) (node (lf 8560262142083443769540) (lf 1130494775062216712) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676901) (lf 101165002326036) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187370117) (lf 878296495538143256) (lf 110511187370117) (lf 110511187370117)) (node (lf 93091568025198314593337364) (lf 810742496161595436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 16846028880) (lf 5839167571) (lf 5839167571)) (node (lf 16040943791) (lf 114362497499206) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268876933) (lf 1008901980485607470) (lf 10268876933) (lf 10268876933)) (node (lf 417835) (lf 918829986730311726) (lf 417835) (lf 417835)) (node (lf 9076798002144061571222) (lf 1130537661385048152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913369) (lf 8560226106682844512324) (lf 7986913369) (lf 7986913369))) (node (node (lf 7969822186296669536392) (lf 1135012667535679552) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 125908377215173) (lf 8265060179407863906358) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832804045) (lf 9076770936559321677832) (lf 14832804045) (lf 14832804045)) (lf 3490079))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315234829) (lf 7379517368183718068248) (lf 7315234829) (lf 7315234829)) (node (lf 44535388872717) (lf 1130512367516958732) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577798375) (lf 9076626829067826954262) (lf 16577798375) (lf 16577798375))) (node (node (lf 11610988677) (lf 954846689523949592) (lf 11610988677) (lf 11610988677)) (node (lf 1499191) (lf 7822284272944942678060) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 1130537657895387172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753462165712) (lf 135254426697816) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 5838675991) (lf 98966985883700) (lf 5838675991) (lf 5838675991)) (node (lf 8389140541) (lf 7379517383576880857140) (lf 8389140541) (lf 8389140541)) (node (lf 53332287332377) (lf 76974940848136) (lf 53332287332377) (lf 53332287332377)) (node (lf 1711436585663037500) (lf 9002983994349209714758) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 352291) (lf 112155421147171) (lf 352291) (lf 352291)) (node (lf 127008023044231) (lf 918839882334961728) (lf 127008023044231) (lf 127008023044231)) (node (lf 141302345490649) (lf 7305793435686459179020) (lf 141302345490649) (lf 141302345490649)) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 7822320290746845429784) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 1130522263255973902) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 127554355527716) (lf 7449976939) (lf 7449976939))) (node (node (lf 11678113930) (lf 864785697394393132) (lf 11678113930) (lf 11678113930)) (node (lf 135802102669479) (lf 963864884029276204) (lf 135802102669479) (lf 135802102669479)) (node (lf 8117540287063797563540) (lf 1130531062167699512) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566517) (lf 7969876235535350530084) (lf 8389566517) (lf 8389566517))) (node (node (lf 963870386017198226) (lf 918841538581725238) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819292335) (lf 8265042163909842763828) (lf 12819292335) (lf 12819292335)) (node (lf 123709622395033) (lf 90169080578056) (lf 123709622395033) (lf 123709622395033)) (node (lf 17248821441) (lf 8781695132953935151192) (lf 17248821441) (lf 17248821441))) (node (node (lf 125906229502117) (lf 123151745400899) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 7822338331533634011208) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 127552879132686) (lf 1892581) (lf 1892581)) (lf 3408193))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 9298122867041077215256) (lf 1466419) (lf 1466419)) (node (lf 12322920480632667160590) (lf 16845553686) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906726093) (lf 118759604551736) (lf 15906726093) (lf 15906726093))) (node (node (lf 10134659219) (lf 1135001672419401772) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 7379517380278345973806) (lf 35737953542169) (lf 35737953542169)) (node (lf 12618104419557713690646) (lf 1130522267014070342) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2023543) (lf 7969885253729721565240) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988180) (lf 900827140743299136) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1630403) (lf 7379562420672666271798) (lf 1630403) (lf 1630403)) (node (lf 2056415) (lf 7674728314962298044424) (lf 2056415) (lf 2056415)) (lf 3326217)) (node (node (lf 8486322024707295297670) (lf 1135030259721961539) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311039013063) (lf 8265105227498765598796) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315726437) (lf 8560172033800502018062) (lf 7315726437) (lf 7315726437)) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 7895990173451506008088) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443769480) (lf 1130517864806744072) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9003074085041038983332) (lf 7969822183543728963604) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1138699) (lf 810731500307120152) (lf 1138699) (lf 1138699)) (node (lf 134702322573461) (lf 9297969755648862617644) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 16846274670) (lf 16309199059) (lf 16309199059)) (node (lf 17248936173) (lf 17181491270) (lf 17248936173) (lf 17248936173))) (node (node (lf 117108257235077) (lf 1135014320159031342) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548459) (lf 9298077843139431333934) (lf 1548459) (lf 1548459)) (node (lf 1777753) (lf 1130537662458789992) (lf 1777753) (lf 1777753)) (node (lf 7986683961) (lf 8707836088069808390212) (lf 7986683961) (lf 7986683961))) (node (node (lf 12617678988) (lf 918844288233209928) (lf 12617678988) (lf 12617678988)) (node (lf 8412670172896167502018) (lf 1008906378532208694) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810637) (lf 78074720927756) (lf 1810637) (lf 1810637)) (lf 3227941))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 7896026202248525037592) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 1130533258238197772) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911047) (lf 9076734915458884042774) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 1008889885857701912) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 7527172396562072010796) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307530437) (lf 1130512369261789222) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986896979) (lf 135255500439656) (lf 7986896979) (lf 7986896979))) (node (node (lf 3691175943) (lf 954862082686738484) (lf 3691175943) (lf 3691175943)) (node (lf 12953559221) (lf 7896026217641687826484) (lf 12953559221) (lf 12953559221)) (node (lf 53332287234073) (lf 7674485120582419595272) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304224719085) (lf 1153049061244076102) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1400995) (lf 954875276826345539) (lf 1400995) (lf 1400995)) (node (lf 8486466154191170060422) (lf 9298077853035035983936) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345474257) (lf 8560181039900245147660) (lf 141302345474257) (lf 141302345474257)) (lf 3391797))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 918817892102406168) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 1130538755930636302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 101166210285606) (lf 16040943819) (lf 16040943819))) (node (node (lf 122893) (lf 900827139401121836) (lf 122893) (lf 122893)) (node (lf 9076653869361651925158) (lf 9298113870836938735660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834291348) (lf 1130538758749208632) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664576181) (lf 1153055656032239652) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1253401) (lf 954870335600754742) (lf 1253401) (lf 1253401)) (node (lf 175926223011896) (lf 7896125296833490157620) (lf 175926223011896) (lf 175926223011896)) (node (lf 1008925627905540248) (lf 114358336749576) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3219847) (lf 1153052360986968152) (lf 3219847) (lf 3219847))) (node (node (lf 10847144912193109418018) (lf 963886874261880899) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333745221) (lf 1008916274136858696) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876131) (lf 135249460641806) (lf 1876131) (lf 1876131)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 12148170899) (lf 7084333445201925619756) (lf 12148170899) (lf 12148170899)) (node (lf 5436465229) (lf 1130517865746268182) (lf 5436465229) (lf 5436465229)) (node (lf 15906676941) (lf 134152767569976) (lf 15906676941) (lf 15906676941))) (node (node (lf 945853788350218387) (lf 819750800632234030) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 106115288719541) (lf 8264961095818015064110) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881991) (lf 1130537660177088582) (lf 122610110881991) (lf 122610110881991)) (node (lf 974903) (lf 1153035866164822072) (lf 974903) (lf 974903))) (node (node (lf 101715094462613) (lf 105564055650368) (lf 101715094462613) (lf 101715094462613)) (node (lf 46734412161093) (lf 7896071254737473241142) (lf 46734412161093) (lf 46734412161093)) (node (lf 1126021967398977738) (lf 1153029265873731592) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3522835)) (node (node (lf 12416508041) (lf 6715389545532692463640) (lf 12416508041) (lf 12416508041)) (node (lf 119310502125705) (lf 1008923970718318670) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852630117) (lf 7969930266636251168782) (lf 7852630117) (lf 7852630117)) (lf 3457357)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 7084360455804573614104) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302214667) (lf 1130534357481406472) (lf 5302214667) (lf 5302214667)) (node (lf 7047274567) (lf 114359276273686) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 864774695835664408) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025301) (lf 819749695416352812) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309182611) (lf 1130494776941264932) (lf 16309182611) (lf 16309182611)) (node (lf 17248936145) (lf 130855843250256) (lf 17248936145) (lf 17248936145))) (node (node (lf 14295670933) (lf 878307492533633076) (lf 14295670933) (lf 14295670933)) (node (lf 2056383) (lf 1135002771931119662) (lf 2056383) (lf 2056383)) (node (lf 48934106603545) (lf 140754334613612) (lf 48934106603545) (lf 48934106603545)) (node (lf 7047159865) (lf 9076843027138708570180) (lf 7047159865) (lf 7047159865))) (node (node (lf 120958896734348) (lf 954873077803057219) (lf 120958896734348) (lf 120958896734348)) (node (lf 8412670172895966150788) (lf 9298122883533751631926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843297) (lf 101164465455116) (lf 1843297) (lf 1843297)) (lf 3162407))) (node (node (node (lf 4630683653) (lf 3228003) (lf 4630683653) (lf 4630683653)) (node (lf 1062944631225090188) (lf 7527136356769936703512) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114897932) (lf 1130485979371716622) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15503777959) (lf 9076843001849941131286) (lf 15503777959) (lf 15503777959))) (node (node (lf 647183) (lf 1135014318682636312) (lf 647183) (lf 647183)) (node (lf 11437512781245968695334) (lf 8265042159511796252716) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 121510599237829) (lf 1130533259983028262) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577880275) (lf 17181802604) (lf 16577880275) (lf 16577880275))) (node (node (lf 118207768879251) (lf 1008905283517022260) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685058221) (lf 7527136372163099492404) (lf 12685058221) (lf 12685058221)) (node (lf 119311441764553) (lf 81372987424776) (lf 119311441764553) (lf 119311441764553)) (node (lf 9335178535360133824700) (lf 8560262142076933308496) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10773348923200854310916) (lf 1008918473160097859) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964805) (lf 1135012667535769664) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153045214564942032) (lf 9076473702282449567758) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424567))) (node (node (node (lf 1543626759) (lf 3342703) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664260750) (lf 9298077831044803428376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898083468) (lf 1130494775867523092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792478765) (lf 127554489745446) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 106505) (lf 107213927071788) (lf 106505) (lf 106505)) (node (lf 9076653868811560468630) (lf 6715425586424339398702) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 1130522266879852612) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664330421) (lf 7969930279830390702118) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 31337759301641) (lf 1008906383028650038) (lf 31337759301641) (lf 31337759301641)) (node (lf 140750441922748) (lf 1008905279020580916) (lf 140750441922748) (lf 140750441922748)) (node (lf 680011) (lf 130851011411976) (lf 680011) (lf 680011)) (node (lf 3350935) (lf 9076897093423981297774) (lf 3350935) (lf 3350935))) (node (node (lf 11745419399) (lf 1135023665269669972) (lf 11745419399) (lf 11745419399)) (node (lf 48933703852041) (lf 9298167929425630068808) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892515) (lf 9076545759876487626766) (lf 1892515) (lf 1892515)) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308920467) (lf 7822203208151649861676) (lf 16308920467) (lf 16308920467)) (node (lf 5436448841) (lf 1130534358420930582) (lf 5436448841) (lf 5436448841)) (node (lf 15906480301) (lf 114362363281476) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801155093) (lf 900827139535339566) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719513) (lf 864786791201767470) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804250415255) (lf 1130531063778312272) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805189939383) (lf 1153055657374416952) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 119309428007063) (lf 954868679756505152) (lf 119309428007063) (lf 119309428007063)) (node (lf 46734412128261) (lf 900819986267308086) (lf 46734412128261) (lf 46734412128261)) (node (lf 8389402717) (lf 9002902895471056437256) (lf 8389402717) (lf 8389402717)) (lf 3277079)) (node (node (lf 15637880997) (lf 774702704026288152) (lf 15637880997) (lf 15637880997)) (node (lf 114912455598217) (lf 9298167936022699835476) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564517) (lf 1153035863346249742) (lf 7852564517) (lf 7852564517)) (lf 3408207)))) (node (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 4094009381) (lf 7822230218754297856024) (lf 4094009381) (lf 4094009381)) (node (lf 1053954476615417994) (lf 16845471756) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927719) (lf 17181098006) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 918817891968114712) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 9297978762848117375020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 1130522264732368932) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248886993) (lf 127557845188696) (lf 17248886993) (lf 17248886993))) (node (node (lf 1677910035) (lf 918833290969448500) (lf 1677910035) (lf 1677910035)) (node (lf 1126004373065187498) (lf 8265105211006091182126) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 48934106505241) (lf 1130538762775740532) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056435) (lf 8560226107782356140102) (lf 2056435) (lf 2056435))) (node (node (lf 2342926) (lf 1008916274136809539) (lf 2342926) (lf 2342926)) (node (lf 98531217821732469624815622) (lf 7822320312737077985344) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 193520556802136) (lf 129751768203276) (lf 193520556802136) (lf 193520556802136)) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3178857) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 8265006119719660945432) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871693) (lf 1130504671069667342) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257865) (lf 107763145932836) (lf 15638257865) (lf 15638257865))) (node (node (lf 5301985295) (lf 810742501865848876) (lf 5301985295) (lf 5301985295)) (node (lf 105015777091751) (lf 7896125292435443646508) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771093) (lf 1130511270958104632) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852679253) (lf 135256305746036) (lf 7852679253) (lf 7852679253))) (node (node (lf 118209782145171) (lf 1135006070465912884) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091053) (lf 8265006135112823734324) (lf 16980091053) (lf 16980091053)) (node (lf 119311441666201) (lf 6789077433839769534472) (lf 119311441666201) (lf 119311441666201)) (node (lf 25636552814) (lf 1153049061915164752) (lf 25636552814) (lf 25636552814))) (node (node (lf 15369347237) (lf 116553870327875) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874311) (lf 8265105220901695832128) (lf 57729796874311) (lf 57729796874311)) (node (lf 827427) (lf 107761669537806) (lf 827427) (lf 827427)) (lf 3473723))) (node (node (node (lf 4764917767) (lf 3424633) (lf 4764917767) (lf 4764917767)) (node (lf 385069) (lf 1134990677303214104) (lf 385069) (lf 385069)) (node (lf 61028197556239) (lf 1130522263658627092) (lf 61028197556239) (lf 61028197556239)) (node (lf 13429788191944845590604) (lf 17181229094) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1225023080049508360) (lf 1008900885470511148) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 3825655861) (lf 810743595673223214) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 1130537660042870852) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513849524) (lf 1153040263003439142) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 48929945329673) (lf 1135014320695902262) (lf 48929945329673) (lf 48929945329673)) (node (lf 581699) (lf 9298113875234985246772) (lf 581699) (lf 581699)) (node (lf 1810635) (lf 7674674271766769500168) (lf 1810635) (lf 1810635)) (lf 3547567)) (node (node (lf 100617059360903) (lf 1135024764781297750) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135754527523827993837576) (lf 1135019264605536332) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990851) (lf 9002839848374808018958) (lf 1990851) (lf 1990851)) (lf 3342663))) (node (node (node (lf 10268778631) (lf 3473791) (lf 10268778631) (lf 10268778631)) (node (lf 64325255864357) (lf 6715425585324827770924) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027432137) (lf 16845684774) (lf 14027432137) (lf 14027432137)) (node (lf 1957999) (lf 130855037943876) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 95668451000366) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622745) (lf 9298023799943902789678) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 1130538760359821392) (lf 122609976533143) (lf 122609976533143)) (node (lf 1112522164304265398) (lf 9002902928456405270596) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119309428007049) (lf 1008911880586788928) (lf 119309428007049) (lf 119309428007049)) (node (lf 97926681079912863791333380) (lf 9298059833138968330294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305045) (lf 8560226073697495678984) (lf 15101305045) (lf 15101305045)) (lf 3359007)) (node (node (lf 127555698213028) (lf 9297933715856727310360) (lf 127555698213028) (lf 127555698213028)) (node (lf 128107668971721) (lf 1130484879457419272) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241477) (lf 1153055654555844622) (lf 15638241477) (lf 15638241477)) (lf 3277139))))))
set_option maxRecDepth 524288 in
private def p31564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11241c9443d888e10f42b750db89f215ba86cc05510c9435e35a831ea1ab219c41a85c4a1a70694029906b8c4641aa868c35d005e0e02805c16f20150fe61b283f889ff13fc2b7504b842a0c7a398c02f2095130626087310db50fe602583f8a19f069431281d287f30fe41ca50cd848a0742865c7dd218a0742432c35f0c4213541cf47d98fb2055c432876100f943263e987daa18f12fc14b811aa18b208c3cf50c38aca1132860c62d0e06176434544f189e213b42b750bfa08620fa85ec24703a142ee2ec86daa0970d742fa849d0701142e1b383e52095142628485630a153fd603a8ff4a173123428350b7893e0e0285ac609097641327c0c3651f0142ce15990a4a163188426f839ea15f211403e876590461d9216ac63300d20eba169c2d306260b52856c03b20fd40e60d19038a14b069485250ab89ea0eba854c00f0016050a853c00b0289417e0d281d120be01f2852c61900ba074a1d4c36707511e760d280e102a60aac0e981330f3a1dde4298776854b01bc1d642a1854a0c3415050a38e7642867b7819ca13f15fc84ec5930b65426e085858b0991426684b8b41065a2a0284bc32706460c94547414b8296381c0af8e66829705740b18e08828f052c00b8146a12b34dc6ac82831a8d1b962bf85410b651b7e37285cb0dbd424e00e80a51f09424636386c91779423e30681c8a11b0b2c16481fea1171acc36e50898d66182436e42c38d161a8a15ec2c3057a0c7a843c3470599211e073814484531f0c42341b7834600c411481b6a10b039c08d5083822e0a7a840c093018141fe04980ac8e031c743a446fd8dfa174c380507d820a41ca0f3c1ad0c6a079a7f2c3451fc941ee2c285b2a0f30d942bf8581072d16ee187831506ad16e62dd855b0b711f0644183090f9e1f0283bc2b910fa1ede43087b6a0eb0d9430483970b16130c0c950738b16064a838c6fb0df20b2c282506f8126030a836c1af041e009a835c2ad03a541a61a28352a0cf00642f150658c4a0e761af839ca0c70d7c030839ea0c309b418f505f81921d823c6c78d10ce1d8a3d3c85b0f4d417631e81d120b7032441f47a590ca1e9243bc87710f2201282cc70519fd415e1ec83bf181941561068250a0a7333413e8c62a0a3128c827c86f10132184404504d86ca0fec825c041072941262f1871f0d6e15ba435c2e505da2d9a3acc86b0eb2209c2cf485f90de1c643adc75b10bd411e1938726a08b15dc392437f86ba0dfa821c8650fb141060d181b6a07f0194046503d86561c9a81dc35d0bd60f2c1bf503984fa17b401a81b8a06f083404c80c0a06b40d406d80cf1b8540d66c780d51b3540ce36b8732a063104c2ba8430a05f161c1c2844ea05b04940ce502b817e067a814c6d30d9a178a813c32d0cba1caa21bc82d105e1f2a219c4330aaa10da812c4e520473f543c147358b1a1cd21adc71d0e661cd435986030bc50d661ad830b06b140860258390a03f007400b80c28e9f1d8c3a6c0090e9e1d3280ec64f083d406e04b843b01590ec603983b0a033168480bc73d202b3db4412477990c21de21d8c3670a0218cc1d850138bda06da808c4bf0a951bfe16586fe9da709d418f4ed19da21c2c7694edd8e2e1c3476e500f84da0b3a806c04b0235402e0738148a01312342b75007841a08ca3b8c8670ee14016306804d07251f5641187d4a007219c3c646ff8d661bfa800c3e91fff18a47fc4ffd81ce1e56024829902351d5e3ab87949ff7026c06143ab86ce0eaa7fcc36707593fd61b38ff49fd306f4013475f8f1216843af88308eff3fa43bf4ff78cfe095a7bfc4630eba1e123fdcf7f0ff53fd631b83ac9fe706b40f340ed81da050a7f8c0e702853fbe23e85b29fdb16147b04feb867a3d7a7f4c87910493f9e08a8105004d043e080810f004d3f9610682569ebf162c7af4fe38b0e131a7f0c36707613f7e0d6863703cd3f7619983569fb70cd41ab47f590f21fd23b9c8530ee5212e42d884a9fb31c7439a47d390ce1f4a407c879101d1d763ae87fa9faf3de44134815905e20527eac75b10253f4e2c78fd1866606527e7c7d510461e4a7e6c3311f493d8e2c78f629f9316447e44fcb8fa6219c4204fc9868206527e3c6c706561ca27e2c33306a53f0e37782690e760a1c43b88790f593f0610682529f7f1b1c7dec6ef1d7d3eee2e386fa9f733ee438887131ccd3ee673487151d3d3ede7378ea50e2e3ab27dac62d0df53ece39d8fb19eda21a27d7c33106a53eb618083529ed30bf47b44fab85ae0c6412d4fa9815206527d3c1af03620c7a7d1cfa3069d3e9610682389f473d9439e4fa18e0e1c1474f4f9f80d6030a7cecf8b069d3e6e0dd833704653e66193832515711ebe43687ae9f2f0da41b5856e9f2b145424384a69f2714ac7334f91890e13927c7c26d1f1b083419b831e9f173de43e34a1985da0ba450c4f8986723e1e08481929f0b06540c8833902353e0e13482b89f0318241ca48338f1603264328796818f031c00a80c88f9b1d7c3e6474b8e9620cc2e24f7f90b221fa3d1c8590f453df607380269ef712342644f7990da21aa7bbc7c51eeb21e43bf4f738e7a3dc60cf8f6f91021e1e41787869edb21e443b4f6b85f63da619783529ecf0cdc11a4f6590ee21e43e24f6381563d8619e81949ebf042c0c94f5d8116062a7adc41b0899) (ReplayFast.packedGroup 6 0x17e48865191808e0e428c7c5ed00614636306804d072d462e04b901ca31300bc03e51878bb2172437051858bda184c8ab8030a30701341ca518189de13a42b740fb81f606e28bfc3e1106d45f625e9020a20f184c22c910687eb17fc1fa88369f03012c7c04837808e20da8bdc4350fde1f9a85ec61f217945e62fc837ea2eb18a48ba441b8836194a8bbc26d05a11dce035914a81f71dcc07d517587d20a928b9d109011945c61df863ca2df05d481f516d86863daa883d107073945ae1bf8fcb0c7945a60318093229500c601882212081459e01b827d0371459602e82ab03a5458e27a911ca2c320243ff515f84da0d1c168515d8ab6141a8adc13701dd45661a28f6aa2af400c420863ca2ab18dc88b4757807217e424f827d0fae1d5c0dc44ff80c2189485e449f893e0e0227dc4fb09fd454e01f82368f2317e48208fcf07011dce3b98790a2a304248a7c3390b1e064a8a6c0390bda18f442087d320060dfc8208421043242b2886c039070206e424c910ca0b7186482d445780a6440a228c4510abe115a897c0c92296433c00e912e9d8f1894030824708b23b1a8a5c62500c2452606490df03a143e612790c78c623fca7dcd0c71f7112e625c90f8a1c3017c87046ff8c6a1bfa8a3c2f706a545162cf91438f56209a8a0c26d053544fe10a85e2a27b0924342513b89860e5a10bc095042d44e6262811aa26f163c819503b884a40ea865c05d219544d61a28354a26718bc7f04edd80b23b7282dd05b20e144c62c584c6a25f0a9c0a44fb980663ee2896c5f5070144ae0e990c5073d44a6094839ea24f0c2c16b51258bfe0e4a819c33303251dd615590328ee31dc43ba51238b1e0642864d0c9073d113e2638569089d44860c8858f0721447e3c485589f03130c7c0511d80d20eaa88dc41d01393eae1a38faaa1db0c6416b50c79f96417282dd05b20b942de82e85eb006e21043e98380949314642988a48a163185c1ce507180b2091482fc61903a141762f5863ca0674194818d0c5219d404e3cb81cc9f73109c81d4ec79d8e41927dbc60507253ea61a28fc49dbb447431282451d8d3b463a383589d9316140c84ec78fbe1e840e84ec59d8a3b241da8ec69d8b0f241de8ec490f318dc1d7486d8c520eba430c63520e12166029905e90a7186482e483d8bce18f2125c61d049520ee76e8ed090733ee47db483786ca446a417c17d218d20b602990cc8b7f01742df482386be42c2410c06121d9207e0d19012903b1c74819481b88da40c240cc58f1f5106d60d181b48373068c0dc437b86ba0dea1bec35d06f90e0e1ae8382839b06940e6439f86be0e7a0e8c1a503a1073e0d281ce8f9f0f3c85b40e58f9e03923c4c7cf0f111df63e7877c8f7b20bc3de4091905e0242406c82f10591fc6417880c8f8720bc3f8477b905e1dea3aac7c30ea91ea63e187a88ecf1f0c3b3476f90461dba20cc82308311d4e41187528fbb208c3ee475190b21d423f7c8590fdd1f9642c87e48edb21643b647b190c21ec23d5c86d0f551da643687688fd721b43f547bf90f21efa3d9c8790f651dae429876a84d7214c13545c5907a171240bc83b0b89200e41c85c4900320dc2e24559904215623ffc81b0ab11f9e40e85588f7f205c2ac47bd903e15623d5c8190ab1122e401848a8edf2004245476b8ffe122a20cc7e708310c263df83088ed31ef4184426b8f5609aa072c76f01c902463b580908ea31da404840098ea200223a9c75300111d563aa8008a23b1894030845b073943be02d90eea13f14d484f50cf80c2433a86cc3c521b10a961b382a4a11f06ac84741b78be606da832c06120c940761b4901c8e6b1c7439a502186ca40827d7c3451f5d1aee38f86ba842f06bc10b441f86d2107a0e4c1ab03910e461b28390872f0d941cb46538e42194a399c71d0e650ebe1b383ae84f306c413c47378e3a1cda1c9c36507250e3e1b2838e90cf18cc4334fdf80ea3f7a802c3652009446e2218392a2330c6418a82ce847712342814237846e0c3c11d511787ca3fe288ac0691fc1444e3198ff8a16f00dc85b511180d2443e3178ff885ab0fbc1b384f305a9437630290dc9f1f0d1c7c7510d84f6046a3d0c7c30f4141760d2824720b9442e82d863c9027156440984e4a21300340625107a17e18f2882c5690a19424e2c79092a203209c403c86d100d42de1ae85eb216d43861af910087030d741c041d3834a074a865c1a50c324382125c1a521de092c86551038056057c03e510189ae0e7a85ec1a5217943fe2ac88139026218440d50fd8bd6184c31e50db8c6a1be2114c2290ecd13f627e90daa1f71e842e287c310790fb603983eca1f312c42b750f780de41ba433c36700e614041d748358d0a1714427886710691e7602e879ca1eb161c264485b8c520eb61b3806907592126433884890a3216c42850f38d0a215e3d087c310ad0fe62ff83f8a1e3010404643f9897a0fe23ddc8790f760c22866c1a5219943be30e8461073943b615590cea1d705ec874c03d0119133e35986fa8997132c2ae84ce90cb018443250e78236162c7e8439586ca0e52872c58b03211e96199818e8f2f1e943cb50e3861e09422dfc5bf0b7a438615581d2a1bb0d9402390dc90cb2194862906b834a41aa855c6470cc50fb6314836707da42aa86fc23d0189431686287dca1bb)) (q (ReplayFast.packedGroup 6 0x4c160ea9086a6073dd47b6819d055e1cea27cc63309f20eba90ac33d24294c060ec86891f814bfe08482ff05420a6c35a826f0bc61a248f752fd985615ba812d02503394bee19c8f5ea5f3049c0ce4fdb8e863f6a97bc59f25eb405439d519f868e467a979c4130af215628fac319061a47d28f7c25304ae024c8f751d1866e474414e52f1864e473a977c06d03cd4bb62c78194a5d706ec10350c9808a08bc0e44761805e17ac30b90c900fa1d8c3b087d320860e0428a92c8a193185c01785eb0a56148486483809eff3dfc0cd505f80a6417a886c7d32006443289dc04b22754ba61fe885aa5cf00e42fc838082930194073816d02914b9627986fca5c709ec36f510ba2160742970c5eb079e214a7e7c5f91f9d4b7e046817f03fd3f3e01c8fce8497018412552dd807217e482050678036419a7e7c37f1f9e41028b3c5f922cd4b6e2f5837e905b189441645f787c2110480240fb8bee0a0c07d52d987760e7296bd02b25ab3ddc1a752d3a3723dbc8164229845220f210fc0390bf24b4c10f52c38c0a01041fb92c2a5a73f3c1bf5157a31e17b48ab52d187ca44b2967c83321794a9e02492a6a59b0b1410352cb80c2214a964c055073d4b1e16386faa58b18141f992c388820e4a960c16300f94afe2e8867ca57b0b1485452bb8f2e074295cc64508154ade8ab881e903b020c0ed82048cdf162419d881c8ccf199c33785e2a56b076431c52b38f6e1f22958c1af035a0942957c31103294ab67e4804324d54aae23f86730b1a123429b8385252e13147ad9028a553123429b84c6a54f0a6494052a58426095a951c36506d21132950c57508694a7e33686650bc51b5636786d50bc54a768dc90150b3d3f862e985c70dc1102620884090c523f8294dc1d5210e081418c869304a54a6605b8475033e1dfc2d152978c7e0e8420352958152065a949c5690aca141a948c19f251f1dfc2cf528d8a7249da945cf071afe0eec78f528983aa0952943c64d083d4a161a08732a34f15f48d3872ca473164491c526b8b2249aa941c10905414a0630581c8a4db1644936425985f2076c0fe425584b20c5412a5255821643928f3c33924a9409e2ba91e7204d49fe339844ca4fb0754169527b804e177420f527985d20b8c59352778216131a93ac1d524e7446412951f7827606223adc73b0eb60ba48fb52718f9a1562919c6ed246549be2c28f88a4db0424935c341032549a61a08fc9088a1cd28d9c2092365499e2c9853d0b652f4e36386c917a5494e2c19252a4cb15dc7e3526381fa03be24a80eea4c3082c3e04fad868a3eb292fc3351fb1497619a874506ad496e1808fc4a4b316142da524d8de6493292bc3011f5148be199914690df48bc43752558212063a929c7451fb11f0637782690f821cea928c2c500e23fc2927c6b901d10d5619783548e331c643ad873aa49b04c439f924b9ede06827fbc0af1fed49263b487b50569491e1a18fc4a36b15fc8da5073866641ca922c1d504a5490e13482df050949063a18358a47f15cc292859aa47b182c3038736a4771494253472d8cba15f4396523986823f6291bc57d204d0c1e1a08f5e84370c1c10d8284a46b03c42524435882610d2919c4870a2a1392918c5930b6d48be40484a6a45b077c843522b8ce219a42f151478686451a914c34306ad489e17a835290ef121c28a86ed094e21dc39d52259eda48228f4c33f23d1488e136922183760a6a90fc26d053d4836373920ca43b18141ca521b8dce047416951b18af61c648d88728a433104c21752158b0a485290bc0f1023a060a90acfed0326010c05180fd004d1ec613487b0a427072c15b47b186561ec28f4c58323d148463048392a41f16140c9520d827a141a905c49101dd218e3e68862a3d31d048f452098dda1cea903c8691f8d481605f81a08f630a1c3d8886f0e51480e180807f03114806084829ea3ff06ec8fe872f046947f60dd829ca3f70cc48e051f9891a14128fbc6c90e3147d60dd823496f71bb43778b7aa3e7164c29e85b4a3e30c047d751ef80da009a8f6d1c723c52d1636286c7168947ae17a8faea3d319d47ec51e790e620342cd51c98dde47248dc51e5a3721b1443d8f792089478e2bd8fc6a3c31bbc15c51df80e63fc28eec5190b453dc67b8873aa3b702fc34184650fee1ff43ae87ab0f1221fc0d084dd0e7d476620987faa3af1a0c39e51d590f6474e7bc8fc68ff71cf43fd8464a3a30c6411a51cf8af61b1439451cd822e064a8e5cfb10e51472638c875b8eb621f28e3cfb12371471640484a2a38703c40c951c1868a0d5a8dfc0f1237b161481951bb8de61cea8dcc6ef0e7546d62c991b4a36f0c041ac51b58a6a16d27d9c6ef1f663f1a8d9c1cb04a546c63ad886ea35f18cc1d647c38f8621ca8d6c86f0eb61c6a8d5c3431fb946a620f856ea34f21c43f78434a34b012c7db51a3897e1b7a8d0c11d0dce0b428cfc1d504a146763ae8462a33716147e847518b0a065220bc07307550c261a182f706a90ac63b68784843f17e4018412d83460d7c3b18761200603248219041219e0e741cf821f04360ac409683090e9a105c3a84f7d80d63df28ccc62503a1465e3df84ab900a12aa074c0e904f143e603690f8a32b12fc3ca512d80de443a250c4a1225944ae26882a72255464e30683f3106d460e3069182a21b) (ReplayFast.packedGroup 6 0x4eea9e0c56126354efe3768b94a77b0ee46b853bb9f5e4eb29dcc26d05994eb69d6867127720bfc1788a3f25a62dc20b4c07b0a6605a29dcc2fb27594ede1238ebaa76b1b6c14e53b380ca050a9d8c6410bc54ebe3778f70a75b19c419b8353130625fc57e8e6d03764e3c13681db03ba47f414d93ad040e17f481b80b51a5630e406b9375063e363c2f180430d6641b407382d0a75b19c419b938f1cda076c1a98afd03e640dc05a8dc71b7a1c347b853ab8e923aa29c7c1bb1cda0cdc1a98afd1fbe4e3c103862b1fe601b405a8d2b1b82035c06e8d8f1b860fd43228dbf07762e8a9c7c33706a62dc40dd8e6d15fa019c9d58a3f206e02d40928db3271e050a9d5ce6d00ce079c0f98fdf066e0d4c5b88afd01162e8c81b80b51b82373c6e38dbd055e0f0c6d981751b894e563418eba9cdb0cdc1a9897f130606ec0ff8e6d16e209b416791fd0c4e1acc2fe93750bc539b619b835315fa06ec0ff81fd272a28fc1728e4f048a091c6de8e6d0d1a1914031937d275300ec0465395866e0d4c57e81bb03fe07f44c1808500fe40dc05a8dbb1b7a091c1558dcb1b661a349c79394a63b162c98e53a78c4e1bea850d1bb026242820e2c337038a044c14d53a585ca28fa9d1c03b04654e8610682511f824e7e057939d8cfe3dca138c1c70d0e1a241389316a73719c45e19399a2da4e645cc42718e3e09c29ccc6ef1ee202dc5f951d18376474410381e703fd47460dd86410d321bec35991d083cf019c0f350c780ce431a338c34b0ce12f8e7b7873c8ce30a845f1939914d24e4c9698b98838f19c40e3539997c6083419b81bb046a19547cd80ab27260c9c1509367069e1f143e38f6d1ef21cac2be873b0dde2e1a9cbc0a704653e4628b8f908573049415c4be397c609845915395a0da08d25f1c32705422f8c43a87cd04c24d7c1a74be3864e0a845f19367069e1f147b6826123722bba5f1c2f1066e06ec136829b022e47f435e87290e4e15f42bd865517c602ac9be532f8b164cba9c9c347041a0cdc9c8c1bb05e2075411a8fc10d1a07fa9c7c26f01ce0a6a9c6c3270e514e2e3a48e72a7131c0464a42a1821249ac1505387a67629ea9c2c6ef15dd4e0e3738f70a4471b9c39d42a18542488c9c0c26315a9488e17f82a10e920ce40848e7305c6488c5cc537f8dce19fc39f537d837608da941c677046d47d67cb835a9f0f070414d47358ce61cd2150c2ff054247d419c8109250609b41a3829b0382479c8a88f87015a1584109831ea6534ca4441537ba3722a729bccff50a114a0e1509282a6c71d2435452ff82760e8c28451a18e7646840ce528384c64d8a334c1b11f190a8619b91f50212488c084820d066e0c9c0dd8f9b05424a0c11a829b014e21a443a86030cd206c418987cd25fe0d3c981895a9fef1cf47fb819ea6ef15c47c453758e42084418f51f5a3ea4d1a975d303265147d619b8327021245447f591e7013e09845868b1b03764bac150829b160621c48fa847706de1fbc32a843285430cdc0dd82a0a6e702ac9a542a185360a848fa86bd0caa1c9a9b8c539091a426a8d8c6c50a5646c23e1d2370f864caa94ac11325294dbe05b8bb4a6db4204005907ea6d70e1495449098db60a7a40ec33704da098448486450376207414d93698206044c0135363864e2a74171834f1eee4d8a975c64525d54d9e17682e314614d962c39330a65b19149964451870a1142841c33921054d8e9918ac8a65715f432e932aa6c30084061535f85da28429aec319061e44fa9adc13114c94d66518812717294d5e3628ec0a6ab1dec3e55353953a0b844fe4f8d84de009a138c3371f1a3e9c13885e2a6a3208c5dd531f8b0e0e1498f84c4a69f15f432e80a1246e21c43f7843517694d367ba819ea697163c0cb534983264d140ca42a382120a8a89fcfa7227e0c7a9a3c26104c629ea9a2c04301594d0e0ca8193008641fa9a0c0b71b854cfe0dd8200a06f40dc8408f9aa67b09c418f533b816a067a99cc0b5016e2c5299bd2d520594cd603580c4a667011c1cb5115882244542035331870a1132265c3850a8a132a146c28d063d4cbe08b8196a617162c985532d83aa022c102532b814210d62378434a6531f341a752778a8a49da993c33d015608e2992c33d01563e92991c0b7033d4c86108865290470ce4411531f8ad2113298ec337022e02ac0cb46a1a62e1a8298dc33903254bae04592ea838f0cdc0e39319841a08d298bc6870d12178a3b0c3b90ec14b6630c883ca4f70da493d52c180a64b0291dc5732475086e194821aa20f0efc88351718c2e45c27dcc3cb1f71416e1e5905aa127003484952a180aa4b6212cc07f04b14a36246928ca4a311b49505201867248028fec33723f9115e1ed84568f2300e43c8449f806e127a524c52d1491433602c90cc8edf0d8c3b7476b86c61daa245c363091509ae0d4826a88330d8420c5179807245e28ccc06123311cc61e88730894300dc25051cd82de4942396c32d0e59208e2c591cc8dff13dc37f405f80be208a98ac4610c3a09243238684a6270ccc7af50c98c0e432289dc6092275494e19a9252a50b1644942487980ea21e2847c04d211d4c467ba8f6d0e760674373811d0a0d4c3e80290dd04654c360ca92ad01594c2e0c9819501263f9a08ac115032d4c2643493079eea3db40cf82490e79))) (q (q (ReplayFast.packedGroup 6 0x46aa11c5950add508693592ad0235484e0579212a06f0d1c0ea9305206e0b3aa0fc1e904654ace134834f25660adaa0ec01f00324ac2a0dc33f063d506630486e0a763190c9d85417803e00640604fe39fc6422426454158d922fdaa09c6b50db94f66a0993d9167d504e17482df16e150460ea83472741503e0ea83471f8150361f5808c892f125c35d4d979b2e036c7324df79bee03446c1540b9ba203446ae54098e3e09dc18f54079eea3db47fb540586464d4a913c343244d500e0d581ad03fd1196209846f08c950060949076a7ff0cc41ab53fda44a1f123e0c6ef0f814fee18791b0a4270474373867f1f551f0616f82690e763dc43e0887d015e08243db921304a14fe61a29226a7ef078412d53f389ae06729f7c6290bc54f661718b30a77f1acc7f086faa74b07547d55273868e075417a93a50f0e220439d873d0dce19fc93953a585ea067c0ce80af023a4e669cc919e8f671ecc7ba82b50332072c0578250a7330c64982535385d20d3a951c27326094236129830f06a541de3799077237520767ba8f6d23420c647fb47919f624822228c47f08a10a8624686e70a0d09c62e386dc840717f436e41dd83ba09c4150871d06761e4413683470b2249ac18f8213261a080c14b936e84070774150833b0b2209c43c8834704da1c7418f8213261a49ac081904b1f4e4ab498281d522da0b3c101936f068e09b40ea82cf260a4a9c397908d26a61a7c9514203a4d6040c956926d0b220cec94292a70406260c40e8e7284070d6c013862700ca080a9b3c6ef277d1e469b39399054249ac078882303ba4fbc3c8826327b11e463c88b7117764e94816852b13714e9651f812516e14e6617d93f2a7030d147ed5367a4da0a82471c98304c6238a9a9c26d004e1b54316922ca363095c129806d20dd428e00a800b01590e3619d86d70b121cda08cc38d02323f8a3c8d36726a50a861508791178607749c04791a7320a8615082f1054209c41a381d521450a863c881dd23621e440ee93a510461e440ee82a122a22aac5dd8bad0d8a471c39653a5a5a64fba3c8c2fb0f214d9e9b393a4a07f42a481f5353a6ce2dc23c8d3f303ba1e448d8ca9d04c62dc23c8c79127e607749a98823065a098c8d8535395564d4c4fe8327266d4fd619790688f2307748a893f305422aac5b88bad0e9239cc3c89236a7e70ce48348270a237084c052911aa7e30d3c7b2cf6523714fbe51f93ed84c627f29f5c67f015e09529f4c537091a4f9e1c28fe2a7cb2ed43e18baca7c701c412a51b196e228fc8d88bbaa7c31bbc9efc0b71ee14f760d781ad04a548b60ef922d00d60952958c0c325614f6e031906ea7b327f49698a9ca7af076412a504b8e42412a9eac48d0a6e4f4e2c3838509894f4633f873ca79f3e4c12a533d8e3e4cf2138c1dd279e09c2804c587201108461089284a79f0bec9a352958b1e0ce494a53cd891a1334264853721b94f1e3778e709f0f0ce40898f86a6a74d4c555427184e207749a353ad823a072c166427184e21d0c9e349b98f061de40b349b5936a26e401351b18dde46c2138d3c704e21d22900c8690e5109c6900833903ba09c41a951a19eea3db48d04271868609c412f93aca40345449898109067207741a9916d062609c490093cb04be1b6c5918b0d15de1764359865d0dde19f475a53cb8536182c14f53c988de11dc5e753c783ba0d649a345578fd6201c218855709454d1e9a3937da6fa2bf29e2c0f124d546c617291b0a7870cb48e741658f061de40b2473f91021cfa9c7c1ff040e019c7f953878dde4e1605a8f70a6df16349b7537d84c24dee12f8aaaa6df19cc39b535f91021e1c97c51ff80d6050a8e8c6f1090e145409884e49f2718d437d474f8e9e01f2138d3870f0e22049bd41dd84e20cdc2c881dd1cdb19d439b41dd84e20cdc0dd81dd116319d498c481d85da22c20eec271042209c49b781dd1cda19d49be81bb066e08d40d780a30dae098440e8a1116364d7c2a88f929cdb09c433a923926ce474473882612709077613881dd04230a5c93541dd84e219d48ff897f13060cdc0dd931904e208d418a8211271e39b40ee86d4a77718fc35151d98d0611bc8ec53b9a6761e1c44091d717694ebe031806704a14dbe9368270a60704e491651ff866e09c417d835305f60cdc189831523fe0d62977c397231a011c11950a384da0b3c9dc90378dce047485146718e860afe33a923884e319c413882bf068a0d1c7cdcb710dde4dbc7b84791a60621a215fc2710ce21e4481b8f9b057e2dc40f787490dde357476180d125de37427cdc33704e20c4c0dd829b062a3e6c0218235206e19c43c88afd12fe260c08180a3004e01b40338207176a1a3405c86831b954e6e3768f70a06f19c43c88afd273640dc178874916e21bbc7618e5f1046091c5dd8ebd0d8a3ed43598ec0a06f0cdc33882710f2206ec0ff8315046a07f457e9037016a36ec123868d1b951e4617d8790a75b2bbc9698a108f2309c41a193ad1fbe0c541898337043206ec8fe8235053619dc301913b06b21a6434e820700ce40dc7f985d326721b6c6e38dc11b72370c6df8499077e1e429d6c271062a0cdc0dd823503fe1a641ac503780c640da138d3c3275a07549dd867112fe260c9d68271275a19c49dd8b71041a095c05793aea7874e849d653bb85f6) (ReplayFast.packedGroup 6 0x53fc30c8713197553fe41e87131a29179601f81ab0bca53fca8095038c2e18646575501907a417466d868f19c553fe390871f03560d9430685e30c5a3472a7eccab29f71c3465e4d1d9a3a53e638b870b199d347668e8cc5199e42d4a7bc705199934763898d1d21df1c346844d1da16a1c3468f45e58bca330467690fd0e261c5c6698cef216a339a2f2c6170bca332c41e87131a26346468e8cdd216a1c5c6824d1d8bd645c467d869d1a39179630b90fd0c7a17942f385e921de32b466d8ec719c61a7466a50ef8e421c7c18b831b06ca178c31c90ef00c23b1c85e879f0fba418c26886fd059a332438b94f507f642d40ba839319fa12042a74cc999924b0c66154f59a064b0c67a50ef995632ec38b90b5196532e682180c920e232e48778caea9e733a466c83bb182553c62f585e919bd20ce31290cd10664b72a65c335299553be030910aa083088c82054cf8afe533aa76c059048a442aa75c5ab230153a63048f7a90af117442b510b8c32442aa73d02b0d061e1c39f54c78aee531aa72c52529c715cc2cf54e1816e11d4a3454df85c60d3aa6ec125205a0b744dc54db805e17c41c0478d84461e32857c02f0c2e42bc82e54d7a9ae536c6bd4f3d9e7a3c8c78183c91e55536e78183d11e55215e124861f03a2215c89e54d7a9ae36241dd8f14a9af0edc1e28d6ea9a7018412390bd0f2f1e5c1324f3da9a63c541da8f3ca9a70e641de94d6909b534c42654d980c60232831c62520c5535e78583b71e4553562b4855f0989534e3ea8382a9a3161c26254cf898a158c2da54cd8a62168aa65c7450e6553262c281969ef715fc29a8f7aa80309a4a0054c7864e167c97b882710623de43e694c5a71a1c241a7485f90be4e32211c5250d8a15f4243923f104a209c4038f7909461c9421187bea7bb0d3c21b85a2a7930cd43a187348c5318a41d4466b8b4610dc9a9441b8cd6106a369c6790da61cda9e0c5190b3d21be8f186cb10dd4cb623c93c8a4ef162c93b52a385f24cb23b0c0550ec1125e17c92a284ef09dc24b412d80c204b2897c06b225d47be9ee91eea5370d1c94d428d85264f0414654c3a02e167aa60cd6907963612a2fc53128bd52fe14e8f81053552f61968728a9774a74548515b81fe456aa5cc0b5252134a606880cf01aa34a21a4c349063d349606e80db1a4951f6a3e85a09b1f18dc2f14d279a4e34ac06b8d8ea96f428c0ca54b38b2249ac14c94b2a66711249995485a90a34ac06e8dc2a96b527ca50cd6929423612a59c33b0e6d4bd697a85a0a9630c4c185829ca34f02848d354af803a003c0564d9b885a366aa51c1ab294552b62c88736a65f0ce499754ab87a63c12a54c6750719529e1b585df0baa1bec28154a5a6d2064aa4fd49f1e1a0eec79254a3835e08d2a50c3b91ae5527e1e383d31df552762ba85731751526e2ba85731611456e24a915aa93309845394c2b9856035c60854978b223f24049930c948711e423d8531148542ee30190bb0cf952562b9929c8227044c1c8549385f61d22a48c5770ae62ef25fad49114c6146c5fa54918a4e144453347f18fe21f2a7efc343068a3f7a4d8c5750ae626c2a47c33b0daa1cda089c3390226011c0c7548d8b1a1132334c3390cd20a7c14e81ab26d1522e2c7844ca90706aca41548984c6098445d54878b9e177433e515b84de456a95fc5c7257d521606880d51a9d520e0d681fca9033c7479b83c71af90e3e302838ea6671814999547f85b20d3a693c0d1019e349a148c531052151f63bf819ca8f73f7c100528fa51e0672148c5190a4a2982146c291051951e6a3c8d9b01ae353aa3cc0db01ba349aa3bc5190a4a2ee2a3ac25f15f551ce2bb8575175d2f2e23d8bca9f1b0ce47d38f8d063d152627a85489cb309241228e58a8e320342d0546f8ba6171c36d53b5835606c49da546d87823b1a9dac5e10b9e4ed2a35d2f1064e3e72a34c5a10efe067aa30c53128c1519e96a819ea8cb14b42928b9ea8c715dc2ba857317c951862928a3aa8bf14644fd4909853e1acc9e58908a8bb14bc03d847b07b9516e130826313d55166537832d15fd469e32e832d234d3fde7b68f75041a0d1c7fb545782620682a2ac5df0b9a1b82a29c58920521ccaa28c521024e26e497c42bb863e0aec128535b8216065a9acd35b26b1505630586dc96bb2d74a0a8b6496bb1b1c5ae528d8b164a323c6c07d0f1a4102a27c58b0329511ea0b94470bc545ce0319172a89b393c1598e12818303048ff535b824a4d6a9cbc1bd272d512e0538107031d5126006800b0185030600e80170181511e8338021018109e635c8278a85302e4a14543f8b1e041ca1f52a3826a4a8a83bc13120ed0d5617d8354a88b04ec0318188a6e70cf49b947b3824a1eca08ac58b067a029c08a481d868e20725aec6c516b9059609281650339510e1918f6526a551061918286a87f02a40c8543d86460c9454650fb834a43ec0e7543ba78a0a1aa1cc3270e554a967e492ad261a41fc9525437899e1acc1385435a1464ea2a19c23f056941263199048a7734ee457e54318dbe3b02a16d42d20590ae63c187b7057150be18092408417082c3c0542d8f061edca16420b84160ca43b4542d8dde0ae2a15c677264d0ae613482dd057150a634184648f830ca43e0535fa6be4822a13c7810f5e0a1aa12c00d003a)) (q (ReplayFast.packedGroup 6 0x338437c86fb09a213dc153849d219e431496450ef995a1894869879f0fba01543768ce3073e0f0434f8cd49993332465583b105aa06ac60986010c8253fc605836d2182303460387210e3e178c8778c1b225612748c4c4f70df144ae31280610e3e1be489586faa1df301c18b831b0dce0ab416790ef0c8a2512877cc0d076a303c34f8c1ca1831c8438f836727dd41ae306871f0e3a31d268ec713183133463168c1699971c3460d4cc18e3a1c14a868ccd097651ba655ccab197e53fc6648641198d32ae16a820505aa302468e8cc1077606ac300864119561c8418e871f062e178c66882531996091c32288f699a31a4c6684d1d8e421c7c0d583671992331c30093ee99930b5431d820482531864029883f108a03248218765219e0e7c0948c62998710b41bf4cb98e121c3c6878d0118eb12ec36d4c6999ce335c682862f29fd318e1e9918898bb0f1c1e98cd2986f34041e38c1087630b541028641076117963768aec876306ac18d8317059a0b54102860107621c8438f94ff0bc608142b3856b06ce143418d8317059a19142f28c3718ba306c67883bb19c131763ce82ad056631a261bcc07195e0eec656479d8dda25522f2c5670ad60d9c286831b062e0b344a2899d0de6333c65e82ab18f5127624e8c1119ce0eec66b449d893a302c1e28cd2893b0edc1e88c0c87631c7c9d342d583d607d41d883b3093a179461b91af05a9140665c8cd7079633d216ac2d506360c5c16685670ad6141437e42d5876600fc188831b05aa31743069183216a12f414f81c90a023474660450185aa317425e90b52a060c6c18b82cd07660c7418883bf0dfa13443ce8cc919861954280479d8e2632ec631879d18f13176a81831b062e0b3462e83b918d632b465f871f0e3a1c4c37d86fd19be171c26886db0f3a12fc62d4c5daa060c6c18b82cd0e3e1c746608caf18da1bf4268879d18ba1c4c37d8cef0b8e31be25f86da986f12741d881f518de30dc83590c118ea1c346604c75877231d2860ccf107723382835d0b520d6333c3898d1ea0d71c34a7b4d1d8e2633ba637c5e507620ecc2b3856b18de3316283911c99730f3c1ea8cd498eb33843868cbe98df0ec403483110ac20ecc87581928bcb0ec41d985e518de105e27a84168d5353e43544c6f83ea0ec41d985e510ce127435485e507620ecc0fa886729f212722f2c1f50762179424e483b9076321262bcc57077e0f2c6694c5799ca0ee466a4c37990a0f0c354d0ef198917962f286a890cb21941dc83c319ad219667383cf19a51aa6354883b87863222354ccc10e2e339a2f2c3b3007e45ba280c837047112760fc8c8a876307e41d8849d0a0233a224ec3b103f2542c06481f5198e07ac65a849d18e6410c03086252332433c83190bd219a08f41538cb909a243046864501876207e4a8580c903ea331c0f58cb5093a31cc38f85e51892091402c90cd039a41ac30882a70a0234422f2c1f903d607d41d8950b0192331c65a849d18e60c7418b86a904a6031a24ec72100ba459415590bd0c22073468e8d0c8763542c82180c903ea07ac0fc8721062e0c6c2f288410fa60ec4166883b0c3241c4a7d8c570e3e159c2b58c69186e31c4031886518f61274636850500c21c0c85e862d18ed1276390856d0ace15840d583670c664124a7f86070c1631ac63a8c79093a31bc1f582a490cb31c42b3856b0dce0ab44328507039e31b4123913318ed53ee838861929f631a461b94fd18f60ab486781cf18da091c1f7912d18ed53f616a8c6d00c2466483190bd047a13448608c76a9f718643908c5780ba459485981d1217a332c667823d2a0120ee0f58c7e876307e40f581f50bca21043e983b10c22186462b95028763542c064871f076220ec83881d3054e32e4a7d86330a03140438154fba086032485e81d3054e074411e86fd0e4213441cf951499730a9ca8580c9217a410c0fa8cb9199e30fc66586a9198244e637990629973542c06490bd20860c442b0906b189e346c3548cf120c613440a4819290770ec40f5950b208620ec657839f09a232e4a84913899730c7418b82531972543a89cc1eb03ea53f241dc1eb03ea32ac0fc85e510821f4c41d94fa98af0c6c18b81eb03ea20ec1678367007e1c8438f85610ad606aca7f85e3195a182c0e18cbb0942315c0a4816d01ce13d489c483b86ce1c842b685670ac206ac31982d510ce4124a7f8cb307d6181c3058cad196232dc24e8cba876320ec1d89510aa2b5404676551183d65442a87c0c7187920ee0f581f51076543ca7d80610e1a33c2a88cc8500c231faa87ccc100c232aa41dc1eb03ea543c8b1951110751aa618b81f522c60d9c0fc87210e3e0c442b38561035618bc89685e307d6181c35483532a2716cc3805511a2c65444a868cceaa23458c15687171a11543e0f5950b0192543c0e78c7eaa1f07ac390823d2a1e32f41238d1b0c5e1a2aa87c1f522c65436386870b1989458e1f79162aa1707e40f581f5107e179464555098c5a1c7c37c55078b8e1be2a80c62d0d1553fe390871f03560d9430685e2893b17bc24e842506f5347611e868a8bcb1c842b685670ac206ac2f2836729fe18348248d1ca9ff53fc6558cbf0c324172a7fc3670e4215b438f85670ac206aca7f90490bc618bca8095058e1a3382a80d0fd0e1a346aa7fc6070c16) (q (ReplayFast.packedGroup 6 0x7b40f48cc70e421c7c38e94150db606ec14c849918c2057403e87630fa6536c1be8d0b084219f20b3c09103da07a4663871f0e3a53fc31a8cb91a21017e048805f29fe18d40b387130e2e1c34684906b1a3d059e048805f29fe18d40f48cc1199d017e1e38617012207a40b3805f197e33341ce81c10376417401788410fa64b6c21080d701a2308c83f8c3e80bf059c048805f0ec213fc68385f702ae31e43868d1f09ee115a2fbc3c700aa42ba27fc05501221c7c38e860b073a0a6427f8c630ec61f4c36d8499093913fe3b0815d02ae317c62886ff0e1a31921cec71f0e3a505202fc16719be017c0a7816302ba055c66b8c5b18d612fc7fe405f82ce337c1e3861700aa0e7402f92c8873b1f7c3ee8767108a01f406b883d0056309466d8c5b055b0a64864405f89a202441e3805f18d6541438f863505961c0a02fc4d10e3e017c86d8ce082cf02440f481670e2632fa0b3c09103d20ab41e38055005e1d8424e92db0942126c220883f108a1d9463183c70c2e0154821839d2592134422b8713199e4bcc02f877d02cd115e38f90da8883185c82e42ad878e185c38f87d120864b24382871309a2436c66742938e3e0a4a090c7051975024663f8121107e032416a82ad012218046268c190e0a1c4460d8c1108820a9c16490a51801110638f92e51f6a303427f8c1682430b5415680910c021864390856d0ace158438e81ab0242302c1b2860d189a30642f487050e2218f460d8c11183a412482b8c0f0b62524c11f412185aa02443008619024230643888c110e3e1c1460d905d07723034149c63309e61be2090cc4d055902461568c4d0c020244064883f02420f1c63882ad0c0202443cf80c9107e04841e38c4d0fba418c26880d725b20a4c3888c33186a1102149c6010ada159c2b0856b08ae0a4c68190c925f9115ea7f83990c020ab40fb82f1186a1bf42f487050c7245c475a869119fd0a4e11f829322e217a46198441a1923452149ccf9219230a2090c091019220fc3008619055a1c7c38e8121052617dc22b860d06ca1c842b685670ac206ac22085e919de341c824870b1a3d0a4e14985f7989a18642fb83d320b917de66f871119ad12762f583d321a10a4e38f871d08ae0a4c2fb8cef0e22339a149c29307660f8496c8cea8527183418e83110ac215ac8c18837099208e451341218122032441f86010c320ab418885610356313409083650c1a1274220823f23260a4c0cb449d8bce17a46778d1501ae0f8c86e8c32888311041ec863c88831c842b685670ac2339467e904920b104861568c4d0122032441f860129e2048463683d907a63352090c2ad189a0244064883f0f3e1d943cc87d300a61804390871d02420ecc1f38cd301ae4b6401792db184e33ac2108607045e19f2090d4f102420f4c8688c630932053c2a881c38b623252090c71d19a6337c3828ce319c216c497282f50e9102460298601055a02441d983d907b60f4c1e38121189a12740e186bf19a642f422046bf86ca186402981d3054e1c7c0d590bd0d7e21647da8cef0e0a33c235fc7210ada159c2b08d1919da41243828d1a893b41c485e8415047e334c220c85919b908fe11f908e882b33ec672912d188908fe026831d06221272090d0bd18d10246156871f0e3a115c64882ad0c0211040298c71108a1d9406b88410fa620fca78905f047e42f4838861903a60a9c0d282d90e0a1c44627835d005e4b6c86884a118c61afc3a584150e7e1dec048816702421d32638d4f118db186431e4c4f8e3e33847da8cdc989b1c7c38e8456988f418c3b9c4d1225d110602990bd08821dcc615c0dd19f51dce220860129fe0ab438f871d0c5a035c615877325b21c1461a8c47219250546194c478e3e1c74a0a8d14986b1834390871d052a06ec68a8c33089219f23b9c601055a186402981d3088253fc3168773185620fc82191389857037467f4773a9fe18b4317871f0e3a33c43828cef08af0a54a0a444180a642f4300907129fe417c11e8619088220fc06b8c4d0c5e18b422b8c4319e2309c8598093266a31b222bd4ff0c0218648388053217a110441f88450eca035c626862d2086074c15382ad05aa418c22b877323261bc461a4773a0e234246158c472166024c3b98c7088af418c268861921c2115c86c8c7b18ca313c035900a989b410c3068c4d1862464c8bf80931a0a33b48a590e100d631da220c053217a53fc306804d0c020ab40fb82d50e421c7c38e92d9195618b468992c50882341433e8711267e505468c4caba5b2014c85e94ff199218bc6554cc9a9fe18e42fb8d12995753fc31c86970d224b6468b4a278526423a435c62f19d12166390831d062e18bc89682510d15180615681f7191512768c992c504710ab615682d504090ab632082ac87ff21ac51382e314690ec693c8b6705be2cd2156c1ab0c0243046648cab07620b54390871f29fe178c24e8cd3005e0ab41e68ce50d3e33ca156c11d055a1b9c068924b0e750ab6657831706360b3c67890d3055a1e7c4a287652582339c06e83ff19c9127618b831b093a00bc1dd90c5059e216418d8317059e19143778944997b1bb48184859997a1894322894505ca216469182470d26346a862c49d07761c7c37c86fb09a213dc09e82a7206232cc0b18645113940c68189062893b1c7c656862521de) (ReplayFast.packedGroup 6 0x41521c1c42107050dc61b88cab077a31ec4e88c6b0c3927461b88cab078631ec1b28e7b0d3e2742655c36518f60d9c73a4c7b86e20edc1e783c906ce31ac74549d186e20d9c7478365076e3a1230ec36706ca187477e83d51df118761e183bd1e0d0dc64e8836706ca33041b88cab03e6187476a8f3d1e0a32ac349869918f63c3c632c4590c8e319230eccc1076a0dc430e8f3906ca32ac1b386991e791876660837113a20d9465581f3076a3b5c312806103f232fc00d8021135618743c591491bdd0dc665c89d106e207e47668cc11986018465c8371198e0d9478a8f4d13561e2c06490bd0d2a3d3a661ccb913a20dc40f98ede99731a7c1b849ab84464b7230ec22310650dc66638cc113a20d944d58cc91e1a37e47a285f119861a5c7a3861d0c8e1184124931518ca32e44278edb06e2400c0f590411d95332666083b906ca39e265ccf450c8e31943428edb109e07ac4248cb92155319630e8c64998f1a6c34e8cc39e9633041dc83651e2933061b38e88997f0d9c1b28ec51c8532e676582231e8932ae6558f0507723cda655c3bf076a3c3263dcf3b076a3c42638d101094927461b2836718e2274463c869f29ad31e6a4f83c507b60f4477e4c7193a231c434f8c7b06ce0d9463c8c19876e0f0c6b549d19832274263dc36706ca528263ccd6518e70f3c6ba4c7186ce0d94a6b49d186ce0d944e88d691ae60ed46be49d186ce0d944e883c1079a3bea4e8c36706ca3c141dd8f1c9357006c9b044418b0a31c44d585b91d3a0d9c74784410e4630742ea85cd004a006c1b485df06d615bc2c9845b0a82151c37c86db028a3b0c7608e1f09be1b144e8445b932a116c22c8f72935711046388c1d06ce0da41b2836b18f231cc2c2856f0b26267462786ed1d063a6c4d58e8c98f331c42208c4d138131de1118fce98e7313460e836706d20dac2c2856f0b261cf44ce8c4f11021bb43c38ea727e63a324e0c36706ca191420349ab86d20d9422c899513821954212948b135527061b3836906ca0dac2c2856f0b4e164c2038c4f138a1a643768eb4888331c460e87230b9a0d9c2ef83650ace017c6418c95190a31f46438441191e11644ca86e513821b6c3628c90888300e4349868f191611046464c71983a120c240898f132a1f0c467833d1fda31b418e805f192a1a7411a4c6d983a265400d8c6d20de31a605b8dd098bf0c7402f8234983b307462f8367190a0ee41da8c6b1915317e62f8c1d06d20dac6368c690b4e16b42b74c6986ce31a4635881298db0da41b585a90b5e15ba62fcc1d06ce3a3c62f83b718a23aa260ecc1d06ce0d946418e851cea0ef46268e7898d70d9c6358e870d3e3a3a635cc6b077631c474e8d5d0d3607e40f986951d6e393472f8ebd0be231b2638cc6b07761a4c34f86991d2e353c74a81f903e617c47218e5318db00e403092cf208131ae1b28e850d3e39da634c3c9076a3a22632c061048e43cc85e4c5f86ce0d9474283b51d1d306660c836706ca317a42bc05910ad31861e993bc98bf317c6b283bd1acd317e1e483b71ae130661e88c1898bb09b419b922098b7069c0d4876898a3309c6438c4d1d3930766288c1d06ca16a42d78c831f2d31461b28e76989f17542ef86f8989b16b42d38f96987f11d44d54c3583ba24ea616c4291cf9309e2d885a50b56309664a8f96983b0d947424c1986ce0d941eb83c51df118d61e985eb0c691e362f9878c980301446004c0b8192410c89481d2981317b431e4c01805a055c03e4bff8be621248018661036a1c8c13d86dc97fb0ccc8e04bfb9aa203446e24a2786664c2a10fc427043d00ce2f880329027204c74f8e91077e3a2242cc8591c2a1364746485989ae135470e483d8be64102409c8131d260f0c743481387aa0ef474547d98afe16ca3bec5ed22e11dee01c83808e7f160ca65470d81b230b2384c70519dd1c0e382871119fe0a4c67a46ff8c621a2a02dc05b08b642c2220d03b1f961102019c03319851afe06e8bfa82930a9c26881488c6b210441f88450fa6410c3b2863483830c4418b81c08c6b185c01790d105aa4b24950837f090e104c2bc881280570154015815d00f9188638f86078c6a4b1a300c3c1190d17de62e8c0d0772302a27fd057181e0f1c672423f8ac24aba0b3cce919b20ed467b40918e0a306202fc09100be3212048c09103d207b40d581670c1608fa16ac05102ae318a11fcc8b19221c4c64041678e421c7c1b38d8e80bf017c16a823f1816059c04881ed1826185c0f48c090e3e1c7427f87131832505436d8299093242dc5ff44ff812207b416a805f182607a4604860b1a39115e318872108b61a2c1278bfc847f02440f682d500be304c0f48c0929fe18d46654167812207b416a805f18260e640f4831106360ecc1dc90570786302c6078c11047e460a02fc399012207a40f682d506220c6c02f816707660f141e094f32306340467b823f897612f414f823e873b0c4418b837d8b6207061a9870082cf02440f6805f0e421c7c0b386110c4218746888d0d0df607543454167812207b40f4805f198e01540b3860b0c1a343c66c87090e2a00bc6888d0108ae134427b92c90fb231ca0b3c09103da07a402f8cc700aa0e6438f85670ad6059c66c802f0382343c3848d1108ae134496487df0ece01f443084f702ae31ca0e0c02f0122))))) (q (q (q (ReplayFast.packedGroup 6 0x4c01088db015a479c45048dba4ae0da42ea85cd00264544450c1c9060248bc1ac869f271d176e2ea85db0bbe1734a23875b06ce3af474788a11ba123168dc88c4913b05fc0b9850888170d9c1b286450116102a1b4c9231b2622743ce88e306d20d949e488e90aee522c32a89c10a1e167c94e8827118a3de47e3904511821af4362826d05de420c46d4d93913a27043ce88e312464f241b483652916195428792991bae2732630c825186b3dd499149bd88c2370a467c75b06ce3a3c22c8ebc913b248c467889c92bf15dc6c948cf86d20d94a4583330b1e0dc43ce88e30036064c875847b06ce0d9463086991d9922763ce88e312464f241b48365119e26942bb832d29161954395886910e63db4406879d11c615dc8dc8945245e22744a3c5310b3d248e3ce88e3186a3b7c4918e950bb6173476549238caa30d43ce88e30eb61a943a18ce11bea0dc4287892311d2166c41288271eda3de48dc8fc7118a45b446049238f3a238c32a875b0d4a1d0c61a8df506e2143c670895f137a166c41288271eda3de48dc8fc7128e45b4491495f986a19543ad86a50cba1d0c3ce88e31bea0dc42878ce10b3620947b691b912be3c2e17a9246986b191461a4ecb857e19f261ac75b0bb6173435386a30e8619f24aac5d506ce009400d85df0df6050c2848955186937f620980b98d0602e43fd4df5931e233c32e89a49baf15dc1968d938eb21caa698c05f0446390a3cec7470b0a1e72661c34324b90bde17b8ed098d702dc9cd479d9e163e5c21585a50b262ff4199875b0baa0d9c00d85df0d4e0d641ab81fb06861be47f9879d1d1a006c01080cb0eb631ac6fe80d51e8131ae00d8021019622846fa8d3128da375a450c461016a24023adc5db0baa2284471875b0e8e31aa4a0cfb1246d1d6e3ad88a10882238a437c57b090e03dc437475b8eb62284471842b1282330c4d2853b13c6482444087871b25330e45088e30b0a0084612d1e906821d0439a93489283228460e88e28eb72284471842b0a1e14f42a1926f28aa330c7659285184a26244ed89e30eb62502612cc2519872284471926f0856151c2a1853d0a1e259c4cc891d133a1d6e376875a984b2284471842b0b0a3b2c66185a518493b2e45088e30b0a10ac1b383650d2631341888ecb02f6064a661c8a111c610ac2a1926f28aa0d9c1b28cc31e363d0c1da8f349e170c5c188835691af43fc7c848a19142235c671810b24d6272246bcf0b11ae19fc4d8901891433c2c46b867f0e7a220440694cd114215d480c4f0b91ae30fe23c8c3e9dbf11e423d898e9db70c4c7b44c6f98de0a6a766cf0b1e460eec6c14def8ab61432671c36506d6042c6714c6b97fa1a2a46bc8d70842176c2ea836706d20d946f78c6b29161a3c7858f231e7e3b3430b85eb1dae390c8b5802f1b0607ac3458ed9047a53ba635c8d708fe1a5c34892390cfe31ac2bb901898d731ac4d24ed78bd600e48b548d786d20d94234948b0cee195423484d319a64f4443d8f790aee1cac196847511ad367e21384251b3d3b5694284bf24d5366e73b8d9b1d291e76377879c9d9b0d9c1b28f0b1e460ee479f4ecb8bee53ca762cf6d0e7939f602f831d062208d2702c15d1c09221e45b88a1114a1f0c4434e33a5aa4be24aac125024e2552635c36518d63a12630c36706ca318494583b9078e359a630c36706ca3be46308f1e9bdf0da41b286950d1a522a6dad1430b39364e45b92f913c5363e4e281271149348e1d98d229ad3045c2664d238aa20dc268ec437069d346e23685a0915314c429288a89a2f474c4134d11904a168a686c673247133862bb857513791dfe3bf859c99a711d44e64c359b6a033c6c948ad8a62146445649e9928a247444e853129b90afe15f8fc8939317342ef89838dba208c36d48e3986a238c4f4874313060c8c9a987c51eea4c8c4e449e991c600844eac591068248e439a89b489a7163426949b58cea4c32471c8e3186911561b483650cee11524adc2e912770c9c4ad48e391c627a449d8983064e009400d801300420ba47b189b50afa256e7ce8fc691c7238c49dc9d519a624ec4f485d50b9a177c17a86fb0dba3efc4ad4cd393aa24ec19983530686334c16f895a93ab208c8b6895b13aa27a42ea85cd0bbe1b6c6704cc98b2a33222c4c5891a131d0c681c67524bd34067d8873c99eb0d0436e486390c61c6a15fc01300424f243a182bf015933ce93586dc99df0d941b5913099d30d040cb4ce38b161332670c6fb0d8a3ef266cc36506d61b5c2c484cc99a709ec2e685df13d21b743638e6e999b0c8c9fe93529997137c7194cc98e3a16447cb4cc38d8a330a663d1b912bd31ae1b38e8f18d60ee47584cc38d8e24c222ac58f01561152636c4790b41313e80a859a89a70da41b2927e88571614636842b090616e434987410b66164c6278441139a278c3768e9b1d7611747b8442b86e210ac2dc8741197110ae2c28c6d06e20d9c00d836500421a6c34f84810b6a263c4ca85930826267406180b7264637146e08dbf1b921e04269842b0f55330645b927325a6257a65fc41308de476a636cc6d0e8232fc1b383650906101a65fc371197131b61b885b90902120c4c78c6d1b4a02847f688ce98db16e424185850b6a159c6364cb988822692655c8591c3131ee134907693a3164c282461d868a) (ReplayFast.packedGroup 6 0xa4e1e58c570a020a4c67f44158d7a017c18e8311046a180416c8ca119ee088c2128aaf07921a8c38d867f1d8a21721bdc5f10ac215b4226805f063a0c4411a837b07720f2c1e98e431a62303c01c881f0f161e3c064884b082a10b461490ad188a43340f78cb0882b34c485581ef082a4334658437b8be2017c4748e43084a017c38e863d22d6210401b87d318aa0dec14b84990dbd23a62f8803904464ada471c05f0e3a33e46518d0b007217e41e588e311d2417442087d320061dec0dc849925c523a630a86191d6a188465b48e38026342c02f87210e3e183c68a88e30c2218642f181ad196d238e02f8ca30bf200e482e88410fa6400c3bd86c9037118060f88600919f089c6104601992a1804349869f11c6017c18e8311062e07ec34c8253046a23b460b8d0519f6233c1eb88cb11d123b647a805f1c8632c44768cf891eb017c06e8c07180a3054476c247044622ec47448e3863a0c5c14981fb04a60c6c18b83ed05ae31fc47688e3192523b61f68c6691c7238c12382b311de23a632190c08c033254009869f190a017c390831d0e3e0c4418b81fb0d261a64320864304a608d42f188e90c02264446588f50d06233a474cc0f180e305c6328c1491c730ac60b48cf80be32941118d12918b00e43e990030ef61b2c0dc48c18dde2a4a45bc71f062e0c6c16782cd0c4e4622456c05f0e3e0c4438e831b0bfa31bc10148a1807a01940b6808c8eb71c7436f8c910b9b2f4c5a28b4889a711d42d0445b85ce38ca205c48d0a6a13121b8c013047208d40498fe886d7088c5ff43679c2635240a88e0686cb4ccca0c8736801f003c853430584da0096084922080370c141a74013804a238c00d83650816116c009850f06e2149494689988027134c2e6845b004a238c00d86ef0026047409e928f0ae6253a009c01b09a6004c1b583670dce116c6f78f8880271b9c009840b0dde251445089128027102c009875b11522654450892a9153475c7b7902a8eb7102c47b88a111d9004e22d8367003604f428485390816004c01288e30eb626644ca891d0ae60c8ca61929108ba19aa3adc45b06ce006c09e85090a720094471875b114224ac49884710ae651a4452c0af2749228601288e300260c8c23d866a91330c8c335489185e6457a22dc45b1122134c012851911c5134e01288e30e762204406840b25ee168c2bb84691dbe134c6694891804a238c39d8881101a102c4ce85df8a5a175623d85a288b71bb401288e30026102c4ce852d298e33244f1440b8036102c01288e300360d9c234847f08b616844128f6d0baa14fc22c45d5804a238c90494e11389116e01288e300360d941b59277136110ae26f8e88804b17542ef842b003614f437c80250eb60d9c60e8c51133a1bb47b8899508b611747984025804a006a3f6d23524d51e7613691a0888320243f640258a8e10aa009c0130b9a25e422088e30026149401245cd9046006c2e685df1ebe33d467144418036004c2158547183a259a012d29912e5006e01288e3085630746288c2700362654237898f09a632e200dc02511c610ac613853b08821c74626801a888310ac2208c4d0f390afe362857b10ed009615f850f004a22a408b8cee804b0afc45680250a62226415f850f06ce2244191834f08b21f1244cc899057f22844e48013057e22844c485770b3e209c7bc8fc7122e165c3a488a526ae25e2452c36506d6162c6b448a180260afc450859f0b4615d423484d312d9228615f88251eea240215fd4c711420afca72859f0b46276c4d8846909a50afe4128f75116e0d0415f932311490afe38e88251eda1cec3738f7505da230413182bf11d2233c46248e984da0d1c18f81d505e2446245bc8251eda1d6c663826304c223a4a07890e9143531c45088b705da334c2d188231181228645080251182168c234847512a923063ad882510623db43e691b9069e098c1308323118223b4a07891292ab24ac191866b09a630fa4a4ce97137a3a1a480c013264625ca467c1bb1161226600985311131228608b8cd8910f0c8c44344599eea3db422c488785ce0d3a22cc73b0dce142408e819c888310ac3ad8367088231446428c8f08b227323cec42b0882314446789cc804b009400982ed05d6245a012c01311320ba4448401b804a006c0a28e9d1c3e233c6c74021868600822edc3451f8111567ab82471dc10afe991933b1201004e15f80130662489a1b4cc4f23710afe3ce88e3057e004c22a8ce106d216844128f6d1eea46e4991894886d3004c3ce88e31ec630fa010c2ef22ed004e15f89e90bb622843ce8d2311c60ccc1b48367004a006c0098021134a11fc0569349110e030c3d2855b023645b44aa94a7115926962e685df0db626944cc88a90d8a3a924f4c79d0bb622841b48551080211fc0098021015a006c0618d268bb7176c2c5833300424d222edc33313d247042ed49e986d211fc2c588230b9a177c1b2836b13d2131415f86dc93d3162c41183691fa211146c98333032603c425f87370a1e2284009801b011a17340e4836908d21e7447185d506ce0d9410082070b460bd441288271fe627a47b68f79198223142bb832d0e56088c7208e3f0772391a6c9c69f06d1092e7518e891b8a092c72a49c1a372405491f49239d82392434e82231d65236e06182549143495c1b485d50b9a)) (q (ReplayFast.packedGroup 6 0x150c3ad43b180ce017c18e871f062202340ec81d500761bec1d882331932333c611822111811136009863b1fea059c0d687210e3e113412786a30c0a07642f1444d9fea18ec31880d5190d10b65a18c85191e118461c442980820e421c1c02d00a201f2140c23f03720244140871f0ace15ac43086a88507039c0b6803d22190a067fa823f837218ec048805f03fd080e36f9089098d06e664581b90122190c009805f0e421c7ca4185e30c5607f20dccc8b0122325402f8311062e0c6c1a981b9053a22b411f41b999163254048831706220d4c11f8013062e1c7438f8c95040602440dc831106a61c843a48283050217fc020839503e63dec45b86410bc6244485089328503325404881b905010dee1709336850706e41fc828180261a6434f85610ada113438f87212762017c18e8311046a246448f88bf124e11ac36041b98622017c18e856d0e3e158438e827b040606e414083f90d3e1a6411a844d296e43ac0dc4281862e0c441a9823f8ace1584380869f0b6506e602f81b91932329c1408c548373414c13f828318b1048602f8206812302443008c8a8123180402f8429012201e4100409181221804214837b0ace15ac8d7812102e605fc662412180d20c442b08382812302446498c95037210b42148c8507861a5c1dc86010e3e08fc37d86fd0b8e048427b8c3710ca01940b990f082430c7418b82530ace15ac28285b10d3a1c041a5812102fe154422b85f700c2534c85e85010f3620dc428917319b64c5462045f7862215842298cac88af0c442b08cdd08a712f40c9423f992a06e4216883b0b620bd43804121980e305c38194d2812332540dc842d0bee10a4a81805f063a0c5c0488121047e32742f684530d2e1a741298ced19d6191c12388bd0dde1ba487d445380be3274111869d19d508fe37381b908d232542b3856b078608fc22985b102fe115a229c05f193e088c22945f786221a7462f44578d3a153c280850d00ca4ea2229d4f510c908fe1dc83c3192a06e421481210e0a114c2d886970e020d2ca698d19047e3372229c3110ac221946838f810325048665783c3077232cc656823f024110b621481b9085a321463f86ef197910b602f842d180e301460d8c0d0bda44ac9658cd0885b017c6498c7f085a17b42f585e719364b0c651442d990a44ac965862d191d10a60f78429180502460488c0c88533fd40f78621085a32540dc862108a613446498c850852137c2d88c6702ee153a229c62100be31f46498c850c2a302485f92c8885b0f6c1e385f719ce33c411f8708812317dc1e18c11047e0242214cc930e1632221c1d3a9032908fe38f871d0c1231d20b3cc5702cd06e60dc838321ba08fa20ac05f18fa323c6459185183d0e0e1c181ef063a0c5c20a8253273e094220ac601037210b435f8603082a10a430884570e1910a62b685612102114c2808aaf191a321c2148c1e8e1b312461e8c4b188617b41118061221622a455846bf8c0618041c1842d00ce018c61c861181aa33dc65885ed29d9180e30081b90706105418e83170c06019c03480630c22094431882450cfa0354360467d816e29d2318c6311891180e64a860103720e0c020805f03de4b7c3014631988a0efc6214611996a32bc1df8cb08c07010404685670ac20c04a894457a21e1a8a1c1c1b90c02325402f86030d7e18441c18e431942328c6028c9d07b2179c8b886a3107e0804821805b0c6230ea1c1c05f070613fc2f682010cfa210441f90032086207c000802d181e303488390b108ae305a33ec67d19ca1bae30b8c088cfb1df460486eb0c4233c2308c6bf082a1c8438e860521ba19f4347861119ee1c34609461180261c6c02f871f09fe232c5588667040218440ec8c0914e221043419003231e30c238dc05f0e951afe02f871b21ba1afc3a5ce43180a036461046bf84421afc614471b8d82037438146318e4218c4127868a8e07017c60282231829180e30086028d8334c467c46039fea0dea280c05f0a02233c6514501844608846174383870633da20ac05f063a0c4411990dd18bd0e0e06e8c12852701a404641b98c02322c1498c9500be1c8438e84151c86335401c85f90d1e33ec30986c1070643f476b884108421f4c801867d0ef606e4301849917a633f21c1c05f1c861a3c67d86c119aa315c28083d3181e01a40bf8383231e4ea4614438380be390c2fc80390e421c7c38e87930faa1c0c67e86030db619f424c83828d83017c7218cd500720c7418882190466207c801884121fa315c28083d3181e00ec034817f011910561498c9519061a3c6478415085b017c63e44158c260f2c2f587210e3a3b5c6048421108220fc80192dd043219f43018c910072400c0dc87d30ef6068c1ae871d118a1b045e886810e950dee02f82008527320c2b0856d089a180402f88e306f6183c1498415085a390c67e88e90e06315a216c013082a017c390871f084a0f2c474898b0d46329c2f1862d0e0a32a220ac01300be0c7418882350e421c7c6508cf70446109455788d1076a1a8c43585e28527004c2b0856d089a017c18e8311046a1c8438f86110bc60a4c6508cf7044610944684293835a185430c8293196210944c5437b8c02238c2b0856d089a017c18e8311046a10541bd86150c320a4c2168425155e088c6548621192d10b667f86211961) (ReplayFast.packedGroup 6 0x232c38e88d1127a173c2f086dd119e0c441ab88e30c6202441a982d90ada15842b594870d3a40bc22484cd098a05f429b82f51166277ca00895c91a3232c7b585cf0bc21c7436e88cf06220d5c46888e30d8e0d4c46f8577065a18c4048856d0ac215ac47b94870d3a23d481748f78d8e0cb438e8631012215b42b088f70cba247c480c47f266123de363872b10d23db48dc82f5122123d632a94870e56112443484c51eda14dc904893291c702441d9871d035a06ac6538cbb0442088c6198d15290e1a6421084491a1e337c30c8ed691bf173c2f0871d0dba175c26082f50df6255c3778d1e91a3232c188874706ad233e7b585cf0bc2232c38e86dd11da34843a38f6b11961c744728091117e237c2bb86451f8e500c43482f51eda46e4461488d8dde2572417c2231d9d18c647186c711a116560d781b106620c7a260c9370d8e27921aad1e31f16221a167c579197d09fe2bc841322f5073e0e782dd05b622520e7c88d05c22452066c0110032007c1aa80cd0d7a19a413f81cf117e507412f88ea839f09fc06686bd06aa06ac1a194b1039d09fe00c801f01860d540d680cd04fe0d1c0d7825084ff06aca0b827f016a02dc47f427f9b7a09fc6dc427d92321b1c4d040cd86aa033413e830b059e1b8c0d681ab03fa004400c8f5f01190b3e18582cf0b9e004400c85e10dc21b8ca418109011910266dd80d51ca50b3e2e785e1036206ac14d8cf284fb03340d6835503620b3c2e785e104fa1c744c1427d8b9e00440d780190362007c318831f0682422a066c355019a00440d78019036206ac00f8da11cde324472488cf0cd2102418f818d1c1609f40e7c1cf117d10260d68e5b068e13021aac5cf0bc20bc420486dd06aa007c17a80190b2a0d1c9584595835a396c260d4171b9a522412288f28813004400f80cd05e20bd417c84c1015a163c0d7801900461c74935834128423e9c15e83470582505c204808d105e23dc47a84b512023f64a42901b0ade16a42ca4901888a521247ac011003e23d405648f78bae00647fc8508905f49ac0088023105e23d2204c011003e49ac0568023070a23d44178409252611fc339948c8813004400f926b096a008c41780ad070a505c38e858f0812240447b81fb2909240680d942291ef0e142eb91148813175c00c847d081207ec88a43558022007c06682f105ea130405686bd06aa23d61a0936e86ab0bc417a88ed039e0bd41aa44c18b9e17847e486dd1b421304476c8bf0d8e2392260c5cf0bc21b746d081cf06ab1b1c1318984865f223436388b2839f098c48a40cd839e0334050809f065e0c2c12f92ed11f10cbe0e780cd06aa0cbc2b088ca86ab027c7e8832f84c6097c47941cf868e5072066c0cd05ea231c0e7941d019a0bd41aa41cf868e5222066c0cd039e22eca0b80b51b79073e0d580cd1c7a06b472781b1054e08f41a39305059e073c3cc9003036e0cbc73541cfa19e073c731861901ae219c73483f11a910cbe0d681af28061a3412940cd819a0b640d681b1065e0b3c1a1834706ab5224463432f819a0b6419785d70bc21be437381ad036204f4843938511750cbe066888505b2027c2e785e1036206ac476834305d622fc197835505360a74260819491db221417688c6819b033447680d7035608846a348ed8022006404682d90dc71914a0140cd813e479c92a8fc90dc60334471c93d0d92275a066c09f24aa479c16c80a1003206ac00f88e311ea23b46a380cd018636e247ac91f0d9626b2476c1ad0362163c891819502da0c2c16648e384fe2346362892c8dc7027c8f385cf0bc23f2492a86e30356088472448cf8686232e1998fa6918b075480748c19a52349469780d71b2122f660c8d64916f501c41245f780be0c7462f82330d1e17da456c13105be1bc47c14877a5aa067214fc26d05e60a7a435c57b0f55106e10a841a90cb078c12a451b824e146c947486181ce064a42ec08d1a9120ee97888750f9a1dee19382ed069d1d6e25280f126351d6636488768cf719ec992474b8ae61d648f144a7a202129a390c16b26aa0d3a38dc67f1fc91c364dc819c810f021c04080268e13024c02180128e07018c875462d8c5a3f643258280870705441c1470180de0eaa36ac0b7082611bc7bf423b8b2608ea360c04726660e5c30487368d7f193404b841e8027004c7be46a98026289a350c013294919a600986688ccf004ca47463180263e32310c01328a5185600993688c23004c89f460380264d72300c013261517de00991ee8bc7004c90a44ff802648aa22bc013262d113600986a0821f004c087442d80264a7a20ac01325550e76009866686fb004c36a435b80263f9a18dc01320d90c5e00990288503004c1ad423f8026178a013c013004d07067fc85d1083d06e630c8c0882cf01a488b4121897a4032048c23f0242059c1ce809103720a047fa863b00be0c4418d8067062e05ec14d81c118fa3204629841504fa4204216431780ce059c0dc863b03824ea420a41c1873a11320b3c39d192a02440dc828106220c5c0e0837d0c763fd40b38311062e0d4c380804100ce1134351921d0a860232226c7210dfd07060dc8ff509fe325414085b1012207021cec39d024306e431d809102410ec63c892f0873b325404882810372017c18883170636019c1ce844d06a61c04875829b0762))) (q (q (ReplayFast.packedGroup 6 0x40c43e9900309b64b9c8bc89ab006209fe237827e91eb1d5c70648f380d206cc0e592e907ca3abc04685ed10a607fc0b9805d1c3923b63898e7091d71c5c75348e38e2e39c246dc15f02b238343848e1c919f03746ad48c78afa104c2ac48c3868252b2459c4bd2665225670781511ac1165619185949117161c480445b8646116a421c3c518311c9602990bc847714d411d440b8afe102a02dc3bf00b51b4e2c686d28dc717f4845431d862a0c7235fc43f0d7d1a861f591108c071c748fa42bb868e0aea2cac2db2565149e19c86a08227208c089431d863a180a204d22510490a8e085937284fb437420242318a624a620dcc20d285506c668e859e835f475439e41118a4e06e408884550662528c32a81af035608cc04f80ab036208c448588eb11f20cac2be872b10e21fbc21a88fe846308c41a182a284631954118890b11d623e4477832b0afa471c3954231835a505c118868f123106c619894a3035a45b40d882a310464ed4a0b83510463397c1228dd0836323bc48792d31115044629387250372149c11881b1061606ac32a81ad0022006433a867704c2242c47c83270afa1cac43a87cd069e0b640fe94030c8a0ba4046811111d506c632a867703620cf415141b1836206bc1a688f904fa0cf418f434d8e3a506a13ec09104c2242c193857d0e5621d432287cd28fe500a118c1b90a4e0d341188455130a02ac13e896885473e9c0d68c7f192a091c34788ec84fb004400c889511e622cc046857d003e03140d6827d12fe120c2048245048e37443478dca84fb11e480c8247049209f434e8dd484631154118809f0caa261405589690afa0a8a1a6c527035e06ac119833d0a4d06e6293834d037216543718725867a528a371c455130a06bc0d586550cee25a42be833d0466027c151c2a310e21fbc21a896e854706c40d5872b0e4a0cac35e82a31229165629385951cfa06b42ed868f17f906e629381ad035e00640d581b906621874837823283730d3411e8527035a00440d780190356007c44a833d294608cc05589690dc609943d38843116607ec04683b3118606e434788da918706b400c906f122106e60d681ab12de11bc79f8ed90372390a459c1ad03560804322869b0d32258c03d84771b051b8e008801929061b8c046434d8a4e06b40d781ab119e231c16c834d08aa0cf4a5182330caa02ac45988c311c621a2459c2ed1165231e2eb85cf035a06bc2f081b1067a528c46382530c221a3c64a48c788aa0d1c463832711ea22ca467c8cf0a4d23961918884919f06ac19e88cf064e0c8c458893d05fe0442467c1ab067a22c4a0e8347118e0b6408888f6918f06b444248c3836206ac39394390d7a15f414e88ce910b23941a74527923e249c48e8527054e2212293c0cb118e0be417f88c30a4e24ae7b294de924f175c2f080cd0df64f1c461491f8196231c171891d819a230a489c2f105fe250c96988948e6f017485e8ebb21663aaa22ac34108aa247c0664455923a24ac22a89150e6e1e04991896e88ab24744958943122625fc936882328c2115239bc7af0e6e1af4495891d128609a493580f1124e3d8c463832905be0a1a493c3410b22007c49347378682164400f873726de26d2496c2db04d25102495c263068216442e785e1003e247c98680cd26de22147af926d0dc1249e9a4891f8cea528a458c33f1161247600f874327920cd42c88d03269116561a28594923302d46dd8917848e372a489c01f0b063092488c69104a9243e17e811091ef0ba4171891091db06bc0d88c8f063d231617888c4822306c40d5811091cb1f14471cf751eda224a088c29b02224ed2465c57712b522fe32a9438917715dc9c64893833e4fac39e4885910a4b4c461482f9ef249923dac5310d4b15dc2cf45dd929651ac4ae452786460c9445f45018a4e538a22ad49512e910162c88ce8839f073c488894305ce224a065c0cb05f606ac280830b019606c414d829d0b9e178492081170db5032e2808343068a115447788c3080a1c8c06585cf0bc21b742ee874712ae4c2426045dd865a06b40d58ee3105e091c680872688ab101439180cb0a020d141a185d70b9e178437d86dd08aa23ac16f86ef1dea0d447ac44558b9e178420287230dba032c28085e10686175c37d81ad0dde3d6422a83510d26500a260c577297910160658501068a13042ee88bb080a242a2eec4c10a020d0c2ee825f117e50b444245dd84be230a260c4c1285e097c47244c18a020d14a17890a880b0d0c1a288ef11d609a4445812505ba10143da91e0880b0d0c1a288ef05ba09a419487af28750cbe34180bf249909f612482471bb1032e06586bd0e864a12065c501068a0d0c47688cb019619542f083430bae1bec19686a511be46e443d8f790e5615dc26087471d85032e1a18345080a032c13e832f1196177426088e30d4b1b1c48845dd8bba175c3a384810d161a92471c5770c6314b494e432f8c6217842eb86fb26260cbc47188f5a5a62572202c6310b0e23d2065c6310d7a17742eb8019003e23d423f83851202535434580cb0d461014a4248f58bc2175c37d88cb11c7233c32e8eb511bf1b1c468c6ef1221233e363891e919724f44ae890b06524982280c5cf0022178400f88cb0e3a1584188856d1ed61b7446783570122238c31888d10a02240405648d19ed6) (ReplayFast.packedGroup 6 0x52670e87091b9d014601a8f811d7e1c4c01a8f811d7e01447259183097a100a028ce71006a3e0475f85e90096105c0188e5d03de356c0168051097a408490e84211d6a20f4111878f2006212c42086630b8218f2028c1ef1ab600b420b80351d4e473470e805102b2035c3c68148882f08840f78d5b078e105a201c7111d4d08860188e5c843f171c1c941b59fea397201ac2211d5e06d410f90b51d7e00d472581f511d908a675381f511c5087e11081b5006a392c0fa84db1d5d06d601a8e4b036a373c1108eaf1926356c10f84531d1a08a41d983d907b6460c8028e9b1d4e12dc21c91810e0108a672e8d5b1d5e142c20182290c5e3aea285c0611ab5114e6ad806104423abc1e3821f1cba014c70680351c9606d46e782291d761a4475a92d9108a035c285422980a6013442980d70bce368c75a8449045e41fa10fc2211d5e383401a8e4b043e3ad42f382291d76184c2298e8d078e015431e80dd01ae211474d850b9b461d948c991031d4d114e0da8dcf0c6e100c0304229843e3ad41108eaf006a392c0da8dcf1c1a07a473882291d1a44b41f188ea84530f1c30b82290055100e1f082a487071a3c761421f84423abc01a8e4b00c201349628ea70e2e07a47384035836a373c1108eaf1c1a00d410f83831d6a100c4209003231e207c6d18219008e112483f44039ab63abc22984031d19114e0188e5d1d5e18dc28584530c6e093c325868a8707356c0188e5d1d5e00d40d9883d0f26400c3b2884108063a3431b850b18120e0c3098e1d1d764b3487c450b87660a92201c3c70dd5087e0188e5d1d5e100c80188410a163a3410f81ef1ce1142e03691548807463c40f883d1b46086475a8449215906d61108eaf0806392c2f681b501a2356c1f283f71d1a3a6c02d90bf22e1114e75d86131811087e30b8c090786087a0dac4031c9608847578e0d006a114c0188e5d019e368c0da84179fea3a320dac0311cba437475a883d0f16410c02d8e9b106e07bc30481b4880703446ad81eb01a2356c30680af04423abc72e824520e21e7c3ee84171d1a016c74d83f7106e100a20bc2211d5e059c317825503ea39c428588eb07ca105a285ce711cba08847578e0d1c3a0b4c0a982ab0e26280c75f90b50309136e4718ea688a703446ad4403819e368a1fac0d51b9d08861108e4b03f2356c07dc0fb00c108860188e5d04423a6c1fa8da301ae07cc6ad4221806239740f988ce836b06d4738421f9d4e42d40dac7131d7d03160b68e0c8063087c74180c51ab600c474682211b9e4b4475d81b51d364ba4757804107ca01a40d981cb25be23cc1ea8ea6844306d406a8e9a836b03146ad80311d1a087c74192e91d5e17b435092c31d763ad412382230c8e08846e790710f321e6c42490030f4e42ac33081b504ca0dae2be895a844303146ad80311d1a1a8475d821f1d064b0c75a864725d201041f280690366072c15281ff25be023488e85d30b8e05e40b9850b07263874246873721ea0dac3cc421f843e088474d421f8806373c0628d5b00623a342298ebb225a0ecc1f8821f1d5e368c30c914c88a7100c6e780c51ab600c4746861f08a6087c6d1803b229a3abc1f884da88a700c474680c51ab601a41d983cb1ffe3aba110c4031b9e00e40628d5b00623a348ba86a11d5e3aec110881f0f16400c06488410e6e43f470e83cf22c63a9a110c2190446088475a8da3088a42b2201c0311d1a03146ad80690366072c02c80cf1b4600ec06a8e9b07d61a8475d90011d5e4b7c9708ea687f31a8475d41b79d3645d409640c5836e031475741b7836e3a0c2fc80530c320f4c474885301ba3ad475d81d38d223a6a0dbc05300623a340628eaf0c3206dc85e90711d76373c89683e100c106de01687990192400c3ba918f107a0ecc0a4cda321ba3ad2096c0d11b9d03160188e8d01a2373c8ba806181ba3a6a018c0c5006201846ad83c107763a6c74180fb87ea20b2030c03107660314312806101f63a0c01c83b5076e3a6c75381fb1ce204b43cc90030fa904b60e890cd22ca08f46e78e1d00c644248b740fb818a17fc01883b300820e5424c812d1d360ef4753916f03f642d41fc8e1d1ce23afc706803501c2054c07d412d818a01840964031818a01842298d5b03a63a6c0188e83025b4b0c1fa8eb51b4606dc096878a806303142298d5b03a63a6c2018399006205240fd8e7088a703742298e9a905b035c6d14453805a0314229878b0fab20f434d8eb488a70184096c0c9217a1a5475d40c59d5e114c0968d5b01ae0312096ceaf08a618940e98e9b22ae04b2229ceaf0c4a06cc0e583b3078e0efc1dc83c31ab63a6c7418ea7025a010496f918f00c61e2c6e780c9219904b675781b30396368c06283b3078e0ee41e18d5b1d063a9c01d844325be428c8c8858b067a114a062cda30bda189403087d51ab600b43ba80c9105a417c6e7823d012603140358e1d181604b403e47758bda1dd23eac5ed0c4a1d5c3bac83f0c791d5e064916920e2373a0e9c6251dba373c0e98eaf0bda45c48ab883f22d2368a0e9cec71d761a4c7614149829238348b387570f161e4c75390430faa418c97384d1093205d42a641498c4a018414187990fb6074c0a4906289b7216c018806522de023475381fb02da23d473840319d1a07ec70e85f91ce220843ba82ab0f32)) (q (ReplayFast.packedGroup 6 0xd4741800107a6356c1e58e9b07723a340158e4b0d420f3c753802f09ea387439b81eb1cb900be0098eaf006a3a0c00083d31ab60ee474683b3223900ae0178e7100020ecc01a8e8300263abc1dc8e8d00fa0f3c75383d31ab600ac0ba817b1c3a383481c878b019245940da402b80020ecc01a8e8300263abc1dc8e8d07a6356c03493a91b46004c75780351d0600041dc8e8d076600aa017c0131d5e00d4741800107a6356c1dc8e8d00d20f3c75383b302fe4ea46d181f51c9600ae0188e5d0c6e033c1528dce800300ac72e80011ab603446e7806d01ae41bc6d1402b806a3a0c0098eaf0c3241740008d5b006a3a0c0098eaf01ba3a6c015802f1d1a0f9c75380311c9606ac029883f108a03243b2907118c6035c6e788db1b4500be0008d5b00263abc30c80351d0600ac1cc8761081a00bc41f81290c6a03248218e1d1ce241c496481770ee6373a017c0311c9600046ad80131d5e037474d92d91d6a035c0688da31b9e0114117844520fd000601580131d5e00bc72e80311c96000474d8401045100060008eb5005e39740188e4b0356004c7578619006a3a0c7dc805120b6368c7468dcf012643241178069215a112c293400180263abc0178e5d0c3200ac01a8e830bd618f4a768841107e373c3e980630066368c8b480931d1a0fac74d903b0002437c885402f8056004c75780351d06015430b8e8d07d63a6c02d8eb5084a31dc017405b80263abc02a861307063aea02ac055005600d474180131d5e17ac31e916b107e108482180611d3610947dc8eb51b4602f41f78e8d00b6373c8a690ad045e392a05ec0351d06004c75780550bd618f40308e9b1f72368c42087d31d4e1c4475f81491c9645341fa4061806a3a0c0098eaf0bd621043e98381093220fc821802b08020fac7538e8d0e22127c8708ebf1c1a38740b6828301ce1e547254055806a3a0c01c802f83d6392a015c02b1ab600d474180131d5e17ac01787d3093a126402a8e8d00c201f431e88450eca02f4738871705aa3a9c7618e1d0b62152205ec0551d1a01f401a8e8300263abc0728eb5017a23a472540bd80aa3a3401a8e8300263abc0158d5b018a3afc01787d3093a126414a8fe101790396030869d1d85031603080131d5e00ac6ad80351d0600bc3e9849d09321cc438984a11d4e39c47618e0d0b6205f42a840bd854a04b203ec0131d5e18640da40618056142a02ac0131d5e185c01a8e830056356c01787d3093a12643b08ea720ba185c02a883f108a410c3b292c918c613440a7854c805f21043ed8763006a3a0c0158d5b00263abc2f590fd01a23aec6e7912d1d1a1d8402a861722e23a9c1cf8c631d3613440a7854f0b623b0a015c02b1cba00bc74680131d5e185c01a8e8303d6392c4748eb503de39c43898ebf1d861cbc03088410efa1a7474d40618fa6400c8bc92e725ba108424c8219217500be0da802b80563ad40098eaf006a3a0c2f5802f1d1a4b2c75d81d300a3004c7578619006a3a0c2f59171107e3ee43ab8da2805f01440178dce80a300d474180131d5e17ac82d80591d36214c1fc402f80d200c4725803f00263abc01a8e830bd644b475d885321fa01744208e1d0fa6458c753849f018a0232015c0311c9600fc0d580131d5e186401a8e830bd618f4420883f0fa603240198da303ea39c483890cb1b9e3874384916f1c1a1f3c75340138026356c01580511cb9004e0158e5d082e004c0fb8e70802700ac72e8053006a3a0c01780fb1c96018400987990f3e1f4c3b287dd258201f4753814f02ba055c7068e1d01ce0fb48ca8e8d1d7e418c83285f506fe434420985790936235a030c03500c23a0a009c02b1cba014c01a8e83005e004c3e887d720861d9c960807d1d4e053c0ab812d1c3a0fb46238e8c802703ec725802b1cba014c01a8e83005e004c74680e51c3a0fb40398ea720021cc474d8ebf029216f42f881d1017a3ad20a4c0351d060dfc24f8425084e383475a82ad1b4503960098e8d0056397401a8e83005e45942df861f06fe3aec3468eb5084a06da009c02b1cba014c01a8e83005e20848cc90cf1c3a08f415380130fbe1d9c03e814f018204b2009c02b1cba433c1549199104203ec725906320ca004c75a868d2729004e02980351d0600bc0d285f129b60dfc24385790826004c3ff87631faa4b0427240bd8056397434693b68027104c70e81ab006a3a0c1ae848706ea15e43ff8fd509ca127c70680e500921d3404780bd0026373a072c48901ca4bca07dc221005700d474181f31ab600ac030c3bb079a06dc746402b805638340f68e4b03e6356c0f88e71035a035c6d180fb0ec6400c030850a81f70344600814880c300d474181ed1c9607cc6ad802f0fa900ae01a8e8303e6356c0f88e7103da392c8b387930eca03446e7802b1d1a45d4285402b877600aa01ac0611ab600d475780fb03e6397207dc0351d5e01846ad805183f2105a01ac3f31c9601846ad805107ee3a6c1fd8ea7076603ec7468617006a100c41f904321c2016c70e8dcf006239740d6870922ae368a201c3f31c9601846ad805107ee3a6c07d877d1d190fce01a83f31d7e44ec7b192a687e701440308d5b07f6100a07dc0611ab64ba41f280511d5d018603080fb1d5d018601a805108a644ec75f806107e6100a229c061088620b220bc0311c95) (q (ReplayFast.packedGroup 6 0x24fa2a4c6bd0e56195498f45278e8e4ffa087c35f06c2043a271cf5b00a500c6018874109c5142e1f989c287f31d042dc410f88c61ff43c4819e8063120c01883f90b7103661b18361021d00c606c803109360fcc4f044a98906004a24dc483093500c63a3803087e70d7c290842707e500c601880d888fb0d8c1b087bf01a71f143bd40318a4e12a418b857d06c20d8c43584f507f2149c25483170afa034c193850b023a049c0ad84b70f8a3dd47b69323006211f44e144a987f21e043e3819d096e056c0ab835d06be12a2293c527062e15f44b5847d26be25f223ec47d0935149e3c0932312e1142e176887689533a242548e7889ff02940548069004d00c64d980310e7512de193834e89530f946a843f386c60d8429087ab10220fca227cf750f0e1f14440834f0e1e1cea06cc44f01b20fe425484830b721d1c44b84ff096e25da27fc515093625f225bc3f909fe1f6425b856324124f9c43d896b0afa0c5a27fc0f109ca042c4bb44e586ba0d8c1b0857b0d8a465a271c3f90b720d741af8e8f07c23a12254c44f01b2120c1fc849f0ae215f42bd80130b66158c25484e30caa411c4348f6d241213fc45544e38aca120c27284e289ff26cc00c89ce89cb159427284f5935e3d8c13188d889cb222c7f5826311a5138e44f9365114d12a635e86c70952227c9e988a6895349bc84d892e893f0d8c1b087bf0f5621a443d938d0e0e1cea227c9cb089e164c63589e0889f0fe4241907a821f447c0ce40d987f20d7422580d9093e27842c9844f0afe12344e584a90746138c66b92a90ade043c04d80b71bc9138e1f086e489530fe42c9857f139612341ae835f19ce47e477d856f027604dc1c2838924f6026c05b8dea889f127c4ec844b13c2164c06c83f9089e0d741b1835f06c23a2473c85590ffe0f943c48809033a485c252449f81b2112c24f84550952273c2c2801308d211f425044a98896036424184a90afa006484f89b28953120c1b183610f7a21cc7e3909f24de24d224fc36306be0d8425484b708d211f49898971093e25aa270c35f06c2136e05b8462896f4c4c84f897c8953115c24d846908fa0fdc250c36306be0d844d789bf093f15f424ec0b7233a1f9a24dc5850025115e1fb89ce81b3112c45580d9116911561ae83630d8a15ec82892f081b30fe41fb88a706ba0d7c7448e7907c2427a069c35d06be3a2473c83e107ca3a446a880d901a6367487b8dc488a70c9ca62444f8ae215e47f789ba884f109c16a42ad86c60d7c1b087ab05590fe6287853b0a8e0fe4226c44b11550fde2bd83f688970d8c1af86ed084e1382222c35d08071cfc35e91bf07d90fe629d85410806201c1fc850f085b0fcc213cfd510fa48221fcc50f06ba0d8c4e783f913c2105e362857b09450fe61fc8579136610561a087410e69100e2a0853b0a1e21ec3c087c71022100c2b883f3139e15ec4f0871d082a25f481682ed033e254ca02873d069e24d41248325120a3e3c46e441586ba1d1492991bd1fa222cc74244038a8214ec408850f06c60d841f989cf07ee27848b083f98a1e0d741b187ec87ef0d741b183610d8a0fd68e287fe87e70d8c1af812709c50ab640882ac87db12a42a984ac87cf1af4a5e439d8a6228e21c1c2f1243d0e06106830d04e608d47d28045004d0dfe1a381d504a6221418c82d9206d0df65e58bea86e3091c2aa80b886b715f4636431786c20d8c3d542d58aa60ab637684e080330e142a28587021649dc00c844f0922123c07280a5010e18fc20842a9a3c621cc4068500854b0d042c892a485430b8c17282df142d01f61938f9d2719007e00f807c852b15dc7d942838e4609ec36386df1cdd0a061a382f524e9097619394c70aee0d3c387871523961cea123c475047f1a0c80c422f8aea31b2114c341292d088626c84d51c4107e60ee8b4683a7009c08d80a3289d07467108e2709aa38920e6c24500b20732008c0110e11021e0088086839f004431641b780220dc20dac0110d5106b600885268357004433341a5802218820bbc0110c2905d60088602829b00443004149802213fa096c01108ad04a6008844c821f00440874111802210b207dc01108290396008839c81c300441be40cd80220d6a064c0110bc503160088316817b00441404053802208fa013c011004d008e86b87328033222c2b493e68023115405e85d70bc20064411801105e21bec000801105e20b6437785dd1225006605e80190222086406640198bc2175c0d686fb00a60004468832b0032250c47b88850222097447740198bae178437d800100a6173c36e81ad0032008c0d580c511be3b0406481110e92053449180cb8b0a499a064ce5b0566386a062c1ad0032008c0e781430606513205ec0cb0432044203ecd9f1b31007e6cd8d9f185900462e780110032178400f86db0cd101862bb84d280bb1bbc000405b84d21da202ac52d0b45014e2eb85e10df6223400040518dda000201bd1cb241100d67ba8f6d033a486c39d4033891a14d428340318b260a82017c1bf263100ae0ad81571aa1004e29d909c8003004c75780351d0600041e98d5b07963a6c1dc8e8d0d423aec1d9807d00d20f3c753835d0056392c01f802f0f321e6c4288ec30d3a3ad432381eb21d645bc72e8e0d1c3a0694123805d006e0384342874d01763dc2017c0131d5e) (ReplayFast.packedGroup 6 0x3e420b842f0af615e4156800306be0d84220844913762ff422288fb100a02fc34187f508cd1126001842f0af60ab49e48f6317fa239c12f890c8883272c9e489a8882f10bc2bd8579055a00c428785130b72268c934898c81f30ab416a8003085e03e41ae8585206603c420b85790af626cc4f092690e7e270c2dc84e10d7a143c3fb880707d9105e07c82d5062e1fdc27089c2855b0ab420b842f093203e4018845713350ab621784170af60ab220bc0030e8a03e4018841685ab000c21780f9006211042bd82d50e8a105e20b89e085ab10bc220857b00620b544d1847313950b56001873f0d7a0cd423484410ae216e4287842f0af203e41ae835f206603c41f68805101e1cd416a89b2888311040018745085e126407c80310892266c4f084578a52115a224c42f055b1454156444188d216142dc850f0863000c217835d06c640cc07884a508062012217c0f900620d74001842f1336273c98988231156128449a82eb0862278436391c91e16254a218d19b0e8a494c76a90dd1e2910be0018031085e173c4cb442f80624c4c2e7935f1135105e2e789a288070d8c1b087be81f3000c217853d0a6a143c1ae85e10946110421889af113e03e43f18807082e100c4dd44318882128c001842f0a7a14d4287835d06c2112445380f90fc61fac8cd809f086210cc2be865524a62762224c003085e143c1ae83630af2112440591bf09491126251800306ba0d84224444189461784001842f0a6a143c018835d06c226344cb85790882268c20b880b089311248cd44418af2000c217850f06ba0d8c1b092530e7e195435e8440894700c42f085e3094626322f1c5e108ee11cc4d445e18b02000c2ebc5930e8e12042db441786ba0d8c20b44f5893a264a001c0030062259427a847312e113d6001810f12e112761b1835f06c21272235c45d033d10be27a8593000610bc2ee896a885f13d4001859307ea261c018896506c60d842be87bf0fd210bc2358970885f15f4001835d06c210bc218865d013e3fb446444f58b261d1c92c44a388de264a22ac6e70065113621887ef06c61f9a224c7ef013e10c21efc5830e8a16d2002c7f107d9000e226800508aa112400180310b9e0f7c24089af13664dc494692550c1220da1efc585000a499c1ef444d800a11542248003089a227c4538481213e173c455444d88aa0014224800309ea001401884a30a6a1132251c3f3000626cc7b1826311b9115625184548b871b241f644a39ec6161400280310902170c3a088e7064a173c4f0909f24ce276425188b505da178407885d68bc33d8c4738325263624fc07b85d780f61c822e1c4810b0a00142db85931a1a175a22ac585000a000c018835d06be26ec2e787410e3a3f24935923913661afc8d285930ade3c0c27483f4889314a422a43df8b86270a002c031000626341ef85dd0a1e3d8c4668325012216041ae835f0896266c29e85351136265c00282ed1f9249ac1a780f10f8e201c1f686bd118610fc22491811ce90f7e018859313360fcc66683de8bbb160424085b28067164c01945c18f0217022e1c473021d136e048856e889b053c226447d87520eac2e3800b07250fe61c9840a87bb01cc7fc400387ba11f400183f8889b14cc22643dd88d211f41ee874123d2043c46a80a10cde0d7491c865508661fa43f98f750f9a4c8ca02892888fb0f742e185dd08d217842be836306be0d843d587f708fa136c45145dd8006427c01885dd0afa17ac4cd89c30942178a2f5c49f0895170e2e183dc8bc711ac74845c3a4aa3fac04f85c30bba1786234850a8bbb00c44d1909f0baf27842e7c51d0895170e2be803106ba0d8c1b087bd0fce21cc3f792370862233423588d48b834c8c451450b821e272a250c51d0a6622aa1fac58307e911361ae835f00f6354473c85bf1d110f761ee844d0062265c00184210a3a273c2c984770b0a16d43a084a113b1128e294852b113511361b083630af21efc3e280310a5214aca0283df913649bc48d43dd87ba00c44cb8477021e26fa1eec579006211541ef83dd13450f7e22684550af20d741b1835f06c20f743df87ab116a1f84402887b0946129439d83df01b1113622a8579000649bc1ee893f0dbe10b63648ea487eb1d042da43dd86ba0d8c1b08741250a1af41fa40f986ba0d7c03d83dc800f064c0ca918b097100164d18455132d000e287842100620d741b185c306be0d84216850b0b9e1efc18b80d90f8a1fa4402887b0f021cf439d819f0b82129407880030a7a3b2404f9191086239d442b88791ca1000e2878007000a000c22684d1280a1bbc07c8771026517062e088a68a1700c4216850f06ba0d8c1af83610a16173c3df831701b21f143f0880510f6221c39d892f1236128c25283df8e0a05441ef45cf884200c41ae85790afa27643a09239071e3a12285c031085a10841ae836306c2142c3e28f750f7e40b42bc857d129a2764176874124720e3c1788ee48a1710b428585790afa276417691e9069e0c9446c450b885a0d8c1b087bf062e21a443d873b0a160bb4229834f13b20c948f488d88a170d841b187bf100a1614287835d0eb510b628780310a8614d4226842d1336142c235810f816e043a2e0c50f0a8614f422589ce8b7f01041494441885e110425145bd81ee1c822acc7c52809153e07880f72636)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x267a1f9c081000603640a689e707e610c618388ae871b03640018365936e036400185128103000c06c814d13ce00c44e9852b0a2a22bc4ee926b24da020407880fd127211c4364844906c5020606c80030062274c294899f0a2a277429588af029a279c2878fc924d649b407880fd12721b241b184491ec611b404088e107460624194850905b21b9c39d887b0f5e0d9414386f504d225621b2c00301b2274c49c86c9006214a44cf83410b22143c1ae835f06ca103477f846b0dc10d8e1ae8363080612aa0a6c0030e461d241b08333021f000c06c8031115e14ac4e9858b06be208c0ca819312720534087844d0806481a087c00301b200c4457852b13a6043c4e3436181b2000c018850f06c60d8498989d30a2a2774272886b01e221ec81991b90e7615742ad920d12b105360c68011029a01bc0318e1502b23532087c35d06be02dc0878dbf1b8211a41c285bf29090c5e19194de81b300c423384310062119c2228031071a119c24e80d90ae611242cc831706ba0d7c9358fc901fa11b41d18e7508863a1a18bc52d132d036606c83170f02209c99185a108f6264a06cc031071a119c24e850f094a036418b811d10f6488c28444a5a4d603f49568fc906ba0e8c013846d012603e418b8dbf104e02dc63689a8893b27642b989cb08ea1272251c44301f111c609d847081030204238cfc908db0294054802688d717f42fd88c288cf162c1c6803108ce11ac2968531134622d4085936b137615d4989898706c60d844118feb127e425c1749271069d11ae1838031071a119c018852d0a62226c1b1836101f6227c2ba87bf104a346c451446788ce14c428c83071155119e28c89e0886314c4218445781aa067a225c04720e9111628c844a871b00c41c685190889006623f8018889714944e744458aee0d8c1b087bf104a01844e1438d871a15dc1b18361088a3d7c9b883210d7a1ca43df8868888b00c4292844480fb0b6c03e44458aee0d8c1b0844512ee49c412e444586c60d8406c87bf0f560474434887b1f8e1cec8dc892f0dce00844a6438d806214c41c644318a4a229a1c6c57706c60d843d585c0806300c4218838c8883162c2468466882f345c2cf438d8896105c4f08031071a273c9e284ee871b11044d993c90ce625f41c689350646128c33544418992115a20bc031088211149e48417253226a2222c44500611106220803108d6261c45a846d082e26ea236c46d13b211c408b893f0646221c17387c50f963e8c7ba880d0b46067c22e89ca88e3163c1ae835f26d6268c4e584710b4620ac3f2945c88db163c2a784ee88d71104018926b01e211b423584a509de142c23a847b01f6264a252c35d06be129425085a3105620c43f287cd280a223ca2e80fb123512962d180f1104e201c25288a710621f34443892f104a3db439e867f0fea16441af8361137e13d423191d7015e240c339841b10ca06aa252c35d06c615cc25244f590621f3441287f51eda0d7c1b088a7137e221c23191d7125e02bc481911b02ed11ae078836306c211ac27a85751b6913d644f84ef0b4626bc41884a10f9a221c490446b81e2105c44f84ef135e128449082e70646221c7d187c51eea11ac4d444178aea105a236c03109ea25ac22b846d12e1115e2ba845689eb49ac078834100620d749b782d509de25da251c475138511060188441089600c427a85c3094600c22e1d313021649ac00185392755142e23a89be89df0d741b184ee89eb0d741b189e124d60c1c07889cf09df15cc63894e2899311b44e14031889600c21fbc75d10fe475a018c00313ba00c41fb84c9115e0bb417282eb130213bc4ac44c98b2200c400184c91f1224e2264c00305d250bc4c043f78006279c00189dd006213241fb88af05ca256417584efa2da24e21fbc00326260fda264c0031302000c4e3800306c622a448384c9136e231c3c493228993000c0dc826311c100c60018031130213244f384b70f8a3dd421744c9800600c44c084ef09ea1f243bc87c51eea067c05784c906ba49ac16ac4bf05a9132600184c911864a149b880f10d3a22bc0b584cd80f25212250c48d0b16128436b838d022e4cbc86e84cc89eb000c1a79405064a24e4a5488e089df000c018898113a613bc4f381dd24d624e407884f489df0d8c1b084b710d61f1a018c003066600c445793130a16279c2c8926b1f9213bc1808e6689df1c741ae835f02fa398c73084e909de10f4360450b80060fde1fb89d28063000c285803113a5142e839800301e200c44e981171272537428589588a27271c237810e8a17000c4e380031152142a018c00306ba144c0ee80311271144e00188051eea40b44ac933b0a1749cc48344f586ba0012270c1dd1271001619186c9000a0d3a264c4050b224f3446144a3a53226fa250c591091a1b5c08b84678a6e132222bc36306c236d2226c0030aee15f44db4449800611244e98579136d11262b98575135d11164e584750a1511062b9841688630d841b18577228910be99189c6882f0d8c1b0914485ab130c73c42ad819a439207cc3410b221b04202804b22760e5c30288c2806303dc2e140038006105c2c0903301e20ab407c82d5085e00c41ae836308062014252851309e9105e15680f9085e00c420b898d0a2616142184417855a0b54001835d06c2466c04f844c855b) (ReplayFast.packedGroup 6 0x144e7b183f717cd12ae010836106623eb41b080211ec618521b0c4ab047a0d843358bbf12f6144c554466b84c62b44563857729c119a63f5932a86c312ac0dc8361064e19a45f381dd16c22fbc05b93230f0a3dd43ae87c508ca19fca078b9505b60d3a334c361095606e42bb84c9086d17ae2f58f7086c312ac0dc8bbf06c22eaa333ca7904c22aa2255c021094a12ac1938261163e29e47f5844d163115667ba85588cc709a415b442d8a4a10b2330c0b7158d196e2bd857d17c1196636386c516b5192e19e944a8c7b192c55f84790c79192e196864b0cba097c58c91e515d9192e5f08467170918f656689c1153517b62f685fa8c73345c269436186c22aa43e18bb286c311e42bb85a1104a209c7b68f791f8e2cf419e91b906c118d62bb85a11fae48da203c0c7080d18963128a79065a11349898b188c4b0ccc8a891470aee1894316d3091f8d18969c38b2e8c431bbc54d461f865a113230ad22f0dfa00042f2933b1eea1e1c4128881045e46e45c245e58dde17922f5c6ef170913d63af933a893f04240c240d3820e029c3d24089816a100a010c08914ce00845e0826304c22b4c5909411093d0086044802106be13d2044c0d30112098c4fd8261141e50441b18a2e81a7034c2f5808904c60c9c30a861f0f8a3dd42f046199eea186230fc88704c60e34545461984c6178230bc6470c361ab432c868510a217f230ac37b1535183638f8ed28b9f06ec7b340d3811217ac10680d31eea173c301c347280d17ae2f580888007000c3a7400980060022300c0030ea917f600188008bf7000c40b45f9800643522e2c0030b8917d600188028bdb000c3a945eb84c20c9c589932305da4b522f1c6ef171902260108089147a0d7c0448a0f14b60fdc5298f6304be27ea2f0d323158d173e81685c3a6462e3200fc01f1b3517069918bb28b3b2e8424192b881130084044835f018e1d1c203cdd1056302d405b8b1281bf067c15880de811300842ce84ab176617045d993230f0e22043c08f7903722aa419684810e7a1cec33f86ef239e2dbc5dc8541070a0d1c322928903aa094c88a8411080e407c10983a50112009a2e0d3230f0a1db43c08f79016e06e4554832d174201ec23980df044e027c39587270af62ee499786c7167916fe8e78bb88b3b12ac5d5857d176602dc3e193231ee22aa43c0833d1ef21bbc7e38b3d06c30d845b741e58c7e079431c44ab89562bea2cad19120423b222a7c26315a11386055928287ef0fdca1444c988ea11e45ed437197e20d7623a837086b70d745cb402180420d6c5328bbf03ba2d8444387c51eea4c8c5f7435b899215dca708a5b09920d6c2a784e10f69153e2bb8437886e1682270c82508af3dd422b435b804213842648a3d047a153c554820d0b2a20941ad8f63175515262a487288b2b3dd4a03902d068e2dba2a7c97b0a27142c23a8bb289cb000c1968825104e3db47bc84e50e79142e001832d0aee168480c8825104e3dd47b68f792646139639d94bd0e561ab430d85ef0cae20d2264c02109c22f0453384e515a6142c190832309922d8c4128f7506c240b45cb450b86f650445cb44e584c62f02270c4e10aee139457d933b1eea20940308bb289cb53841308b1289c32f041308b2089930c8c5b18f6310462fa45fa946308f21672255c8a9176512961319474804300842528a6525a649cc5ca44a589ca2c7a010c021068a12945338333095627ec1068f63280e294c412835a89570cb4255844d1eea3db4a038a611126084c2c581d7019a064a252c345094a083427088b70f6900860108a670992283a277c0b509dd008601084f5964222a45f844ef8a624a42272c8a917dd13860dc8345041a2fa4a038825045d008601084e11eea20943da44e1a67640b457640218aee1ed441288271eea3db47bc933b033a1cec7e3811d0dce008457144c9a60e12ae412806114b51296939849d093e4b4c001832d0aee2544298929129864bdc94c895f0c361ba432b865b21aa213c89e449fa5a62e5a24ed2d315350e060a4838088cf471c8e7445d8f021e0c3b487b728650ae615c902c889f0bb40d8444da39e3f5ca724437886e0972224c5a1088b20c43e6940488631f144128869069e1a9438a88ba885f1f1422e934c8807031c6e843f38dde16521d0c2e911090e3613682f1206d0d9609691b086c70c9c4954361841a0d1c9c8435f8e8e2ff2082c10527cd0d7637e805c84fb0d0c0a6c2ef0f39043e17793f481b319347ec4081818a4f52018c7070e51000e06c80030062043c457808113ce0d844c08327089e10ba040c00301b2043c4578081006248e40a6899f0a3a14a44ee89d3251a042c13e414d8102000c06c92850d7a48e41a08591021e22bc018835d06be05344c093131f12274c7e4926b0612145499980f101fa25649df89dd06c61bbc2248f01074611b20a6c00301b205342708081280a1f142018d0d0891053606c80030862043e04080d9000600c4287852b0a4214cc4e989dd133e043c4c082ed029a279c94292390cde1b3449c8323280a21dc3e2811d1eda1cec3738509074204420a6c0d90006043c4c080310a56274c299899f01020d7424f844d070a3a12087c00301b2053c199814d021e279a0a6c00301b24f241b2408181b2000c018814d13ce02041f989dd071a0c1c457853301f6)) (q (ReplayFast.packedGroup 6 0x4cea3a5ca0d14021d2c509474d8aee15d4587420f841e027239bc3db079e359a36cc47508f62e722c6c0c71b86140e05b873687171b641c541ab891a140c03990b882eb16340d540d981b205d239bc0b515ed08de8c182368e6301047db472b86060504733472580d63fc238ac33d03251c2605a80b716211bae32782a18136107a0a0c14105421baa0a0c2a10e1104fe0a0813f004d1c4e1818e728e1f02dc58b470985da0ba450a46eb944a0bac59246dba1222d043628b3a8d83209497588308d4b1a9494646a98aba4572220d2a921121102352d21126e10e5e2e38627072e1032350c26d05ad1a2e0dc80c68ceb1bdc37a906687170e2ca68466f88f611d423c8bc48cc30834330434d869a2ec2335c01d092a46a2330c33d272d196e37393de8c4346e45b5459d827a22422ccc13b0b390e761a38b688267028c09943618cea3e921a6d1e3176d06c62cb93891ec60d841ce81b110460d34a7088231ec6198441288291eea1de499d819f073e531c94e859905da03440b580f124d62c5c7c78b908b33282c7c78a2a873f14c42928a58836306c42b88f610146027c19e81930aea3d8c1a680cd073e4a6452792d304c22e04a088b06873f15d42aa8599073e14c4527439f8a1e013c26880b726463dc406f87fb0f0a1b9c30d875d08c60e641e2839f0a121f7c038806b0f421c946dd434d8aea15cc528823117b106c6a708f630b2e0d3432d82ed0a6206c4310929106460c0c05a941115bd196e50e8445149d0d36a708f630cc2209441388311eea3db47bc87cd26761ceca0284530dde2b7c5ac8b2b041a0d1ca10827306990e761b08f63073a15d451b85c38a624a645d3439da9c20e7494e929116d602d4a088af686c33d8c19e85971ebe170c9368f890e9215742ad836128c653842cb8661104a209c4188f6d26223de43e6873b0a7e114c2428bd108f63a721b0c64b22b6479c051802702763d8c19e8f5f06c1170e19e8f5f1ec6196c2e185730aea2d34a0287c51eea4c8c5ec45c38c96170c93580fd1f92028c01394e1067a3d7c7b185970cc220947ba819f0cd602bc29f817b0ccd19ae2cb845900de0e8c0348667890a5212330c22f0b3e14945ec45c3867a3d7c7b185970e921b7c76094e10b2e170c74e84850a7e1684412866108b1170e23c8bdf0b862d2a330c5970b423a7441284851eda0fa47d0873a8cb7192c19e8f5f1ec6196c9358fc901fa028c013813b06c35274a7085e517624064292867f25ee4a4494e86e7015e02d45b5836115ed196e7b1833d1ebe5274a7085970e922edc2e18b388cb30e64284462580d25032310c33d0b16064c7398e670e9212fc2f54445888a31b230cc47508f2293a2f5c6751185091e52782471411179623a8479174d178629f92fe8b871c8c13d86c72861170609d92028b7f01a4284459d826e009a2acc13701fa06122a7cedb1211021e29f8027010e47da04ec0a3013a157c7b044c9940a0fdc51c4025867a0092252c0b5093b1494948440780420ac43a19381080d124600b800b02350e868dc8a2e86e3084c06642b180420ac420a802105621d048f485830e3a0d0491c92850cda0dc41d0926f060e3f249a486e1012a008c25283470c490e861d082630bc2156454543a1894a098c4fd838d09390dc601082b10e8248e432a91e917562aa40508bb3082611bc05b932301be1e043c280790fd61d74219846306da0e641dd859c86c3077c7d542b185622efc2a781dd16c2501413087c5163e3db439d86ef28222e52002c2e70a5603dc00242b185620d841b883a104c62b1c33092991ee214b431092a315690e861b082b104c6517c94c8ac686e30ac425243058a4a2b32158cf6306c20ac4182857504c62afa182c4c90b42186441242b186c20ac40108675067e230c1828fa509920e842ba837117b61a1c05b940f0bd50e8610685a12032209433f8f751eda46c48dc83470b850dc62ba8491295203145a781d906460e82182c33f04c22c2c117882510623db43e6873b280a179457182f306090ac6158836109920dc441288311eda1f3439d86e7094a098c4fd8621110e0d1c4628a8a892315cc2ba8be08563008433a8361118613241b8882510623db43e6873b0e7a19fc9358fc90dde501480882b1116208348d894b3068e2cba158c0c705621244255c5311b8912461308a0e86e308bc2d1853114a50d861b8836117664a64a3b852d00322e821b8ca3d0a624a645d94361975608bc4128f750b8104ce0538026801304cc3bb8008820b1244082402180420d84255837115a6097c92b8b2086e312ac1b0802106623eb418083711da22fe21b8c371164112ae1b08bc104c609845698b2128220d6a1b0c02106c212ac2df863d86023b422dfd26f094a18940ea85bf064e098c1d08a8a8b7f075417c8aa9065a40dc01a830d10d23d7c2df46258dfa000431082630c2b1bbc5b74513868e4912252c4a50ccd12ae1b085130956149e1a285268a2712ac1b0820d004249bc7b18feb1fda196432d8513064e4e3443488750f9a3b14a6f94050cfe0dfc597451386c200849378b3d1f8e21a47b691b90e7a2dbc33f8347236112ae1b0802124de3fac06486590dbe01fc6ac80d1018e37321b0c02106c212ac92b851315a2097c58f4513a62648bc312863c895712ac5f7802106c20cc42898fad163d) (ReplayFast.packedGroup 6 0x6c45354057817600a411f81b100ae100c5394057847e00a405d84a10362015c1d980f5864a29d202bd2f50b42209c20987ab0d5e20947ba819d023e51a402b88070fd6406430d853107660c9453b88b906e902ee014823f141222242ba84490b4251a480c92f514022094413861b0dd212847ba87eb100e28340ce852500ae282c209837509121eaa014c23f15ea00a457f8635036229ba014c23f140a2bd42ba85a1104a3dd40ce811f024620a43bc882725ea406430d946911e2134429886e90bda2b641758af7100e1fac2ba841301761a041ba87ab09161dac30085f501ea0de40b58029103517b611f8af50aea4bd43748a050a62168441387eb100e20947ba819d023e048c80c861b28d223c42508af915ee0dd62ba80bb0d020dd490c881b0caa027c46184050d7a03c4256423f847e14c49838d1086eb0ddc1ba85ec8bd30694062868f118517164548a4e847f098411f45bf8ef62e422ddd4730b4220947ba85bb104e3de4263902d16e648dc54845bb946e40b45b4455b9ef222fa263ca37148218d44f8444b8aea15cc5284403864a0ece29882ed27b908fe51c8a05146e15d411f43818d8e1b1450f436584be27c21a9c6ef14490d468dc89ee856729bc0508af4855f2a5c37792f483930724024804508090aae0fa860e836f08340db4249a00a4c3c11a40078362001c8fd8248851b4c0410681e903ae401c98c813328120522124c2490cee031c0d88331000e0d642dd823503ea502a124c28d000e3af40d8835906960864201824901a235740fd81ef1d62397c309879721990a6e2638508851b06c400391b7000e06c41989229036219c433f8351051a14c480b85a2851b1d5480c4279a37228aa13ac0d107a60eec6f6424f8686183211ccdf701ba035469941b783be08e418f40078362001c8f881b70362001c33b8fcd041a0cc411a834523621a5c13a824f068a4e8213ac61d03d652120dbc1b1000e47ac0db426583c216fa0dbc1b1000e0d1410683311f5e0d440db828d267a071c1b29006836f3ebc1a2820d047a0cc41a5821904ea512480f85f7063e03b413c8001053607a42ed868f0d2e06dc70b8e53009e099415990128537083480393190d1e46c213ac20d06623f9430e868f03d208d2125c5db2362507a076c06b01d908e613a81e1070108ae0ab8e2c83cf156c86141cd81a237ca0d1c5cb1f75048694e8ae8813b37740688d5e800f06c4198800706a60c5404e83b3018e490432281a308d21a7434b847f0472173c11a809f024201e4045808308020fac0f5824b045606f683e8132824306c41988353040a3f7c090853f0eb620e2090c1b106620d4c7ef84690686165c0de85370242112c41c41bda8c646342d0840d104a143c7ba933b0e95068e0d8833106a6031c1a1831506260864a42808b010606f40dd8f67053619dc7f88351034506f60d88331018e5214045924104323d8c1a980c7290a01e481a809f06860d446e181a3276641f4a31822b203209243a5409d813a06c4003833106a60c5406382190b2e17a40de85c5034506f67b1866e83470d0c1a58e651b86385c0de8e531fbe431c0f381a31d2e000412482af15d106f612282ab0f2e073204ec1b1000e0cc41a983150686031c2f481bd207e02742cc45e98362001c1988353062a031c2cb94850b8b1a749938484837b06f49d145bf8dee0b4a263c4930df508b624683fb045a02321fdc041007a131a116c06500d247e2090c40d090900b63498204800f165c01683fb0a6e001c7b18484800f00b41fd80c7036214dc17d8301043252140f781f5000e156c7b19035290a00ec046801700d219bc81981210459001e0d894850a6e0c040f7809106620d2c10c8f63206a521401d808d00d219bc2c580071d0e394ca698e9687f700b428781b105f60bd418085970aa20fec234874308fe518c3a7874a89fb37340688d5887f700b40d880c70602165c2a882f5043252140f781f507de0fec1168f6306a311e423a8a4f25a62e02116cdc31ca6390c74388331ced08ae1cf81d3816e037a0d1c475129100b60d8835105f60bd4198834b04323d8c0e983b30c8a08b42c5907d0326065409980c7009e0e8c041840d290a2fec225869d0d2e39f411581e900e214247c986ab09fa00b406882491aa635646a38d5504ca17a430981a30c8e1ea42e2402d9a5636e46e48db302b200b43c644fd9b9603446ab422b84320804115831f249e000427e870b1cad13f631184fd2576099227ece59122d08b60d886711ec60bec17a830128c608b42348697018e16844128f7509fa3a8c3a582491b8913f6991839e845b06c417d86710dbe074c32283b31ec60bd4063948503de08b423a847917022f7c14a8b4a845b3a647498e531b8617a4a7641d383620cc47b1835105f60c042cb80910e0e162c08a907d032606540e980a3090a06c417d82f5066216fc13c9375063e08ac11680c7083e521427e81ef03f6204c3378e431d2a17cc6e18e871ca63a4c12294ee8e0f06c43388f6305f60bd4180859728c61d7c24287068e971d4c3a547078e0e4bd23afc47908f6290c94e8b748e0f1b7c74887071d3116fe0639485114216fa387c0b50e1d1d6e0c5913b08191d5e0ab8d368297052c69b8d4902c235423aac5770aea295a3a9c5a3104a3dd48168ad715d60aa4578474f8efe))) (q (q (ReplayFast.packedGroup 6 0x28ba00dc5790eb1000e1b5801b0006149c04485c51411022619887472336027c9ff83150686031c0448a0b270e28aa044c41308de4c8c05b8dc30f0a037c241875d049250a42318dbf0776281a001c01b06d60d7c0018a090e8e3f7452783430c3a539a001d19b0b0a0ccc9a4808f21464db48de874700ae3fc4044800306a6097c227400380860ccc91c928520ea4a9c001408993d627dc23780888007027c12f88891416280c05b86ef08de36e46d98dbf0002370c06f812f025600e426786330d3609d4001435384be284a15bc6ed13f50a763768a6680af1d1c8d5401b86d6015c14e801b146e47a4520857d056e0d4c7b88363816e28e215bc20d068e17b49c98a168037006c8f48a5706c65044514401b803615f4a08820d12b60d8c50a8a2b2646173c2ad8780803747a452f846f0826006c05b867f0ff5006e00d94111465006e37782e31ee21cec057887d110609543db87cd0396006c15b429d853a28241308a36853b0a7426443518c46281214ec36b00ae47a41308a130afa256c1b18a0114060cdc0dd826d05e20a7435e938d10d206967ba93231415015e1b58365034a015c4fa41a58c5e27c40d2835088670c3c1099348834b18bc4f880a10e820d0491c86550cca28e4209846f264602dc3c0878501be1fac3ae84350866118c2bc83bb147628d40d28483089118d6a2494d88c5f098c31780b713ed18be0cf8f711eea1bbc3e2862f13dd17d62fa83a88c5718ac12a436586ca516c502436584c20d921b5c36b0d0218d49c08a6914aa15f40ee8a21041a0d142f6463594aa18d450846818d020774510468194aa1a044fe8a690d8e1cb443887ef26562972340c36b270227f412f8a1086d728fc52a81dd14421a041b58a688d031a040ee8a21147e1aaca218a308d570774510832305d21a9c1a393ed041a46c419f46a78cfe3e8a340ca3f04c22842337d3290e7518d61fb8a5c8c5f50141c689ec8c4722a451c461d8dde28a2301c5050a12124c7da93ce8c033c1c79b83d11afd17d638085c28bd352d463c88bc8b8718bc7fa8254898f28ac1718a3880b70cac02d44a1a95e428c0a242478dda091a229c6f1204910c601483a5a6be101a1bec029080d0abe10985be84d707541a0919f04aa122c10a85e884bb09ac2fa41b18052101c2ba851a82471bf4028405784c628da014c2af036200a451b800704c627d2018c327298e097421887c71eda3de4018873a805314c402b82af08a600a4176800702460c941be8a950942131c94e4123869e0ecc3e28f6d237211d45c040578362114c1578056805300a41a385970362114c9c48007055e015c2c883411f924d24a5782130c1a16fca1082a50d121a1c088812286fb0c941918a8480af001c2cb83a50e9214c4a6383b300ae3aa41be853728c5131e2b98abc88a706c415785c283630abc22981b1098d114e014938100520abc00384c7047a114a272c82f104d114e23a8452898f131c5fe8028898f1d0c15784c70eaa538452744c7855e001c3a18029047a114c63094cc88a72f7c4d38abb0aee13943da435194721f0c52042ef8dd6180420f42af855e0bbc2298007005211e42ba85a120324bd4a34867f015e0a944128f75033a04747b686e706a2098c1a942a5868e0a921a8d3a506a1114e003857508f2168497a84c7104e20c47bc87cd08a617ce13189fe85df0abc014938105dd16ee23c863485df001c014857505de11e431a94e114bd0bbe2ba89ff08f208bc97a8825104e1bbc7bc89ef1f8e207417789ec89171a249eb42af8be611e42458575055e16ea2dfc34720c10abe00388251eea40b401485bf104a3dd4991800716d6098c15745bf9f920d042c89349012a180a2ddc48b104a3dd481688310f9a3db40038029033a067c39e873b023a02bc33f86e726464e942df85ba891700a49c08029104a3dd44138f79000e4c8c93985310915112634484488c03085412945f783aa43b48cf41b780be06da1c1c71d06820d1c136831f0426412c0f081df01c205dc1c145f38aea251a2f6d407240d13be8d68fc6889f1f0c5054247989e1ce20a6c12505ca1c32044cdfd13ed00a60a68029141214c494c8b06805300a40a682470aee0d745ef87430111091e0a684ef048d053623c814c866b14c429289f8829b113c00383350aea00a42d08825104e3de40a685ed0c6a14c450945ed866a001c22780290aea168441288271ef205347b691b9204e3c2c578414d9eda46e453e8a6d24ca0d0c0a68a6a8a2f4a7454f449f90462832245c575093e48dc245449fa53a2e42245d29d152d11c6298852d140d112631f86a6866b11e401483350aea001c22492390caa168441288271eea3db43f5844f237211c4050925124522ba2238c67d033d113e2ba84f488931d0c01444378a6214b42928a468807149450643a5864a0c9c56141e5874a07920dec33d03790de617e849e804b0bfc01243758a22538a09bc13708e10d8628b886e867f0cfc1b0423f800e101a07ac33f1cd902ee07a80578a62113a014c0bb000e015c0148263157500a623a8028836311d45274123818a230a05dc4790051015e2f28029847e00a402b874d0176168441887cd036209742018a7c817710dc5094057805208fc05d80570aea526c250853111322b7202bc0bb005208fc2d088310f9a221c02b83b3064a) (ReplayFast.packedGroup 6 0x9ec2fe8597021e4e247c780e10cfa08fa087c0e1047e09ec2fe810f0cf9038e21880e1066e09ec2fe820d0cee08fc73e85bf0cf9038641180e1086209ec2fe823d00520a44071844b023e0e0c0bad4c325ee4a44909928e823f00a422685750b3e4bdc41286ed1eda0e82070c823023e05dc070842f0bcd038621b847f04f617f419d936f0ce605d4367812d08364eec0704177904605da071c42f0b3e209c7bc94c325ee4a3c948861b053a0adc196895f0e52316c32b85ef0d5a17ec2fc884f0d0a117c8a280e309ba473c3b74177823e0a3c217827b0bfa167c4128f751eda06740cf873b023a02bc373914f223605dc350842f253a0a5a217c5770ae6298a14bca33145a187c4f7428f84f617f419d936f02ea1b3c096842f229e0a3c14b84070b1e48b433e442f86764dbc13d85fd0d9e05d4096841b01c2047c8a782970d860cec9b786bd085e09ec2fe86cf02ea04b420d80e10da215cc2ea8a2c8da34a44057848a8d870d1c1c186d0885f4f241d9d2991471047e29892d326be09ec2fe811f1046453c07886c30ae60e3417692d315320c941a78fa3076610bc5c546c385da167c94888290ef203440b5411f823e09ec2fe83391046453c361857329222db45dc871d26de05d41c1834704da1b3c14b86d10c211b0e8a78103252a09ec2fe928f25224bdc08e80af0dce446c013825d0d430d1c0ef86a084bb53845b5411f8a6245b439a827b0bfa15dc94e8345023e538454b411f8aee167c4128f6d0e761ba44138f79253a0cb4a5e895f0d86195c7b68f75280e067439e873b0412047c30d8c5b04ba1eea39ad16d279214c49699299172111362188029089a161a02ec67d0dfa017451746d18dee403a0bac5c70b9205d2358c67d0041163e2c79093035917a6a5a85e918f2210c63946af87823c92345c1530ead19f62688122842b085412b465f8d122192323c2f127310a6e14d85048be317c4323884d0cbd046624681188cf311d452f46659c0a350a2fec0e50242145e3769384894b15cc204444da14228a2090c407089a0482229c4530a2d113627080e482430484072844d22a23e249898571115212945ec44f58a5a2aca1f3c52d1489048622680e5024200a49e4933b1eea20941f3857709c609044548bd1022e4fa21f3d33b1eea20943c08f7900524f2400384f52972134c23d850f022e12349f490f517a20f9c558412181ca00a49e481210bf9184e05a8dd08bfb52e42f3d4e1073d113622682b08b0f10c452944e18aea174a226c4e1089a161c97d80288b0f1134072949d0b0e174e23c84f48b0f52742528ba88a9711ec3a7452f91522fb2271c8a914bd04864548120889b1134270c26101c9127e2968ab088a71494567444d81ca114c411844d29221292229c52f089a15cc252444d91522ec2211c52d1749100e5db8bb10c3e2a92090c5770ae62fb2072c03101ca29ac11f80311ec6091456e40e58062098c56c80e526262b842b9812084fb538457b403184fa15dc0188409047d00c6072827d00624c4c2018a770a4a4a6453a4403865a11342dd915116110df628c8020806309f42bb803101ca09f497d81090e46174c57c9373047e1abc57a427d81ca09f4936852525f62c7213ec27d08050a66098845284fb49b4072421da79210c2090d4e115bd03960728a010a62039494c8ade81cb0394090843106fa06961228a0882434f240908a130b2e06944f58007263a1a2c9b9867909c2152c506835305321b146fd41a5a792284c196844d141a045c10e85770b3e0694412412188461ed4412827d084614c42bb94e10241108e29893c908074a6458b438b8aee15cc58e42458aea102210ec6650cf10396072823f048a08742188a13141211e4211849e848b039411f94a9043a0896a4d8408843b3d8c072c403043a143c238873708fe0ac41228587070a12349ea929707161b4407284e2843b208c10e82250b4620947ba85d3033e098c33e45d395f22bfca2c844c843b0874201c5d30862516a10ec52f043a09162988402843b1c8c19d87350ce614bc10e8225844a098c122422588ea2bda10ec4210b2e168c41288271eda1ce42a88e911d421a5c34f80c71d463a7c6e286470c26179c33e865f0e76089410e884b18b61eec35885fc8e7311fc32293d10d451cde26886788ba728140d88af484e3174c138470d84be2a02383c47b08ea2d0a30ac6ed0c291bc612f8aa48daf3d8c4f846af88f2108a355d1bb14491a06904823e848f146412346798a6214645074665a7d211c2263c34b05da131a2eac2e3239114be19d86d726dd102620493c088bb15dc018424588ea29d2120c52f0ba90666092845d0332091412092488b8b188c2e2462f861a449a311c6230e6e1802311c3c907aa0f5c6b5461d9c1238040ac8d368bef35fca4083c31ae11716a608d7c862b2d7477b42cd862a0c6417c82cc8b3b03149b742738b863fe2080c2730202482a2adcf751eda067c0ce80af023a4a249bf836a89931bf49b38000889f1b9c2ce408188363eac0f080811fe905d633c817488930724103436b868e17da0e4c3410b2248f40e44365a3a2408ca2b41a98cda1b82086c2ff1eb903fe07f810d004d069e0d381a90f750d4e05a80b7141509d607882be84931b1c097c32b006d04ae2c187450b6d02263768088811f250490440898dde)) (q (ReplayFast.packedGroup 6 0x1c203851704490df6340800885470a8c00443758ae60dd42438511094d00a6075811a800f00a40038008860b15dc1824377847e00221b9cfd70f690dbe27287b486d3162c9ad42b994be0ae45c8434d8b32498c013433b941e333450242f3960a0b364548bd08587171c2e482c285233d8c004428d8af60e0a040c56501010436084810c843b053c10e427d8052161a132c50f0c4506c630c8002834f1d54001418781ca2b92071c14f01c504d613d85fc824309ec090410f884206c2079c14f086103662c5844081670cf414640818abe0362030c633072d008e38f802280ab151426593e7091e1b72018c2df04d2509c991400980aa4c4c004806101020bcc5678031151218e456240818012018402a874327922af42ba85d317fa29da030c00900aa15cc040852500c253944138f7923c648bc229406180aa00c4917929d14fd00260188055001202040309257245e02cc2bb8fc7052a21a49838aea81670ca458e9261172501865af857729c22d52004c0550062002404086df0166018429f842c80c30ccc2b9852529720182059c081094a0082058d4e116b100262b98055066600240408525297253944138f7927863eb45824081a85e0152004c055066615cc018852308f6002436f854b0b36209c3d78f792786020419486c91d32248c91781b324863eb45784081a45e0da4599400980aa11ec2b985230b36209c40388251eea152c93580f1029e020419486c91f2a03cc1f6837306d2067c0ce81a70011020619980619f5a039202ac08100c2015455185750741018604080610162043c2ba80a108f2174c2d08825104e3dd47b687eb0a3214b4158928d06da206c57b80b31739043e05880610216020402a8031166e146429682b117364dc494683870712043ca398baf24ca21cc2f29470821f1014366907f015a02545d3825f016e2bd47b8812d0dde0e7412b40b180c2020402a8031026a15d405084790b4620944138f751eda1fac2e98265251a0db4847881b021e02c40c38af684cb04d423c82cd0b45061e085840505f2075413590ad03f904d602a806100620204183829080c3020402a949d00c214941324061826a00c40408055293a0d340a784d100c2167c4128f6d1eea174c13e80b3a54602c6991862080c3167c41388251eea01842e98af9253a156c5b6406188f2028440380610d9203cc2ab837706de25840c382a7033a067c004c0b101660022030c5d306fa039419d94c3015e0182079c6c9091203cc91d434d81020154a4e859f059b20947b69209056104d602a8081293a04d2148d473166e105c5d74265a9c22ec209ad4e1174d020609a8575088a15d41318080826b098c02a8031150a50143e28f7526462aea040c03129c22a1a030c67f25110156040813504ca209402a8aad00c22a92132c081026a3dd49918aa4826b02040188055026a099400c86d90b42168c2bb842284cb00c40408055026a52442698402826b108441288271eea3db47bc933b033e4c8c39d873d0162186c09a826505224dc435e84c1176d0a467b68f75033a1cec15884dd0f5615dc5db42659ef20d3459c41358c921a1420c885480ab020409a8265026e53941488bb100322e7436c8054852302dc23a932309a64a647b887850aaa143c373875d05210996158837523ba11d423d8bb100322e7209ac081104a3dd47b6933b033e4c8c39e80af0cfe18849448af6810304d41318437010200641bf85df059902061318135086e1c8c1a086d300324dbc366837f064609943e28f7526463334158849f01010dfe01885df15050996a02826100620394132812d06fd04d61318437026a1f147ba932329ca2b1209ad405006204d221bc82510621f347ba932304c600c4a028a868103042c9f485391eea067c057819d023a4c8c7b682610b4611ec5e88b010e761cf422c892b0dce19fc0408b76885f0c2c9fd43838d96478c82784ac86fb2cd43188b248677127459d4135a9ca2a22080c13502010cde39e867f06fd0c1627285a0859b232c55c4265a9be099215bc2cd0d721be43448252855f29dc1318af8853f4824203429d95f20a6612f8aa6852f1e448f142918cb2118a132c26314fd097617c927c830f0da45b340ff863a194a018c27b01c20a749bb80ff024200c4268837c806309ec07f94b9006103fe07092fb01fd043619c82ff021a017c8a0410d85fe0ce41368497055e4c0c7c3802681ff03fc203810d22b2098ca3b8297071a0a6207fc10d04c603fa087cbb70b762e9a07fc0ff01c245649bb82b681ff03848ac82ff22b6042407f810f0ae652741828bb10a1e4a62087d15904ba03848ac82ff22b6042494e850f28ca0c14322808b01f2061c208811d0705043614e810d021e0994148410f853a043c086c2f3021a167c1c6882708a63de419386c1066d043e8ac829d021e0a7a19bca9f25e22a62148c29d22b20a42182c405026e11b403f8186821b143c0708109021a0cda179c5770ae62b3a14fc0e1292252ec22792f684cb146418240ff81c20cec179871d01fe0a7c367826d27960d1c09e82650c210e86a708aa4870711a4a3e43378a4a13d215bd4e108050a7693680e085332db42b9861525ed0a5e09882990aa64a3a148d29908050a3e023921081ff09b498182af01fd05de03593e2823f522c0f39104821f149455340e181c2) (q (ReplayFast.packedGroup 6 0x49bc1838b3b1ec62cdc1678b38836302ec28b812f030d069600393508273001c5e1926d167d04be00381dc8037001c00d410f975a0fdc5da40bb999a043c097931304f602ec39186df018e04e438486c70e8e37fa09cc12f021e031c8de8ed102f205f428a8bfa825f043c05d872304f604bc0d88139036e069457a41b786561b1c01b857d01f504e62a18585021617742b1909b04060142080d2551ebe042c080846d0272060c033862e836304bc14e8297017504be05d8f631fd604bc5d481a58afa0922097c0bb0af63fac13d87230db604ba087c1a5021d069e0039338834b001c268922f099105d60039366821f001c57e80bb06561b1c01b857b17763fac9bd41058afa00da079c579086902ee666800701760ccc989942f01e62c8c58e87470e1e0c241b28af081e702eca1780f3018e0ccc3a383090e1e0414087832f04d2515c1058aca821f097c54f410586661d1c18491bd262613447b186fd1da205bc0748b8917220b3c5c940f3816a001c9898bf706ca48bc5cc40e982621bcc6db40e58e8a46da05dc0bb1ec6039420a80e915fd039600380bb1ec64df205dc0bb15fe03947f580e984be2ab205dc3071f92027c07491e90e8248e432a80f315ea2be405d8af681e703cc07dc25f154503ce14c8579197e1bc2074c00724d603c400dcbad00362eea072cbaf177a15e465f8bb681c703a41a440e1816a0d9205dc48704fd02c6003937c8073001c5da400984c62a3a003c0070a62001c00480bb01e606e401c80e3253202c2004c0090176001c07981b90072038c11e80e10aee146ca708407150e2494196850b08d21c1c29b83730a91038600385310072001c0719299167208745ac4009800e08c400480bb000e03cc0dc803901c602c61318a86801302ec00380f3037200e407180090aee53845aa861f150d002601c800701c6002410e8b5f0ae602c201cc0e50176001c079803906460b9ca3380af22360d3c3e28f6d10ee047422d834b080e3e8c39d867f0dce03ec07180bb0b2e1d2407040fb86824dbc935841b097e033407d83a708b103ee1a0859c81cb00e400382e706460d3c3e5880d0a02519c1bd80e50072001c17383231f4619fca3380af251202ea072c0b7171503860a78e73274a0c0a01cc0fb0072001c0708531043a053c94c82b90dde2e42070c1b7007303ec00380390a624a645db4039801202ec00380f30372038c0a7810f068219cc9b781c90da61b34096853124d612fc24c82d51c8a3a8401c8ea28013002407088251eda001c0a780f328c2038c0a083030b2e1cac2a8862108fe11d4732400980120386003814f28c214042d1847517610026003814f28c220947ba8009018b4c8c5d84009817615cc0ea8174800f001c00480e1018a288c2bb94e114390316072845d01ca03140048007288628ca072c0c5020a11d40728009052a28aa082c30501cb001c0048a410cf2002400380c501760d1451980e50f8227fa072c007001202ec11f81b90de6069c97a40c5818a039422e8007001217ca072c0e501f70c14932845710d103960038009017649cc52040c581760d1c0038009041a06e40d381b1116e1682003c00901c202ec0d280070cf6031407287c51eea3db49918278818b02ec003867b034a002407080e50f8a03147b6847508f6041414f80fb1489041600480e1034a02ec003867b01ca031423a87cb101a0e7ca718a5881cb098ca0289ec818b0d04003936f03c202ec36986cd025a106c062867300121f143e58f751eda203439d85a30dce143c0828a4909a24c8c072410588a20794082846c83c302ec003867b034a002407081e1044b098c4f641e1800e02ec33d81a50012098c19a8898800f06940048007080e038466684090aea286a0d2c1a5279200240f0822501f628e451a852d2531089600481a5279251841d941e18b2e00240d293c924d6038405d867b13e207241a0936f0ce6101c80885191d42088c72241a5834a4e0405d41a5801228dc23c8575000e101c0d280bb048e19fca0782a5017506de93980ba834b1aac51b9015045d00261488377001206942ba85730aee42840db8b8317124c4c5b494a9199a2ca20dbc0bb282200220d2c40906ed04d610683470c1a04b4090c20d068e18347e081e1036e052411a40e594b603ec1f340bb826a02ec090822501ca06942bb94e106de282a0d2ca1304622c5a090c517024208fc203933b1eea20943c08f79018e002409a80bb115206943da933b1eea209400487811ef222a40d28241016a0bcc29b84aa834b287493284e2826b02ec09a8225034a08fc203800701f64f24238929915ee098c53a41a5848a08749e481a4848b1344072935f06750896072800905464c4c11f8ccd048a2bd209ac3410e4602ec24c933b09c202d43c388810e7a089409a86810392145c203827d01f619cc9b780c71b9236e49358f811b7e00e601c85f0844b4cec3c3888106f902ee05d82af071653841128b1101ca2c5c1548a0a844b0a4411242af817608941ae8291026a0abc2978577073e52e2157c29126763dd441287811ef20d7428084e323c62872112c0070042518c20440bb844a19cc9e488c30d7a0dd41bf80bb0ae60aba05dc00929c2282c05d8af686ff00249e4933b06ba3dd41cf882529c609845d84375847e4dcc07883750a2e03946668af8844b) (ReplayFast.packedGroup 6 0x3bc27f850882170154004840701f20366085937124aa14e4946828f287e060c89180a50b3101560648087009e002420380f902163d7c92a928d070e036402a838906160c3c83f81bf07ca22720dfc53f030604f40d482510396082a07cc08701f206ca0dbc097015906c60038aab27ca2f0a064c009080e06c40db80c9030b162c085848d24aa14e41fd86a50ab2061409d846c8193001c0db81b101f2021c0278009080e1b7c5ae81e11eaa4f64064813d010a06fc0f287171ea507960bd84f31e6a0efc1dc8f431e36087489041bf800e078411893d8836f022c0d8c0f9010e002420381b10a7206ce0038b5d286106c600380f9010e00242038189031604f408593d903c103e63a48087a4d603e40bc8307010e013c0e481b105b2079417c81b281f349ac07c816d01fa013c7e4807f08da08a40df804f060e021c0e481b6846309740d440f9809e1122043cfc924d603f49568307009e07241a085910e3a0024203853f01f24a1491c8fe1230e4ccc05e85e108da009c1148095010e05bc0bc850908220e642348691046503e600484070a7e49ac07e92ad060e013c0e48fc906821c74043817904620e641d1846d004e08a407c8095082211a434b8233846606c617c8201039606c211ac70b000108ce00382d9167e2eb45da80b707ee104c57e8463057609543fc8b7103961edc3778662810f0024203808b1f924ab493580fd010e025c29f83070b221c740c484fb0463103c251840c845f48e494283410b22013c004840721ba4a347f09187017a343428490a31ff1082e0d8820a843b110c8c8420f800e2d1ca218b7c8367001c5dd8ba303662dc2105c0071f35080e2e28265040618041e68f0c84070f64a5541e5800e2cfc3648bba83c3001c36f831483bf3f8437086b3075a14220eec63f07e20ff4284928d099e1bd437041bf800e4f649cc81a8836f001c0d481ff039607540d88b3f17762e8c5b886c9036714a48e441b1800e098c54683f3153906a600393468343001ca1e41239dde03746b1410fa6da08e204ec09d01aa037469640c9800e2e8c1748b46809f006c19e8fad00360024203804f0a7a17040644061867a0c6c099823280b3043c6e680591cb5013e030801b01a60024203925b0b820c4c027834c82433a6406e8d5880c3006c0698009080e0184063820f069a0c4c92d4115827605ec03481930aba37ba030c009080e14fc7b1807f018e199a027c0c7041d01160038b2317d647645f94037a642014a00dc33d0012101c00d853d0b2616140648f5f1ec6192c2da804f02760114106803700de01b403194450a1214142b58493057a3ed414d93bf0b8e189c03092ef0bd21d042e6810f821e3ab201bc0450036002420385930b0a14f42da80c90276499c34b865f006e095403a829a821f396c7408ea525c23ae2082cb9d15e60fdc5cd40458012101c00d833d1ebe16140c985930a7a16d402292670d3e1b7c29e80c702020b640bc80c5818a031c5fd810f0e2204146e3410f818e3734082c70f28d61c22080c6df1071039619186c90d8e2c7496b8bec818b1b7c36d85031b9901168f4801b800e0024203801b008a1d240dc80c526e22d7476040c5867a1b7c08a8369251a1a9405190890c121784a09834c808b001c00d8009080e0cf406285eb11620cfc022860b014604d49ec83070dc21ad41a681d7000e23945ab93e116610316003801b0cf62cfc5d68bb5082611bc05b85eb11621af43fd81b30cfe503c9ec8b7104d21bbc39d887b0f5e49ac07882888037031400c8f77003503160038f63021e2bf205dc57d1275008e00393b88037501413081868033001c991933b16290026003800924de0772004c0bb24ae008c00c801b020a04047b1800909a203940628122820b006400d8f630046040484c8b41241221ec4408f790f0e473c59d8b39016e515c0628b248203006c20a8018803700642c280bb003610cc26886ed00021bf47b880af233d03961d882631511006e05d801909a2006c09140238046495c05d4023804619f200dc34700360322011cccd004503162a1810b0b0a039201bc33d1fda028c0904023806e02ec00c8347004616149048249110215f43c380c50216150c0729323174d031690488810f0e09242bd80c481cb177408085631fc500de05d8019068e008c904887d11023f543c380370216150c5db80b70342047417c8184806f1bb41a384d1177a1b6c28a92330e32047416c81d504ba0adc98240238b0a0d0418391e9082a1d042198023250a06a491c4019800e00646358b56803302ec92b80188037077c9d04019999a001c00d832b01761b1c0728aab020a2eb401b857b177600645d1851d084e0e6c5da4105800e4d3a072c007037204145d6401b83620d0400d8ccd000e2dc445687b91ebe20548e88bba8037333407281c906823d7c9358fc901e203f400d825908d9039600384d101ca4f640ba81b7064619ba0dbc00718f62dc20d8c007199a2f0a072c33d01760d1c106860d1162503c070c1bf025902ee05d81b124de03843768f71016e2b7a070c1b1017606dc07091bd01e24c4c93782f724120afc4408b2d0f0e02d4a2b40e1817606c40db922f262649bc0728b3301c22d7a072c1b101ca06de0d880bb036e09842c2926f0e1a0cf47f5819304ea2cea0dbc1b1017609849378b410e1a))))) (q (q (q (ReplayFast.packedGroup 6 0x2dfc1a58b75042a15f4193946b069e2de43e388231ef23f1c5934217845e098c8f48a92842b0ffc045822e83cf2ddc4548ae704c606e4549419b946a4b4c5b3405586020bfc02a4197883e193c10a4181872653a41c841698dfa2dec000407f891601fa08ac169022a09049698235018e069c0848dd082d30404a0280198f8a3dd400c4115a62648bc0f391ed046904260978187033e1e047ba8f790f8a221c0808743047e069c9c18fc70afa042c2b891e303ce0cac363872705d6042408e819f0caa1e047ba87af0f8a5014080834305ea0b441338319050a4c9c11182448213042c17586c7065609ec3918279033604043c0878306660bd43d7877902d203241c280c71bb6377c63b828b1ba603c4a0a9373042e065a069c0d326260cc4027800924da04248f382fd080e028c8ad8599004e0de40c0854f0229082e10582f9055e0c1600193c903ca098c7b18246855f0be4a1782ae85bf0c1412f817105be072a182c23505be061a17cc20b02f20b3c105817906023ea411f802504be05ba17bc18504c6072a179c3f70071082e179820b270204bc9e482f7285a1bbc0c394e701f10bde118823526761e143ae9429021d0bce96982f3043a053c097823305ce1c4a179c2f325a608740978233110e1f147ba9323021d0bce3a1820ba5a6082a15ac7810f061edc15a91b30ed10a8e3dd82090f650a762c5812f02710a662e183ac852f0a5c14e8299054635ca16ac5cb2a0d0b3e0978058857f0fe415ec40b00963dea15cd3a922a50ade17082e70465036606c86c701dd0abe936805885530bc462e42a59c46357c0ac8eec85470a741df8d84853b0a5c14c83d5077a35d214cc3d907ae1aba14bc5f729020f6c1e28f1e852b0fbc88e4291a13e004c1ca422184423ba2147c4d509ae38da144c1631c31057e30e828902a2057c70c42899aa2055469e427fa5a6000a13ec48d092a046a13cc32710ed09d637685e2846f0e3c11b42598d8a15ec42f424f8d8e1b1454442178bb2085c12741eb86ce34f40ae8e0082c307ac332816302c234d20f5cd3f1c4a057c70141b38e8e47020d2c24104be091a09ec10f01fa0b7407c41398e9206ca058c0b1025e0962058c0b104ea04e4174812f031104e602a82d904da00240848339104649b42039141121204f416981eb030102c613a81e50162096410e8025024609ec0d28139021b0cb423340b184ea079402c8025021a02c213ac2ed05d604bc0c240078d8e0622001c007000509be00384c883f3001c0fc4265800e4d6212ec00716b9096600393d8848f001c4fe4245800e29ea120c007142108fe0038b228473001c5ee4235800e2bba119c007166108c60038b86845f001c5be421d800e2dc2105c0071731079e0038b1a83cb001c51f41e1800e2f0a0efc007175907760038ba28397001c54641bf800e2d420c4c007144106160038b3e82ff001c5b2417d800e29920bdc007146105e60038a6882e7001c5254171800e2a720b7c00715a905b60038ac8826f001c5604123800e2aaa08fc00717e5043e0038b8e8217001c5864107800e2c52080c00715f903f60038a5c81f3001c5ab40ef800e2f5a072c007179d038e0038bc881b3001c5a340c9800e2c0a062c007156d02f60048406811716147c4805880ff04b418e8256804b013c00482ff004a0424203826f23ce192c05181330b3201fc0c040878b0a4c6a042c8590856000202cc0550b0a002420385930a7a021c05e85dd00b212341fd86a480b3022c36f80550b0a002420392670a7a164c2da86970d3e021c02780590db620e416c817904c2098c7648193085e0394535405980aa02f400484070b2614f42ee859501161b7c2c292670b6a1a5c34f8087009e04040bc8ec9010a07bc83f8058810f022c004840700aa02f406c86df0a7a164c2c285b501220314933804f0bba1a7c34b93430b2a031c185830f04a601b47fa8ffb0bd215bc2e68493010e181c41c40c58012101c02a853d018a164c2ee40c5818a01542c28009080e499c29e85930d3e16d2062c08b00aa0024203853d0b2616142da9267017a036436f8697019220e416c816f1d92064c21780c48193349c02a8009080e14f40c18107031216149338593017a024402790a3031a406c056856f012a124c17c80e309163fe430140bd80aa002424d84068117002420380550b2614f41fa40879d4a08d475640558012101c02a8087011602f40d99371251a1b8c1fe92e9113a061205ec055010e1d24045c009080e49ac7e4830702f605b405e808b045d02f62358699118607740ef40878012101c05e8087019203640d940c98e9202f602a804f0012101c2c8834124d63f24183808701924a1491c8fe1230e02f4686869b0d1a08a48518fff01de05f40b7850881df001c087928927b2048a064c05501921a6446140c9860e015423592ad010e0e5400484070e5e1b8424986b30d3e03bc064813703ce141a064c0070012101c183805508d61b8435980ef010e1a7c935804f1f9208a48518fff0a1204f40b780c881df015404383070d3e11ac37086b30e5e4ab41ca926b01fa013c0e48fc90012101c0be817103fa03bc2368075023d03be003822903524a6c064d3d90139021e32280558012101c04380c900aa042c0b9817f02f203e42c59371091a3d7c92a928d07f60c3430490890726) (ReplayFast.packedGroup 6 0x776239801a838b0f3400d41bb8796006a0d9c3d7003506ae28f801a833b0f1c00d419b878a006a0c5c3c30035060e1e0801a82e70efc00d4169877a006a0b3c3bb0035058e1dc801a82c30edc00d415f876a006a0aec3db0035056e1ec801a813b0f5400d4075813a01d20aac2e904f1054e1068432829b464411b413781360bba095d11d0c5203ca074c3c90035023e15b808e81cb3d8c001409d851e38c426f8f48810b021465540939e663c9c715850909b20ac439f802080f708341988345063d01d67148f2509b23cb202bc07b00350136199804d03660d4a026c04d054e000c2c2835f0bae031c20381470dfa03a2026c0031ec60d7c02b89ef04be280a012d079052100467fa83e10c6e059ca3c804d00220274012844700ea024c05581ad211d0096001802520fd027631b81671fea0f84a4240119fea0f841f181e90c6e059c0a680e50256004404e412b81ca3fd41f083e303d218dc0b382a501ba04da008c011029503960a68ff507c20f8c31b816702a60394a42812b0022058c0ae8e1082a73fd41f0863702ce521406e812b825605367fa83e10c6e059ca3c412b9fea0f8c0f4863702ce052c015812a826f07a431b81671a9104ae0088d3c8233077c1318136822b098ca4c410d90c65012081c18b0296000a077c10301de07aa082c18302bd040e0b0889502aa056469c40e581ca058c11540f38406104400d40ef82a6056c0ab8d3a81cb35f40ad8d4080bf017c802918308724022071c605209903661cd801a81930d1c84640c5822a08fa050c6890c824ad2047c17b05b6062202ac40f052e006a01ac5e9003500ce299801b80663c2c00d403383ce00cc00d803502d2164c02a85dd0a6a14f428791bd01e23d8c0a68a4713e6043452640558e8a49a40954035803600cc09781f906664f24077803502e6013c9898055245e0a0c7d682de806b067401a92d303cd00d6939801b80362e74991878711020a7c00d8033006a006c0ee8593173a022c01984150122023c5cf8535201210740cd80b71ee21b9c11d9293035604fc7fc82bd023209c2047c0330036077420a8ba5173a4f0c61a8868806b3d8c55040338036023c5cd8033173a006c1fb8af28067023c01a801b01162e6c5ce8033154247a45d2857d26461e047bc801b174a3f1c048819b1f1e2cd2019c01b011e2e7401a8b9b0b0a028499187810fd64cac5d2874106823f64019865501e62e7a047c08f066600d40d980c70e8e184a047c035066606cc063874718d22c0201ac01b03ba00d4064834501c607e4047857d01b2031410685ec81b304bc32e80a10afa1c8c06c872d10e21fbc21a80e4811f006c0ee833301de082c3a19228806b038c01a825f018900d600d81dd03f219c4077857d0c59006e131826106960a2c04582d100363e6455889f314e24c8c1bd878703ce220419b401b80360b440478b49012200d458281b91f1e0afc0f3403585a20b3400dcf63020a06ec00d81e704da0bc415481c523fa040c08b86bd041e4e34434806103b600d2107c57b0afa2f1a00dc28b0696006c00182e1064e4fc2082c28b0696006c0018327020a0dec0f34105811e086413082ae811f0a2c1a5808b05a2023c44387c51eea0bf40478355110e1f147ba83230516083c082408f800606e4047420f910e1f147b682e70696116c39d820f10ed0b46168828b06460c9417f82bf04c2079c8f48309150504761a788770cde3e8c3e2811d0dce19fc7ba88a5033d0b4614591e905fe0b4415f826104c6079c184c38d14e10b4614591e905a20d2c145808b14320c1e1a78c350f890bfe20a828a85cb1bb415842d184c62ac215fc28b06964b4c0458002851707e41a5812f00b205cc44387c51eea0b420cec0c911520392082c19f016e2f32047c261140d020617291c8806700cc047808108421d1c9898003236a4d7c01091e9051500ce0478421020a079c37792d321421cec00182b11102150c2c9848d0f0e067408e80330a0a068c31984cf057d041617f8421047a098408242ff811e020417c87c505fe2bcc538940515b6045c15442ff81020bfc1c682ae85ff023c04082f90f8a5014a088aa085f33dd47b6819d0e764824107c11d0dce00cc158408f810203140fc827b011e0774a02820f04c21f147fb80c8811f07e42c480ef0afa3f1c4348f751eda067c99d873d015e1c6c064408185f221ec3c08081267603248dc889303aa079a040c2f90f02067408e87c710f61084047808105fd023e047873b08aa101a17cc21908423de491b82f91eea1f1417f8307084208a40728485265a4d02183c4211ef248dc17c8f750f8a0bfc1838745236a330c0b4430785f23dd43e284211ef248dc17f8823060e0c243c3888124121cec20386e7006608ec08e83990daa2e72184c32514320d3a17fc21901de162c4118b49280a2e94199919b237a4c4c9a480f10006025c175945117aa164c24684da85f30be47bc923705fb4c8c5e842f988420204168d32301c902061a0871d033a04742c5830700064be4816840703ce164c24680330dee15bc3a08080855f2b6ca088a8285174d7c55a415f82be000a142c3670d1607aa117c5650b69085e8c194be842b1bb4176866e803749bc00d41e783ce2d9c11782151ec62dd41af8b7707ee2b9a10aca9303ce2d9c117835f04be2b9a0f3c1e7042e)) (q (ReplayFast.packedGroup 6 0x2fe1109404811f008c02d8481011e000c02b874708d20ccc8cd91bd06be3b441ab809f01e20b641a180df016a02dc0b28ae8811f18f402dc0d3025e02cc9e4805b017e023c3c0933b24e6031205fc05b025e02cc9e480f9016e3dc47b988a90dce19fc14080c4811f02cc9e4802308d2023c0bc811f00ae02dc991803305d6037c3c1809f0ef2089c0b5408f827e02cca15805b025e4f2405f91ab0d2e023c0d380c504863dca05fc32b0ed2099c09782f5068649cc06280bf04be05b209fc30f244e016e09780b3041608cc087878102e250ac104820d02fe016c09f41718466043c3c0802300ae04bc0598469043605b40e5817103a60b740b2809f044f03c4199934a821f4c8c816810e8437082c19680230466015c09784691ef2086c3b4820b02fe09a408780b701be1b1c113903c843708cc10587af025e05fc17586c7043508ce07e93e102f508ae21482aa82df1d246ae413f846a22a408741398e924e2c74781fb02dd0176775813f1dc9013e937804e805700ac6b040598a8e000c29d810b05623d8c02c82bd199a0d8c9cd405982160ac402e939b071a0d4a01cc12f00b208ac09c926b284a087400c88a9007108ae09c805924d6509410e8261003108761a085910ce626d208ac22b1e2a08746c440fb822a03ea118c06921d107860f08e768037006c0cd8e74845708ac0cd801b1e0508ae6bd81611add08760b38f2a842716bc26d41e19a9e059c74341df8d8e13ba0dfcd4b030639d20d8c1550b6208aa0d7c52b176106866a581bb1aa5067e0e28e7a833306647908d8102ce3c220ccc1991dfe060c6b64199838a0a3a0c3c19d1a9d06161f1917d03020eba0bec2911a9d05be0b18eb082ab05f40aa8e7b02be3a2a0aac1bb02e639d209fc1671ac5048e2c2812e817f02fc34191d710fe22043d18787049a4eb49024119825e0164092812f0246078417b87490d8e3b0475b82270cba088c6d281191c9a02a49404125825e0bdc131816f048e0b9c0aa84b7024a1f142ad817080331c8c38e812f0682230c91c86bd003204043a1820b01623f24956926b01e204fc0d0811c827f075402c8347016207940c281230652156c9af87ad05620a1c133831f012a04fc16b865b007105fe11992d30311040600c9239048a1d0c13181008033230c1a08591025e1c8c684820b01623f240518135030e04041918019069d04d6458860b02690206295808082fb3a1c73b81631d25042e0268109820e03f40bd817d237622043c380b728ad041e072833327f20692064c345041a0cc412540bb90460c0a05cc30b21c502ce011848480fb439c3d2404585e6077a01bc149006d008e03e817f08fe120c01183431fb604bc2348045011f0bd40ea80c8808b03140d38045033e1e047bc808f1f8e15542be80b90471023e07c8dfd037d008e241847f00fa04bc0bf80d30046503c2899289061e084c0a99449018641fc2c58491031d008e0698003018e069c6e8810904c2008a03ec48301660d2c105847f011e01f408c408f8166120c1058327025e034c04780bb060e03e205dc483025e034c059808f0176082a059c483041605fc23f8469035e06c4083810f0462104c08582350166469c0b8410b8906041c087847f046211a46fe4107835e120c097820b02fe11fc08380f9037e02dc99187810f0a1fac3ae932b08ca072c0598683030d041e0d78483041605fc23f80d300060cac13482dd020e08740858345024a0ad4991410b81a6000c99181990f02042c3348244843b06bc23f848301a6000c16e826904160cac241817f016604bc105847f0e46034c0018199018902ce19983450bb608348d880b31f9a1a7489a410788fe120c069800305ba09a4105832b036206bc0978239027a041c2be8345054648020d8c483025e06c4241820b0d8e08ca0d8c48308fe034c13f41af890604bc0c2820b0d8e034c23f8003043a0b740ef857d0e460a740d887b1067a470a09ec10f01f204f4134832b033105fe0bf86970cfe11fc24191ab01a6000c0d792d3057d06be0698003035e50b411841af841615f40d7417f8d2e1a44241812f247202c433f82cd02fe078419186a6859b0b3401c80b71ee50b361938fa2857f04bc11942bd844a285a15bc347041a4eba157c0d51cc90aa61548de51bd6058c6fc42a9855237840f48dec855305840c58de6854b0a946d88daf02c236aa152c2a51b52058c6d642a5831607a46d3429f8c7a034e1678301262648bc0694297811648bc05e8539052e022c14f80d3825e082c39186df04ba034c7378fa905bd0a7e180808a852f14f405e408b81160b3a11fc097047d0a4674981eb1ced0a3e6bb815f1b01073606e81cc8517077406c8e8684f309e40c581611e2d09e67a481631e25035e6a880d71b3903160628186847f10ec20f41f183e2040a03ec231025e0b8c19381bf0d8e0d3c03e87c70ae21ebc19e91c3125908ee19185bc84430be43e2405180a20d6a0e8c1d104423b9c26f8ef08443135c11042039a92399c0ac8e128127080c0494237a6be0082004c585001247cc203422f8b6a1a5c2d942038406332c7a8422b84563a2c74f81611cf508ae115818b03d239d2115ce8902c639e210cc55d0d5246bc4e8420f8abe08ba101c4d709aa38e20fcc6ed0cdd006e1e8801a83d70f4c00d41e9879e006a0f3c4770035) (ReplayFast.packedGroup 6 0x22016c0090ad615842b3856d005216d401182128053070c00440198ade12e401440118012006402785850cc207540eb81b900b6164c0168f930bb21c7c01780110a6a19ac08d4011801200640eb81d5009e016c0168f93005e3fc424981d9099e19844e8803900c2046c008840a8073002400c81d500b600b47c9871f0bb2164c0dc85850cd500be004871f0bb2164c0dc833d0b0a53243358132805b002402d801903ae0754330804f067a161401681930012164c7f88070805b002402d91e90032075c330804f067a14d401686df04ee04cc08d94c8805b07640a4931903da00bc004812d025216c435140198012013c0728009009e504400c8303007208143228009009e504400c83030072050401e807300ba017c01682550e4a080a02fcd631de606cc777405d8012006401c803d2822013c0a0830300e608140fe8203028e1c948ef859300be0954349805c80f3483c004407184fa141a035c5f50061018e02b806a807b00240278f630006504400c8141060600f4031406b824e34fa01ec009009e504400c830302820cf42c28195014e3d8c00181930a6a14ec24880708073002401c803d0a76016e02d8009009e039202dc0092822013c00c82b10606050402d403d8012198401c804f067a08342c294d9011a0954128819300120c4c00b866128220064027811b0a6a12c425f83030dfa1aec01e8643025900f607081fe8073002401e833d0b0a06549ed825500d6504400c804f00f24c640fa803880f30024488868f0b7101ae03491328073050401c403d80125044035804f0b0a164c039803d04fa14142838625002646ba039c009067a483a035c009009e0cf42c288612765018e158805b8dfa051c37681271c4d00e615881470dfa074201ad1e9001100c6206803480570214015401b9fda002200cc527001304bc00d80d30062006400480c50072082c454813c803700641a28f6b0036407ca2480d300fa41bc031806f00d6016c7858019068a3dac0698007041605fc3638d5880b700641a28f6b00121b7c2c59033234600e4080826e80733c2c00c401b81a600c400c833320d2016ca4281ef04aa19fc7858be3021d006601c80b1059e04bc2c5801b00320c0c0f78073010601a40318079056e09ac05c874902723a1408c90dd032901e600d807300c601a4041801903f6069c6e38dc1035205cc7b180b31b8501ce00d801903de0b3c0978303007201cc0de906f0352162c05c919f06e2064a039c2cf003600e4022808d004600640f7858b032a40d4185830f015e031c9ce8252808b0034005803b0559006600d80190106008c05880451b7a41bc6cb40458162006401182ae803302c400c8e6500360b3c058863501aa36f200cc0b101664e2c7b1801880370b3c09780310162006c02b8d49060605bc02280188037006c167812f00461914a3c807321924d8c39181c9008a082a039c20704020c0c0ea81db2101006e00d82cf0062015c011948480370b3c09780b11a920c0ca42801b003206a408c86912511006e00d948480e3015c42e4031860a05e400180311ec6041c89b824702f603c419681a5014a0d1416c8f6b02fe1b1c7e1403183ca04bc0c4807102f60c5c01887c480e30c140f282610482504409240319eea4c8c07e402b8056350a003cf0b01a2001c05e810900ae03740a382650dfa05d40118e2e80373d8c059400781a204bc003801b01a2002401893130a6e015c0bc81890d8e016c29b80570006162c03c81cd118212ec05580a9048e4a0407e81dd016e31147218de30446059c6f88de9087e4602018c00701a201e4004825d0dbe13f2003c0d101a6034409780310036002419980070006015c29b825d0dbe3244038818f1c16054470d90a9018203b403d907e80e3034409794250922030a003c333103203440979137000e407c08d4007a26e006c0688079001214dc0da84bf097a01bc003805b033100c619993f9018d006e19992270035009e0378ffa8037034400d80d300f2000c02b8023004e00c406391fb1f5e0324a3c906f07461a4c02a403180ae008c26640278006015c011800300f251e4a5790a3028641bc051401b81a201e400483331ec63f4c89b881901ce00c43928ff100e201cc088802717f603d494084c30402191400d411181a204ba018c0e71ec6044417d80308223034404280a59f8a0d140d2403181ce0ccc40c91371fa603440048030814701e45fd8159014500c607880a501ea1af436f80cd02020e8c02b8179031205ec07e832b00610406a1b850881eb09f403c800709fa407c08d94d108860482003c25d27aa015c003817881cf034c068c0d1053e0132068c58500ae12a478580090d61028e0688db2812b1484203408580f2080c0ab828880130ccc3a1872306ae0d0c105874324720ccc1ac82110b221ccc9358009010a12fca12821c810b1d0c004833306ae0d141a186710b221ccc93592a71f920f7c2dc859324d2101c0a390a30dfa02541d58084812b1bf404283eb07d251ea00cc0950ce6006411e81a8812b0d04391820b1f9216441149349012a06a411e80190cda0d1c3068111025a4fda022cfc90b220d047b180a301ea04d410e810104c20112013cfd3226e206405280e7210a009c09d80bc823f0b1c9bc40f983f20082002c52b05da1b24002823b021a0db403c863b01e5))) (q (q (ReplayFast.packedGroup 6 0x5dc03d802304aa09cc0f88030806b008c34a868907ba00c2007c00100f60412006c00100f60034082808b001a5124005802b0002006c03d800302964af4011827300810036a24800d003601ec011808b0152016c0078035215213b41a38197023100d601a94490002006c045807b00060a141b5808b010e0c0a007c0352892000400d808b00f6000c011854d001e0a141b580ba806b51240068001003601ec01180350152016c01d82d50dfa0d1c03f81970d6e046201dc05b0152022c03d8003004613ac27b82850232107c80e85d90ba2194437d8347058e096a01ad4490056000400d808b00f6000c0118035007603bc85482cb10ce0106018869504a900eea24800b0056000400d808b00760b24854403b804604e42b484f9092600c434a869b0292095408f81a2806b0004045807b01d100ae000801b00f6008c045804b01ce044c1c980110b9200d401d84b3005602bc08d80412036031a020c311061601ec01e8153021e15bc150825680570004158802b0046022c03d8003035600d406b402b8046022c03d8003035611f400d8113002200d401d804b224a00f40a9907f031a428c016884700560aec079403b8096040406084a1020900d603d802301ce00a4054917d027500060208691006a000402d808b0046006c03d803b286a054c2e780108077006c04580230c6a00ec0eb80b9018d00ee01a800100b6022c011803a808300d4000805b0036022c011863504aa019c01dd0e92752064201ac08b0046006c34a81428003006c04580230c6a0a6403d8035008205641c9808d0562182416a8065012600043828074806b006c04580230c6a0a6403d82a9006a0ac401d808d013e0adca1a808e813f1bf437681288077008c045801b0c6a0a64154803b011d00d600d808b004618d414c82a9006a4ea4047c0cf054900d6011808b017e02bc14c848b00f6075c032891104aa02e4084829b0a121a1c34b81250c8e073c33a86df0455006e047808b00f6000c011805708d2006c0ad833d006a037c04f80c6806b00d40458003016a140c38788fd160e15f40ab87c50f8e3db47bc873d0e764e3430b943882af140c1938157069d056e00d808f01f703ec552826114e903ee131825f15ed006e045807b0006008c02b803d08d202dc99180df1eea027c3e2801b04c2098c7b080c70672221c535401b811e022c03d80030046015c23480b701be027c00d82b31bfa03ea0acc429017f029c05f40598116000c02c80e482af0bb4281412b8d3e0452094c27902563c040f48f2c81e71bf4376812901e50526096862b00a504e605785052226141a09ac1390291032e09a81e0800b11a401e80cb01fa11a4065814f000a2e9c0f3803d01d9001623480bd0006032c0a7808325a609840ab8bdf17222c5c0028bed00122d649c98263159500160f380a325a62e441308b1708d200141c68b5882af11a405e800305da12dc22b87c482a31bbc12c414f807a01f407e40cb880e11a49af80ca827304e40c1815b1d1504f60be813d0341052674381871d2502b638a80ad0181050e0f9863504a904fe24890ea80db01b4061413d82fa056c0cf40a59a96029c052807b1a9e04d40dd86291aa504ee2578047810a439438a856f008e06da09ccd5302e6353209ac1bf02be07146a6404b808e012a099c03d0016005408c807b083e194480d87150b9e1242097c03d00e504ae13c8f28825304a46bc818b1b1504a60cd815d1e5904969cc950127321bfc16941219cfe39d42308dbe8097012c06040ff81fe3cbc78181eb1af503fe07f8163033a35ba08cc1190ade00a4038411b815e0314246811881ff36340b38f1880ab087c08d403f807e017c02a80cb800602f606580bc81573a0474c81bb1d5901765d48b3701ee0a3202ac0550d3200fc055805d00be055409080ff223a521207fc09102aa029c8c0814f012203fa090c091007e017c02e869900aa055403781211ff64602090c69900aa00fc02f870102a903fe32692870d7e0276335800d1f09015601f917d21ba030201fc1210d3a1a64041868f00aa027401f80cb025500fe04e8069011a4ea401f83ad1fea4afc07f917320690486398805481e7361c7a4819d1e51015634e869900a903a6007810480ab015407980e9071d03fe803830b1f8102fe05780850459027604e80be81d302cc23e812a81170a7c045405380a604b407f409d81d2027409040e9824a05a40748efc824b3c1c0b08f1e824302fc0c581e91df100962ff8024817f02fc7828efb02e63c3205fc0bf1e3a058c79b40bf82be06ec7924009817e002208dc185001104661098008822306c4004405980b20022087c22f0011042610c80088127024c004404d809a0022083c20f001104060c080088197032c00440fda462002207ad07b001100960128008810f021c00440ed89520022073c595001103962ee800881c30d7c004401380260022069c7d900110346a7580088193533c00440c78ea20022062d1b50011030676480088167427c00440b18dca0022057c593001102ae2d380088153169400440a78a6a0022052c5410011028e29d8008810b15fc00440838e82002203ec747001101ee240800880e716dc00440718b6a0022030c5b30011017e2d8800880bb16b4004405b8b560022027c5a9001100f62c280088073160c004402f8b02) (ReplayFast.packedGroup 6 0x140ee856f004e4d02016c02b0042006c0168295014900b600080298516001200fc007000200f4030834b0116007c05880a71046005c0a083030052015c7318d49008a0a4a014c08b011200c200fc01d0116007c0018f6304c627ba00fc007000200f4030850f00e6007401582ed00522e4c01680a300ae08ec599808701e21c841928a9f1ec6053401f801f171100b637e805080530bb4015832701f2001c000803d00c2143c00e808b0146015c19382ed069651ac39080f1010e0c0c1418b2c803b001c00e807d000204ba012c135004a032a00ed2d30039007e000808b03ce007c6a78e65286a00a40fd806902a9007601682e30dde00c4003800101660a9c045800301ca0b8c0158f6304c60072018c007011600ac00180e50a1e016400d82630e323d8c41189ff0d8e27b2016c007054e00ac04592d30006016407286ef0a1e00b401080170d5621f47ea813109cd00b6015808b25a629040018001016628ec8dc887b1ef24f0c36b402b800e000401c808300e5001e01580af005a3c2c003402d8dda02bc203402b800a02dc7b880af05c9006e14b854c800f001c00d8127080d001e37e808b028e001c71780dd01b603546a28d9527b636da003c08b028e1bf4015801b000e351420080951c6900ae00d80331c6a017c70f402580960092007c07d06b20004045804d029e0ccc2038357001e049c70f402985720232011cd55084a352a00ec50f13f227bc0a889fe8037022c0854019a1ca10f40234017800a03642034015873200040888693000a04840af89488023038c161904c801f0b040a3400d83ba0012005c00f0116000c03e8001001a2ea419182150016101a007c08b0006020c13d84990d9214ac36f8ea5001b00f403e808b00060bac13d80830dbe0004287800d17522f9419182150d8e101c08680ed0c76039c055400d8a1e022c001827b01061b7c00086c91d32003417580dd04750036287803d00fa022c00182eb010609ec5d7805d06c215ec20381df01da06ea004cb4105da02f45114005800a022c001804d1472098450581b9001100160028001011600340a7833306ae0d0c0a386fd04ea101c0938e3a801b0014000803d01fa4d7c158400984c627da002c083011600340028a5f26be2fc2002c00d000a01f404582b126be0ec40048a58801b000405980050106022c00782610019003e0078083000a022c52f82ed25a62e4408e808306460c945ac93931595003e00280010166020c0458327001e51ac8e7801105b2131c434881d0019003e00280010166003c5888327000202cc0458a5905da0d3c3e292d30ab62e2a008c3272612473a007c261000900365058b1710762c42002c07d000200342c680051ec603ea006c07d001a208c5d88083176e1b140458a3901020e345b5400d80fa00f40458a3901060004007800d1765003e5db8b390d8e0bac0598013035e2ec436f857b01ee3a640ef81bb051900262038009001b4d7c51c4009a6be42840048261145628741c68a0a801702bc07a40018036038400d8023001a00047fa800b004e0952005c07b0046443c00a901c80030034005802b000200c434f8106801b002c0158001001a00c434f8023005600040058115001b003400d8023007a00b42b780af0be90036007800b001a03ac2b1855d0056000400d8023011601c4087869f00623fd412a944900de41bc7c2400f8016003401580010036008c007848d096a032434f806a801f003c00b80850021005e00a80850016003401580010046158c057804f098a005c3148114802f00c41d4811713aa09c2007c085001600ac0008023001e0044057804f07560452008c0230231003e011848d075604ac018400b8016016c054805f00520034000801b011601ec001802302a6003c0628117019a12e415888470136467c181814100c5003e005805b001a006c00c8043001e406c04b81ad0021003e00d80010056002c04580230a9a005c02d80a90232124c275805f01fe1a6c00740198016022c011854d003601ec02d8153015200a4006802b018e3f241858339284a1b7c061801d023200642498049006a1a4412b403584ae1a54307812c803b002c006808b018e0ce4a1280c30616006c03d8196802f016c054802900f6008c0458ff901a217440e0823f0139002e02f800d0036008c04580171fea01bc488801d0a9a1244274800a803b03142fa4017801a000400d801d002a016c03d80350ad2107c94385d90b92002c0089349061601fa005c00b002e016c05480230116045c0998f84806b002c00b801500b602a4014807b0046022c08c84b9003215347c284f109264d1403b81c703c604b401b401d8016005402d80a900520034000808b00f601b400e86950dd600d400c933f20fd0076005801700b602a4014800d003601ec011808b003a046425c80190a9a3e14275849320fe071c0508036806b002c00b84b91f09007600a806d00b602a4006801b00f6008c00e8347026d007620f85d10bb215a40368f9f01161bec286854d026e0c2c9a481170021003e050864300a50036007805b015200a400680010036022c03d80030e2a02b40c88153010e005400e809720fe15bc01a8285233e0c0a01ac4ed0289003e00d80010056003c01a808b00f605dc01d80c3203e47fc04c834704a60b14081403b801e006c000802b006a)) (q (ReplayFast.packedGroup 4 0x1e003800100b2003c004808b0056290401e80610a1e029c4118021002e285c21382488013001c00480010162002c02b8007000202c406980a7005600840488085001a00b4008802901161c04118800129090046000808b0e2a03048519435019621b409e400d800e12bc25e80188017001c000800901a6029c01580210116000c0058f63199a0892005c8230013001c00f8001011600240018059005e0394039801b004e00140ee8e8700160bc4136801b00020ce40438025042e1c0c00a400b800e002402c808b000600140ee802b00021b7c74c838104c63d8c4ff4009800e00ac000808b074a00c436f8009007a01840098057001604fc0128d591a9e009c36286c703ce2d32005c3a5007a002401580310dbe1c540058263049d002e0008013001a3a62004c03d000e0004015803100121b7c1d2807300c2004c02b803300160c2c190830f067a008c0608011004a353c01a802703ce2d4a008c00700020e940098061011607ec9d48069275e00440aa40358002425484781f70279008e28780f10e41002e0158001011601e40638491027e010c0128d4f004e00fc02a802300162d4a019c001074a00ac018803300130d2c173800880670004009800d1cc900c60918001003e0bc41768e65074a004c0064027805e13a400380010122) (q (ReplayFast.packedGroup 1 0x8dc000803d0026000c02b80010116001405b81dd1a9e18d46e140038012003c00e802b0116000c5128a411ec627c419680071476473c434855b06a1) (ReplayFast.packedGroup 0 0x30056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31564 : (runProg 6 (evenMask 217) (s31564,get4 s31564 0) p31564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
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
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h24 h60 h63 h64 h78 h79 h80 h84 h88 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s31564 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3704,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4966,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1862,Z5968,Z1862,Z1862⟩,⟨(R u113 Z2552 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z176,Z3885,Z176,Z176⟩,⟨Z1323,Z5432,Z1323,Z1323⟩,⟨(R u120 Z2070 120),(R (R Z6308 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u63 Z2801 63),(R (R Z7450 u16 16) u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z489,(R Z4392 u103 103),Z489,Z489⟩,⟨(R u84 Z1456 84),(R Z5543 u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2235,Z6632,Z2235,Z2235⟩,⟨(R (R Z3050 u124 124) u127 127),Z7739,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4535,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1736,(R Z5672 u103 103),Z1736,Z1736⟩,⟨(R u109 Z2357 109),Z6860,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1107 24),Z4986,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1924,Z6048,Z1924,Z1924⟩,⟨(R u49 Z2589 49),Z7344,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z263 8),Z4088,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1357,Z5454,Z1357,Z1357⟩,⟨Z2156,Z6380,Z2156,Z2156⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7469 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z515,Z4435,Z515,Z515⟩,⟨Z1500,Z5575,Z1500,Z1500⟩,⟨(R u60 Z2252 60),(R Z6708 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7773,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),Z4582,(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨Z1799,Z5711,Z1799,Z1799⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z6943 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1151 24),Z5010,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1962,Z6132,Z1962,Z1962⟩,⟨(R u120 (R u84 Z2661 84) 120),(R (R Z7402 u16 16) u80 80),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4320,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1392,Z5476,Z1392,Z1392⟩,⟨Z2181,Z6500,Z2181,Z2181⟩,⟨Z2956,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2956,Z2956⟩⟩,⟨⟨Z558,Z4464,Z558,Z558⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5606,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2279,Z6771,Z2279,Z2279⟩,⟨(R u120 Z3304 120),Z7813,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4624 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1825,Z5741,Z1825,Z1825⟩,⟨(R u49 Z2495 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5036,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1996,Z6212,Z1996,Z1996⟩,⟨(R Z2756 u56 56),(R (R Z7434 u16 16) u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4351,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1419,Z5514,Z1419,Z1419⟩,⟨(R Z2210 u47 47),Z6564,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z2996 u124 124),Z7630,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z581,Z4513,Z581,Z581⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5638,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2316 109),Z6832,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3351⟩,⟨⟨Z980,Z4687,Z980,Z980⟩,⟨Z1845,Z5796,Z1845,Z1845⟩,⟨(R u113 Z2519 113),Z7128,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1042,Z4970,Z1042,Z1042⟩,⟨Z1866,Z5988,Z1866,Z1866⟩,⟨(R u113 Z2556 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z183 84),Z4065,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1331,Z5436,Z1331,Z1331⟩,⟨(R u45 Z2090 45),(R (R Z6324 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2820 120),(R (R Z7454 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u78 Z497 78),Z4404,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z5552,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨Z2239,Z6648,Z2239,Z2239⟩,⟨(R u60 Z3056 60),Z7745,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4548,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1753,Z5678,Z1753,Z1753⟩,⟨(R u109 Z2361 109),(R Z6868 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z4993,Z1114,Z1114⟩,⟨Z1940,Z6072,Z1940,Z1940⟩,⟨(R u113 Z2604 113),Z7364,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z291 78),Z4096,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1362,Z5458,Z1362,Z1362⟩,⟨Z2160,Z6396,Z2160,Z2160⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z522,(R Z4439 u103 103),Z522,Z522⟩,⟨(R u29 Z1505 29),Z5589,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2256 60),Z6723,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7780,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4591 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1812 u103 103),Z5718,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2469,Z6994,Z2469,Z2469⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1158 24),Z5015,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1969,Z6148,Z1969,Z1969⟩,⟨(R u49 Z2693 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4327,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1396,(R Z5483 u103 103),Z1396,Z1396⟩,⟨Z2185,Z6516,Z2185,Z2185⟩,⟨(R u60 Z2962 60),Z7532,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z562,(R Z4484 u103 103),Z562,Z562⟩,⟨(R (R Z1604 u79 79) u127 127),Z5615,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R Z2289 u124 124),(R (R Z6782 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7821,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z934,(R Z4632 u103 103),Z934,Z934⟩,⟨Z1829,Z5756,Z1829,Z1829⟩,⟨(R u113 Z2507 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1255 29),Z5049,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,Z6252,Z2030,Z2030⟩,⟨(R u120 Z2764 120),(R (R Z7438 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4364,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1426 60),(R Z5524 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2217,Z6580,Z2217,Z2217⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7703,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z590 u16 16),Z4518,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5654,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2322 109),Z6841,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3366⟩,⟨⟨(R u84 Z1017 84),Z4704,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1850,Z5805,Z1850,Z1850⟩,⟨(R u49 Z2524 49),Z7137,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),Z4974,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1870,Z6004,Z1870,Z1870⟩,⟨Z2575,Z7265,Z2575,Z2575⟩⟩,⟨⟨(R Z218 u13 13),Z4072,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1344,Z5443,Z1344,Z1344⟩,⟨(R u109 Z2116 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2869 120),(R (R Z7461 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z501,Z4422,Z501,Z501⟩,⟨(R u93 Z1488 93),(R Z5559 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2243,Z6668,Z2243,Z2243⟩,⟨(R u60 Z3066 60),Z7750,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z4558 u103 103),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1760,(R Z5685 u103 103),Z1760,Z1760⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6893,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1141,Z4997,Z1141,Z1141⟩,⟨Z1946,Z6088,Z1946,Z1946⟩,⟨(R u113 Z2614 113),Z7377,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z4104,(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1374,(R Z5465 u103 103),Z1374,Z1374⟩,⟨Z2166,Z6420,Z2166,Z2166⟩,⟨(R u49 Z2908 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u15 Z531 15),Z4444,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1528 93),Z5593,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 Z2261 60),Z6746,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3196,Z7792,Z3196,Z3196⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4596,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1817 u103 103),(R Z5725 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2478,Z7016,Z2478,Z2478⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3821,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1195 u88 88),Z5022,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1973,Z6172,Z1973,Z1973⟩,⟨(R u113 Z2726 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4334,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1409,Z5494,Z1409,Z1409⟩,⟨Z2189,(R Z6532 u64 64),Z2189,Z2189⟩,⟨Z2982,Z7581,Z2982,Z2982⟩⟩,⟨⟨Z567,Z4489,Z567,Z567⟩,⟨Z1639,Z5620,Z1639,Z1639⟩,⟨(R Z2294 u124 124),(R (R Z6786 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3323,Z7830,Z3323,Z3323⟩⟩,⟨⟨(R Z959 u20 20),Z4652,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1833,(R Z5766 u103 103),Z1833,Z1833⟩,⟨(R u113 Z2511 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),Z5421,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2035,Z6268,Z2035,Z2035⟩,⟨(R u120 Z2773 120),(R (R Z7442 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z459,Z4377,Z459,Z459⟩,⟨(R u84 Z1441 84),Z5530,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2222,Z6596,Z2222,Z2222⟩,⟨(R u60 Z3009 60),Z7716,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z595,(R Z4523 u103 103),Z595,Z595⟩,⟨Z1725,Z5658,Z1725,Z1725⟩,⟨Z2329,Z6848,Z2329,Z2329⟩,Z3413⟩,⟨⟨(R u84 Z1024 84),Z4955,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1854,(R Z5826 u103 103),Z1854,Z1854⟩,⟨(R u49 Z2528 49),Z7147,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,Z4981,Z1095,Z1095⟩,⟨Z1894,Z6020,Z1894,Z1894⟩,⟨(R u49 Z2579 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4080,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,Z5447,Z1353,Z1353⟩,⟨Z2136,Z6360,Z2136,Z2136⟩,⟨(R u120 Z2877 120),(R (R Z7465 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z505,Z4430,Z505,Z505⟩,⟨(R u93 Z1493 93),Z5566,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2248 60),Z6692,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7758 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),Z4564,(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31)⟩,⟨Z1765,Z5700,Z1765,Z1765⟩,⟨Z2446,(R (R Z6936 u16 16) u80 80),Z2446,Z2446⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3771,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1145 u88 88),(R Z5004 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1951,(R (R Z6112 u16 16) u80 80),Z1951,Z1951⟩,⟨Z2626,Z7395,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z310 8),Z4313,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1383 u31 31),Z5471,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2175,Z6436,Z2175,Z2175⟩,⟨(R u113 Z2934 113),(R (R Z7483 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z546,Z4451,Z546,Z546⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5600 u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2272,Z6753,Z2272,Z2272⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7798,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4604,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1821,Z5732,Z1821,Z1821⟩,⟨(R Z2486 u80 80),(R (R Z7068 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1199 u88 88),(R Z5029 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1983,Z6192,Z1983,Z1983⟩,⟨Z2751,(R (R Z7419 u16 16) u80 80),Z2751,Z2751⟩⟩,⟨⟨(R u8 Z366 8),Z4343,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1413,Z5510,Z1413,Z1413⟩,⟨Z2199,Z6548,Z2199,Z2199⟩,⟨Z2992,(R Z7611 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z574,Z4495,Z574,Z574⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5630 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R Z6790 u16 16) u80 80),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3331,(R Z7852 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u84 Z969 84),Z4667,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1837,(R Z5789 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2515 113),(R Z7106 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3642⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z1304,Z5425,Z1304,Z1304⟩,⟨(R u8 Z2045 8),Z6284,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2777,(R (R Z7446 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨(R Z480 u14 14),Z4386,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u84 Z1447 84),Z5535,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2229,Z6612,Z2229,Z2229⟩,⟨(R (R Z3046 u124 124) u127 127),Z7733,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z605,Z4528,Z605,Z605⟩,⟨Z1731,Z5665,Z1731,Z1731⟩,⟨(R u45 Z2334 45),Z6854,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3434⟩,⟨⟨(R u84 Z1031 84),Z4959,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1858,Z5855,Z1858,Z1858⟩,⟨(R u49 Z2532 49),Z7152,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3706,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1039 84),Z4967,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1863,(R (R Z5972 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2553 113),Z7177,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3886,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1327,Z5433,Z1327,Z1327⟩,⟨(R u120 Z2073 120),(R (R Z6312 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u63 Z2807 63),(R (R Z7451 u16 16) u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u78 Z491 78),Z4395,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R Z1462 u124 124),Z5546,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2236,Z6636,Z2236,Z2236⟩,⟨(R Z3051 u127 127),(R Z7740 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z613 u80 80),Z4536,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1737,Z5673,Z1737,Z1737⟩,⟨(R u109 Z2358 109),(R Z6862 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1108 24),Z4989,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1930,Z6060,Z1930,Z1930⟩,⟨(R u49 Z2590 49),Z7345,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4091 u103 103),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1358,Z5455,Z1358,Z1358⟩,⟨Z2157,Z6384,Z2157,Z2157⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7470 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u15 Z517 15),Z4436,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u29 Z1501 29),Z5579,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2253,(R Z6712 u64 64),Z2253,Z2253⟩,⟨Z3158,(R Z7775 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4583,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,Z5712,Z1800,Z1800⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6944 u16 16) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1152 24),Z5012,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1963,Z6136,Z1963,Z1963⟩,⟨(R u120 (R u84 Z2667 84) 120),(R (R Z7403 u16 16) u80 80),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4322,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1393,Z5479,Z1393,Z1393⟩,⟨Z2182,Z6504,Z2182,Z2182⟩,⟨(R u60 Z2957 60),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z559 u79 79),Z4470,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1580 93),(R Z5609 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2281,Z6772,Z2281,Z2281⟩,⟨(R u120 Z3305 120),(R Z7816 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4627 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1826,Z5745,Z1826,Z1826⟩,⟨(R u49 Z2500 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5040,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R Z1999 u47 47),Z6224,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R Z2757 u56 56),(R (R Z7435 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z421 1),Z4352,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u60 Z1420 60),Z5515,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2211 u47 47),(R Z6568 u64 64),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z2997,(R Z7631 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z585,Z4514,Z585,Z585⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5641,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2318 109),(R Z6838 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3352⟩,⟨⟨Z981,Z4688,Z981,Z981⟩,⟨Z1846,Z5797,Z1846,Z1846⟩,⟨(R u113 Z2521 113),Z7129,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),(R Z4971 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1867,Z5992,Z1867,Z1867⟩,⟨(R u113 Z2557 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4066,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1333,Z5437,Z1333,Z1333⟩,⟨Z2107,(R (R Z6328 u16 16) u80 80),Z2107,Z2107⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7455 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u78 Z498 78),Z4414,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u93 Z1484 93),Z5553,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2240,Z6656,Z2240,Z2240⟩,⟨(R u60 Z3060 60),(R Z7747 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4554,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1755,(R Z5680 u103 103),Z1755,Z1755⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6872,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1127,(R Z4994 u103 103),Z1127,Z1127⟩,⟨Z1941,Z6076,Z1941,Z1941⟩,⟨(R u113 Z2605 113),Z7367,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z293 78),Z4099,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1368,Z5459,Z1368,Z1368⟩,⟨Z2161,Z6408,Z2161,Z2161⟩,⟨Z2893,(R (R Z7475 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u15 Z524 15),(R Z4440 u103 103),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 Z1507 29),(R Z5590 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 Z2258 60),(R (R Z6733 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7781 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4592 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1813 u103 103),Z5719,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2472,Z6995,Z2472,Z2472⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,Z5016,Z1167,Z1167⟩,⟨Z1970,Z6152,Z1970,Z1970⟩,⟨(R u113 Z2708 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4330,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1406,(R Z5486 u103 103),Z1406,Z1406⟩,⟨Z2186,Z6520,Z2186,Z2186⟩,⟨Z2965,Z7546,Z2965,Z2965⟩⟩,⟨⟨(R Z563 u79 79),Z4486,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1606,(R Z5617 u103 103),Z1606,Z1606⟩,⟨(R Z2291 u124 124),(R (R Z6783 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3318,(R Z7822 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z936,(R Z4643 u103 103),Z936,Z936⟩,⟨Z1830,Z5759,Z1830,Z1830⟩,⟨(R u113 Z2508 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1278,Z5418,Z1278,Z1278⟩,⟨Z2031,Z6256,Z2031,Z2031⟩,⟨Z2768,(R (R Z7439 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z441 65),Z4370,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1429 60),Z5525,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2218,Z6584,Z2218,Z2218⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7704 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z591 u16 16),Z4519,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5655 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2323 109),Z6842,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3368⟩,⟨⟨(R u84 Z1018 84),Z4952,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1851,Z5809,Z1851,Z1851⟩,⟨(R u49 Z2525 49),Z7138,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),Z4977,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1873 45),Z6008,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2576 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4074,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1347,Z5444,Z1347,Z1347⟩,⟨(R u109 Z2121 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2871 120),(R (R Z7462 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u78 Z502 78),Z4424,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1489 93),(R Z5560 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2244,Z6676,Z2244,Z2244⟩,⟨(R u60 Z3067 60),Z7752,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4559 u103 103),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1761,Z5691,Z1761,Z1761⟩,⟨(R u109 Z2409 109),Z6925,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1142 u88 88),Z5000,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1947,Z6092,Z1947,Z1947⟩,⟨(R u113 Z2615 113),Z7380,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z4114,(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1380,Z5466,Z1380,Z1380⟩,⟨Z2171,Z6424,Z2171,Z2171⟩,⟨(R u113 Z2921 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z536,Z4446,Z536,Z536⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5596,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u60 Z2262 60),(R Z6747 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3207,Z7794,Z3207,Z3207⟩⟩,⟨⟨Z883,Z4599,Z883,Z883⟩,⟨Z1818,(R Z5726 u103 103),Z1818,Z1818⟩,⟨(R Z2483 u80 80),(R (R Z7053 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1196 u88 88),Z5023,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1974,(R (R Z6176 u16 16) u80 80),Z1974,Z1974⟩,⟨Z2731,(R (R Z7415 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z360 8),Z4335,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1410,Z5497,Z1410,Z1410⟩,⟨Z2191,Z6536,Z2191,Z2191⟩,⟨Z2989,Z7586,Z2989,Z2989⟩⟩,⟨⟨Z568,Z4491,Z568,Z568⟩,⟨(R (R Z1653 u80 80) u88 88),Z5623,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2298 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3325,(R Z7831 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R Z960 u20 20),Z4655,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1834,Z5772,Z1834,Z1834⟩,⟨(R u113 Z2512 113),Z7084,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),Z5422,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2037 8),Z6272,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u120 Z2774 120),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z469,Z4378,Z469,Z469⟩,⟨Z1442,Z5532,Z1442,Z1442⟩,⟨Z2223,(R Z6600 u64 64),Z2223,Z2223⟩,⟨(R u63 Z3018 63),(R Z7717 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z599,(R Z4524 u103 103),Z599,Z599⟩,⟨Z1727,Z5661,Z1727,Z1727⟩,⟨(R u45 Z2330 45),Z6849,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3417⟩,⟨⟨(R u84 Z1025 84),Z4956,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1855,(R Z5830 u103 103),Z1855,Z1855⟩,⟨(R u49 Z2529 49),Z7149,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1096 24),Z4982,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 Z1905 109),Z6024,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2586 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4083,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1354,Z5448,Z1354,Z1354⟩,⟨Z2144,Z6364,Z2144,Z2144⟩,⟨(R u120 Z2878 120),(R (R Z7466 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z509,Z4431,Z509,Z509⟩,⟨(R u93 Z1495 93),Z5567,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2249,Z6696,Z2249,Z2249⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7767 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4567,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨Z1770,Z5708,Z1770,Z1770⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z6938 u16 16) u80 80),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1147 u88 88),Z5005,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1954,Z6116,Z1954,Z1954⟩,⟨Z2628,(R Z7397 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u15 Z315 15),Z4314,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1388,(R Z5473 u103 103),Z1388,Z1388⟩,⟨Z2176,Z6440,Z2176,Z2176⟩,⟨Z2942,(R (R Z7484 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z547,Z4452,Z547,Z547⟩,⟨(R u93 Z1533 93),Z5601,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2273,Z6757,Z2273,Z2273⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),Z7799,(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u84 Z920 84),Z4615,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1822,Z5733,Z1822,Z1822⟩,⟨(R Z2487 u80 80),(R (R Z7069 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1200,(R Z5030 u103 103),Z1200,Z1200⟩,⟨Z1984,Z6196,Z1984,Z1984⟩,⟨Z2752,(R (R Z7420 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4344,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1414,Z5511,Z1414,Z1414⟩,⟨Z2204,Z6552,Z2204,Z2204⟩,⟨(R Z2993 u124 124),Z7612,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z575,Z4496,Z575,Z575⟩,⟨(R (R Z1658 u80 80) u88 88),Z5632,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 Z2313 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3333⟩,⟨⟨(R u84 Z970 84),Z4668,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1838,(R Z5790 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2516 113),Z7118,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3882,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1307,Z5426,Z1307,Z1307⟩,⟨(R u8 Z2048 8),Z6288,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2780,(R (R Z7447 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z483,Z4387,Z483,Z483⟩,⟨(R u84 Z1450 84),Z5536,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2230,Z6616,Z2230,Z2230⟩,⟨(R (R Z3047 u124 124) u127 127),Z7734,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z606,Z4529,Z606,Z606⟩,⟨Z1733,Z5666,Z1733,Z1733⟩,⟨(R u45 Z2335 45),(R Z6855 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3437⟩,⟨⟨(R u84 Z1035 84),Z4960,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1859,Z5956,Z1859,Z1859⟩,⟨(R u113 Z2549 113),Z7155,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3707,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4968,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1864,Z5976,Z1864,Z1864⟩,⟨(R u113 Z2554 113),Z7181,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u84 Z181 84),Z4062,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1329,Z5434,Z1329,Z1329⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6316 u16 16) u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2810 u56 56),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u78 Z492 78),Z4399,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1469 29),Z5549,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2237,Z6640,Z2237,Z2237⟩,⟨(R u60 Z3054 60),Z7741,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4546,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1749,Z5674,Z1749,Z1749⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6863,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1110 24),Z4991,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1936,Z6064,Z1936,Z1936⟩,⟨(R u49 Z2591 49),Z7346,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4092 u103 103),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1359,(R Z5456 u103 103),Z1359,Z1359⟩,⟨Z2158,Z6388,Z2158,Z2158⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7471 u16 16) u80 80),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4437 u103 103),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u29 Z1502 29),Z5587,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 Z2254 60),Z6713,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7776,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4584,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1801,Z5715,Z1801,Z1801⟩,⟨Z2466,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2466,Z2466⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1154 24),(R Z5013 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1966,Z6140,Z1966,Z1966⟩,⟨(R u120 (R u84 Z2673 84) 120),(R (R Z7404 u16 16) u80 80),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4324,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1394,(R Z5481 u103 103),Z1394,Z1394⟩,⟨Z2183,Z6508,Z2183,Z2183⟩,⟨(R u60 Z2958 60),Z7522,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z560 u79 79),Z4476,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1581 93),Z5610,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2283,Z6777,Z2283,Z2283⟩,⟨Z3306,Z7818,Z3306,Z3306⟩⟩,⟨⟨Z926,(R Z4628 u103 103),Z926,Z926⟩,⟨Z1827,(R Z5753 u103 103),Z1827,Z1827⟩,⟨(R u49 Z2505 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z5042,(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨(R Z2001 u47 47),Z6228,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u120 Z2762 120),(R (R Z7436 u16 16) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z429 u13 13),Z4362,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u60 Z1423 60),Z5516,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2212 u47 47),Z6572,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z2998 u124 124),(R Z7696 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4515,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5645,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2319 109),Z6839,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3357⟩,⟨⟨Z982,Z4702,Z982,Z982⟩,⟨Z1848,Z5800,Z1848,Z1848⟩,⟨Z2522,Z7130,Z2522,Z2522⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),Z4972,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1868,Z5996,Z1868,Z1868⟩,⟨(R u113 Z2558 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4070,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1335,Z5438,Z1335,Z1335⟩,⟨(R u109 Z2110 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2867 120),(R (R Z7459 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z499,Z4415,Z499,Z499⟩,⟨(R u93 Z1485 93),Z5554,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2241,Z6660,Z2241,Z2241⟩,⟨(R u60 Z3061 60),Z7748,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u78 Z714 78),Z4555,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1756,(R Z5681 u103 103),Z1756,Z1756⟩,⟨(R u109 Z2363 109),(R Z6873 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1131,Z4995,Z1131,Z1131⟩,⟨Z1943,Z6080,Z1943,Z1943⟩,⟨(R u113 Z2612 113),Z7370,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4100,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1369,Z5462,Z1369,Z1369⟩,⟨Z2162,Z6412,Z2162,Z2162⟩,⟨(R u49 Z2895 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z528,Z4442,Z528,Z528⟩,⟨(R u29 Z1509 29),Z5591,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 Z2259 60),Z6737,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3183 u61 61),Z7785,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4594,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1814 u103 103),Z5720,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2473,Z7002,Z2473,Z2473⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1174 u31 31),Z5019,(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨Z1971,Z6156,Z1971,Z1971⟩,⟨(R u113 Z2713 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4331,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1407,Z5488,Z1407,Z1407⟩,⟨Z2187,Z6524,Z2187,Z2187⟩,⟨Z2978,(R Z7551 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R Z564 u79 79),Z4487,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u24 Z1617 24),Z5618,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2292 u124 124),(R (R Z6784 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3319,(R Z7826 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z957 u20 20),(R Z4644 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1831,(R Z5761 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2509 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),Z5419,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,Z6260,Z2032,Z2032⟩,⟨(R u120 Z2771 120),(R (R Z7440 u16 16) u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4372,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1432 60),Z5526,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2219,Z6588,Z2219,Z2219⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7705,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z593,Z4520,Z593,Z593⟩,⟨Z1712,Z5656,Z1712,Z1712⟩,⟨(R u109 Z2325 109),Z6845,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3395⟩,⟨⟨(R u84 Z1019 84),Z4953,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1852,(R Z5821 u103 103),Z1852,Z1852⟩,⟨(R u49 Z2526 49),Z7139,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),Z4979,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1879 45),Z6012,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2577 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4078,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1348,Z5445,Z1348,Z1348⟩,⟨(R u109 Z2122 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2872 120),(R (R Z7463 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u78 Z503 78),Z4426,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1490 93),(R Z5561 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2245 60),Z6680,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3068 60),(R Z7753 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z4560 u103 103),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1762,Z5693,Z1762,Z1762⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),Z6930,(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1143 u88 88),Z5002,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1948,Z6096,Z1948,Z1948⟩,⟨(R u113 Z2616 113),Z7381,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z4115,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R Z1381 u31 31),Z5467,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2172,Z6428,Z2172,Z2172⟩,⟨(R u113 Z2928 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z541,Z4447,Z541,Z541⟩,⟨(R u93 Z1530 93),Z5598,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2269,Z6748,Z2269,Z2269⟩,⟨Z3208,(R Z7795 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R Z905 u20 20),Z4602,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1819,(R Z5727 u103 103),Z1819,Z1819⟩,⟨(R Z2484 u80 80),Z7061,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3824,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1197 u88 88),Z5024,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1975,Z6180,Z1975,Z1975⟩,⟨Z2734,(R (R Z7416 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z4339 u103 103),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1411,Z5501,Z1411,Z1411⟩,⟨Z2197,Z6540,Z2197,Z2197⟩,⟨Z2990,Z7590,Z2990,Z2990⟩⟩,⟨⟨Z569,Z4492,Z569,Z569⟩,⟨(R Z1655 u80 80),(R Z5625 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2299 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3327,(R Z7841 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u84 Z967 84),Z4656,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1835,Z5777,Z1835,Z1835⟩,⟨(R u113 Z2513 113),Z7099,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),(R Z5423 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2039 8),Z6276,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u120 Z2775 120),(R (R Z7444 u16 16) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z473,Z4382,Z473,Z473⟩,⟨(R u84 Z1444 84),Z5533,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2224,Z6604,Z2224,Z2224⟩,⟨Z3041,Z7730,Z3041,Z3041⟩⟩,⟨⟨Z600,Z4526,Z600,Z600⟩,⟨Z1729,Z5663,Z1729,Z1729⟩,⟨(R u45 Z2331 45),Z6850,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3424⟩,⟨⟨(R u84 Z1029 84),Z4957,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1856,Z5841,Z1856,Z1856⟩,⟨(R u49 Z2530 49),Z7150,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1099 24),(R Z4983 u103 103),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 Z1906 109),(R Z6028 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z244 u77 77),Z4084,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1355,Z5449,Z1355,Z1355⟩,⟨Z2150,Z6368,Z2150,Z2150⟩,⟨(R u120 Z2880 120),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z512,Z4432,Z512,Z512⟩,⟨(R u93 Z1497 93),Z5570,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u60 Z2250 60),(R Z6700 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7769,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),Z4568,(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨Z1788,(R Z5709 u103 103),Z1788,Z1788⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6939 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1148,Z5006,Z1148,Z1148⟩,⟨Z1957,Z6120,Z1957,Z1957⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7400 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z316,Z4315,Z316,Z316⟩,⟨Z1390,Z5474,Z1390,Z1390⟩,⟨Z2177,Z6444,Z2177,Z2177⟩,⟨Z2946,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z548,Z4462,Z548,Z548⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5602,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2275,(R (R Z6764 u16 16) u80 80),Z2275,Z2275⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R Z7802 u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u84 Z921 84),Z4616,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1823,Z5736,Z1823,Z1823⟩,⟨(R u49 Z2490 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1203 24),(R Z5031 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1987,Z6200,Z1987,Z1987⟩,⟨Z2754,(R (R Z7421 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4347,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1416,Z5512,Z1416,Z1416⟩,⟨Z2205,Z6556,Z2205,Z2205⟩,⟨(R Z2994 u124 124),Z7616,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z579,Z4506,Z579,Z579⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5633,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2314 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3335⟩,⟨⟨(R u84 Z971 84),Z4675,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1840,(R Z5791 u103 103),Z1840,Z1840⟩,⟨(R u113 Z2517 113),Z7120,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3649⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3883,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1321,Z5429,Z1321,Z1321⟩,⟨Z2067,(R (R Z6296 u16 16) u80 80),Z2067,Z2067⟩,⟨Z2785,(R (R Z7448 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u78 Z486 78),(R Z4389 u103 103),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1451,Z5537,Z1451,Z1451⟩,⟨Z2232,Z6620,Z2232,Z2232⟩,⟨(R (R Z3048 u124 124) u127 127),Z7735,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z607,Z4531,Z607,Z607⟩,⟨Z1734,Z5667,Z1734,Z1734⟩,⟨(R u45 Z2337 45),Z6856,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3439⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z4961,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1860,Z5960,Z1860,Z1860⟩,⟨(R u113 Z2550 113),Z7168,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4969,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1865,Z5980,Z1865,Z1865⟩,⟨(R u113 Z2555 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z182,Z4064,Z182,Z182⟩,⟨Z1330,(R Z5435 u103 103),Z1330,Z1330⟩,⟨(R u45 Z2084 45),(R (R Z6320 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2817 120),(R (R Z7453 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u78 Z496 78),Z4403,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u29 Z1477 29),(R Z5551 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2238,Z6644,Z2238,Z2238⟩,⟨(R u60 Z3055 60),Z7742,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z615,Z4547,Z615,Z615⟩,⟨Z1752,Z5675,Z1752,Z1752⟩,⟨(R u109 Z2360 109),Z6867,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1111 24),Z4992,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1937,Z6068,Z1937,Z1937⟩,⟨(R u113 Z2603 113),Z7351,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z290 78),Z4095,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1360,Z5457,Z1360,Z1360⟩,⟨Z2159,Z6392,Z2159,Z2159⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z7472 u16 16) u80 80),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4438 u103 103),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u29 Z1504 29),Z5588,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2255,(R (R Z6716 u16 16) u80 80),Z2255,Z2255⟩,⟨(R (R Z3180 u61 61) u64 64),Z7779,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4589 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1811,(R Z5717 u103 103),Z1811,Z1811⟩,⟨Z2467,Z6992,Z2467,Z2467⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1155 24),Z5014,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1968,Z6144,Z1968,Z1968⟩,⟨(R u49 Z2682 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4326,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1395,(R Z5482 u103 103),Z1395,Z1395⟩,⟨Z2184,Z6512,Z2184,Z2184⟩,⟨(R u60 Z2959 60),Z7524,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z561 u79 79),Z4480,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1590 93),Z5612,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2286,(R (R Z6779 u16 16) u80 80),Z2286,Z2286⟩,⟨(R u120 Z3310 120),Z7819,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z927,(R Z4631 u103 103),Z927,Z927⟩,⟨Z1828,Z5754,Z1828,Z1828⟩,⟨(R u113 Z2506 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,Z5045,Z1254,Z1254⟩,⟨(R Z2003 u47 47),(R (R Z6236 u16 16) u80 80),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 Z2763 120),(R (R Z7437 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4363,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1425,Z5522,Z1425,Z1425⟩,⟨(R Z2214 u47 47),Z6576,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2999,Z7698,Z2999,Z2999⟩⟩,⟨⟨(R Z588 u16 16),Z4516,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5653,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2320 109),Z6840,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3359⟩,⟨⟨Z988,Z4703,Z988,Z988⟩,⟨Z1849,Z5802,Z1849,Z1849⟩,⟨(R u49 Z2523 49),Z7131,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),Z4973,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1869,Z6000,Z1869,Z1869⟩,⟨Z2574,Z7241,Z2574,Z2574⟩⟩,⟨⟨Z194,Z4071,Z194,Z194⟩,⟨Z1343,Z5441,Z1343,Z1343⟩,⟨(R u109 Z2115 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2868 120),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z500,Z4416,Z500,Z500⟩,⟨(R u93 Z1486 93),Z5557,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2242,Z6664,Z2242,Z2242⟩,⟨(R u60 Z3062 60),Z7749,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4556,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1759,(R Z5682 u103 103),Z1759,Z1759⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6886 u16 16) u80 80),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,Z4996,Z1140,Z1140⟩,⟨Z1945,Z6084,Z1945,Z1945⟩,⟨(R u113 Z2613 113),Z7375,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z4103,Z300,Z300⟩,⟨Z1370,Z5464,Z1370,Z1370⟩,⟨Z2164,Z6416,Z2164,Z2164⟩,⟨(R u49 Z2907 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u15 Z529 15),Z4443,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u93 Z1527 93),Z5592,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2260,Z6740,Z2260,Z2260⟩,⟨Z3195,(R Z7786 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4595,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1815,Z5723,Z1815,Z1815⟩,⟨Z2475,Z7003,Z2475,Z2475⟩,Z3564⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,⟨Z1193,(R Z5021 u103 103),Z1193,Z1193⟩,⟨Z1972,Z6164,Z1972,Z1972⟩,⟨(R u113 Z2719 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4332,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1408,Z5492,Z1408,Z1408⟩,⟨Z2188,Z6528,Z2188,Z2188⟩,⟨Z2979,(R Z7565 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z565,Z4488,Z565,Z565⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5619,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R Z2293 u124 124),(R (R Z6785 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3320,(R Z7829 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R Z958 u20 20),Z4651,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1832,(R Z5763 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2510 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),Z5420,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2034 8),Z6264,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u120 Z2772 120),(R (R Z7441 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z455 u77 77),Z4374,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1440,Z5527,Z1440,Z1440⟩,⟨Z2220,Z6592,Z2220,Z2220⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7711 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z594,(R Z4522 u103 103),Z594,Z594⟩,⟨Z1723,Z5657,Z1723,Z1723⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6847 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3410⟩,⟨⟨(R u84 Z1023 84),Z4954,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1853,(R Z5823 u103 103),Z1853,Z1853⟩,⟨(R u49 Z2527 49),Z7145,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1091,Z4980,Z1091,Z1091⟩,⟨(R u45 Z1886 45),Z6016,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2578 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4079,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1349,(R Z5446 u103 103),Z1349,Z1349⟩,⟨(R u109 Z2128 109),Z6352,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2874 120),(R (R Z7464 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u78 Z504 78),Z4428,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 Z1492 93),(R Z5564 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2246,(R Z6688 u64 64),Z2246,Z2246⟩,⟨(R u60 Z3072 60),Z7757,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4563,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1763,Z5696,Z1763,Z1763⟩,⟨Z2435,(R (R Z6935 u16 16) u80 80),Z2435,Z2435⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1144 u88 88),Z5003,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1950,Z6108,Z1950,Z1950⟩,⟨(R u113 Z2617 113),Z7386,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z4116,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨(R Z1382 u31 31),Z5468,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2173,Z6432,Z2173,Z2173⟩,⟨(R u113 Z2933 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z542,Z4450,Z542,Z542⟩,⟨(R u93 Z1531 93),Z5599,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2270,(R (R Z6749 u16 16) u80 80),Z2270,Z2270⟩,⟨Z3209,Z7797,Z3209,Z3209⟩⟩,⟨⟨(R Z906 u20 20),Z4603,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1820,(R Z5730 u103 103),Z1820,Z1820⟩,⟨(R Z2485 u80 80),Z7066,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3825,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1198 u88 88),Z5027,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1976,Z6184,Z1976,Z1976⟩,⟨Z2743,(R (R Z7417 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z4340 u103 103),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1412,Z5509,Z1412,Z1412⟩,⟨Z2198,Z6544,Z2198,Z2198⟩,⟨Z2991,Z7605,Z2991,Z2991⟩⟩,⟨⟨Z573,Z4494,Z573,Z573⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5627 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u45 Z2306 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3328,Z7849,Z3328,Z3328⟩⟩,⟨⟨(R u84 Z968 84),Z4666,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1836,Z5781,Z1836,Z1836⟩,⟨(R u113 Z2514 113),Z7105,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3641⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨(R u93 Z1299 93),Z5424,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u8 Z2043 8),Z6280,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 Z2776 120),(R (R Z7445 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z475,Z4384,Z475,Z475⟩,⟨Z1445,(R Z5534 u103 103),Z1445,Z1445⟩,⟨Z2225,Z6608,Z2225,Z2225⟩,⟨Z3045,(R Z7731 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z601,Z4527,Z601,Z601⟩,⟨Z1730,(R Z5664 u103 103),Z1730,Z1730⟩,⟨(R u45 Z2332 45),Z6853,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3427⟩,⟨⟨(R u84 Z1030 84),(R Z4958 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1857,Z5845,Z1857,Z1857⟩,⟨(R u49 Z2531 49),(R Z7151 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1106 24),Z4984,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z1920 u103 103),(R (R Z6044 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2588 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,Z4087,Z247,Z247⟩,⟨Z1356,Z5452,Z1356,Z1356⟩,⟨Z2151,Z6376,Z2151,Z2151⟩,⟨(R u120 Z2883 120),(R (R Z7468 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u15 Z513 15),Z4434,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5572,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2251,Z6704,Z2251,Z2251⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7770,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),Z4571,(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨Z1789,Z5710,Z1789,Z1789⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6941 u16 16) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1149 24),Z5007,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1960,Z6128,Z1960,Z1960⟩,⟨(R u120 Z2660 120),(R (R Z7401 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u15 Z320 15),Z4318,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1391,Z5475,Z1391,Z1391⟩,⟨Z2178,Z6496,Z2178,Z2178⟩,⟨(R u60 Z2949 60),(R (R Z7486 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z554,Z4463,Z554,Z554⟩,⟨(R u93 Z1535 93),Z5603,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2277,Z6768,Z2277,Z2277⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R Z7807 u64 64),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4623 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1824,Z5738,Z1824,Z1824⟩,⟨(R u49 Z2494 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3860,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5034 u103 103),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1993,Z6208,Z1993,Z1993⟩,⟨(R Z2755 u56 56),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4350,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u60 Z1417 60),(R Z5513 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2209,Z6560,Z2209,Z2209⟩,⟨(R Z2995 u124 124),(R Z7617 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z580,Z4508,Z580,Z580⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5636,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2315 109),Z6831,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3339⟩,⟨⟨Z979,Z4686,Z979,Z979⟩,⟨Z1842,(R Z5794 u103 103),Z1842,Z1842⟩,⟨(R u113 Z2518 113),Z7125,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3884,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1322,Z5431,Z1322,Z1322⟩,⟨(R u120 Z2068 120),(R (R Z6300 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2787,(R (R Z7449 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z488,(R Z4390 u103 103),Z488,Z488⟩,⟨(R u84 Z1453 84),Z5540,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2233,Z6624,Z2233,Z2233⟩,⟨(R Z3049 u124 124),Z7738,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z611,Z4534,Z611,Z611⟩,⟨Z1735,Z5670,Z1735,Z1735⟩,⟨(R u109 Z2356 109),Z6857,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3460⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4964,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1861,Z5964,Z1861,Z1861⟩,⟨(R u113 Z2551 113),(R Z7171 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3703⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31564 ok31564)
